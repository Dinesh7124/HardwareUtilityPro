using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.ComponentModel;
using System.Diagnostics;
using System.IO;
using System.IO.Ports;
using System.Linq;
using System.Management;
using System.Net;
using System.Net.NetworkInformation;
using System.Net.Sockets;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Documents;
using System.Windows.Media;
using System.Windows.Threading;

namespace HardwareUtilityPro
{
    public partial class MainWindow : Window
    {
        private readonly string _settingsFile =
            Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "HardwareUtilitySettings.txt");

        // ============ SERIAL SETTINGS (Hercules-like) ============
        private bool isHexMode = false;           // Display mode: Hex or ASCII
        private bool isCRLF = true;               // Append CR/LF on send (works in ASCII + HEX)
        private bool isLocalEcho = false;         // Show sent data in log
        private bool isDeleteEOL = false;         // Remove EOL from received
        private bool isNVT = false;               // NVT (Telnet) mode
        private bool isHideData = false;          // Hide received data
        private bool isWordWrap = true;           // Word wrap
        private string specialCharsMode = "ASCII"; // ASCII, Dots, Hex, Decimal

        // ============ TCP SERVER SETTINGS ============
        private bool isTcpSrvHexMode = false;
        private bool isTcpSrvCRLF = true;
        private bool isTcpSrvLocalEcho = false;
        private bool isTcpSrvDeleteEOL = false;
        private bool isTcpSrvNVT = false;
        private bool isTcpSrvHideData = false;
        private bool isTcpSrvWordWrap = true;
        private string tcpSrvSpecialCharsMode = "ASCII";

        // ============ TCP CLIENT SETTINGS ============
        private bool isTcpHexMode = false;
        private bool isTcpCRLF = true;
        private bool isTcpLocalEcho = false;
        private bool isTcpDeleteEOL = false;
        private bool isTcpNVT = false;
        private bool isTcpHideData = false;
        private bool isTcpWordWrap = true;
        private string tcpSpecialCharsMode = "ASCII";

        // ============ MODBUS ============
        private ModbusManager _modbusManager;

        // ============ TCP SERVER ============
        private TcpListener _tcpServer;
        private CancellationTokenSource _tcpServerCts;
        private readonly List<TcpClient> _tcpServerClients = new List<TcpClient>();
        private readonly object _tcpServerClientsLock = new object();

        // ============ SERIAL & TCP CLIENT ============
        private SerialPort _serialPort;
        private TcpClient _tcpClient;
        private NetworkStream _tcpStream;
        private CancellationTokenSource _tcpClientCts;

        // ============ TIMERS ============
        private DispatcherTimer _clockTimer;
        private DispatcherTimer _modemTimer;
        private DispatcherTimer _hardwareMonitorTimer;
        private DispatcherTimer _autoReconnectTimer;

        // ============ COUNTERS (thread-safe via Interlocked) ============
        private long txBytes = 0;
        private long rxBytes = 0;

        public ObservableCollection<DeviceModel> Devices = new ObservableCollection<DeviceModel>();
        public ObservableCollection<LogEntry> LogEntries = new ObservableCollection<LogEntry>();

        private bool _isAutoReconnectEnabled = false;
        private int _reconnectAttempts = 0;
        private const int MAX_RECONNECT_ATTEMPTS = 10;

        private const int MAX_LOG_BLOCKS = 2000;
        private const int TRIM_LOG_BLOCKS = 500;

        public MainWindow()
        {
            InitializeComponent();

            if (lvDevices != null) lvDevices.ItemsSource = Devices;

            LoadDefaultValues();
            LoadCOMPorts();
            LoadSavedSettings();

            StartClock();
            StartModemMonitor();

            if (txtSerialLogs != null) txtSerialLogs.IsReadOnly = true;
            if (txtTcpLogs != null) txtTcpLogs.IsReadOnly = true;
            if (TcpSrv_Log != null) TcpSrv_Log.IsReadOnly = true;
            if (txtLogs != null) txtLogs.IsReadOnly = true;

            if (btnCloseSerial != null) btnCloseSerial.IsEnabled = false;
            if (btnTcpDisconnect != null) btnTcpDisconnect.IsEnabled = false;

            InitializeHardwareValidation();
            InitializeAutoReconnect();

            Log("Application Started", Brushes.LightGreen);
            Log("Hercules-compatible mode active", Brushes.Cyan);
        }

        // ============================================================
        // ==================== SERIAL PORT ===========================
        // ============================================================

        #region Serial Port

        private void LoadCOMPorts()
        {
            try
            {
                if (cmbCOM != null)
                {
                    cmbCOM.Items.Clear();
                    string[] ports = SerialPort.GetPortNames()
                        .OrderBy(p =>
                        {
                            string num = new string(p.Where(char.IsDigit).ToArray());
                            int n;
                            return int.TryParse(num, out n) ? n : int.MaxValue;
                        })
                        .ToArray();

                    if (ports.Length > 0)
                    {
                        foreach (string port in ports) cmbCOM.Items.Add(port);
                    }
                    else
                    {
                        for (int i = 1; i <= 20; i++) cmbCOM.Items.Add("COM" + i);
                    }

                    if (cmbCOM.Items.Count > 0) cmbCOM.SelectedIndex = 0;
                }

                if (cmbBaud != null)
                {
                    cmbBaud.Items.Clear();
                    string[] baudRates = { "110", "300", "600", "1200", "2400", "4800", "9600",
                                          "14400", "19200", "38400", "56000", "57600", "115200",
                                          "128000", "230400", "256000", "460800", "921600" };
                    foreach (string baud in baudRates) cmbBaud.Items.Add(baud);
                    cmbBaud.SelectedItem = "9600";
                }

                if (cmbDataBits != null)
                {
                    cmbDataBits.Items.Clear();
                    foreach (string b in new[] { "5", "6", "7", "8" }) cmbDataBits.Items.Add(b);
                    cmbDataBits.SelectedItem = "8";
                }

                if (cmbParity != null)
                {
                    cmbParity.Items.Clear();
                    foreach (string p in new[] { "None", "Odd", "Even", "Mark", "Space" })
                        cmbParity.Items.Add(p);
                    cmbParity.SelectedItem = "None";
                }

                if (cmbHandshake != null)
                {
                    cmbHandshake.Items.Clear();
                    foreach (string h in new[] { "None", "RTS/CTS", "XOnXOff" })
                        cmbHandshake.Items.Add(h);
                    cmbHandshake.SelectedIndex = 0;
                }

                WriteSerialLog("COM Ports Loaded", Brushes.DeepSkyBlue, false);
            }
            catch (Exception ex)
            {
                WriteSerialLog($"Error loading COM ports: {ex.Message}", Brushes.Red, false);
            }
        }

        private Parity GetSelectedParity()
        {
            string p = (cmbParity?.Text ?? "None").Trim();
            if (p.Equals("Mark", StringComparison.OrdinalIgnoreCase)) return Parity.Mark;
            if (p.Equals("Space", StringComparison.OrdinalIgnoreCase)) return Parity.Space;
            try { return (Parity)Enum.Parse(typeof(Parity), p, true); }
            catch { return Parity.None; }
        }

        private Handshake GetSelectedHandshake()
        {
            string h = (cmbHandshake?.Text ?? "None").Trim();
            if (h.Equals("RTS/CTS", StringComparison.OrdinalIgnoreCase)) return Handshake.RequestToSend;
            if (h.Equals("XOnXOff", StringComparison.OrdinalIgnoreCase)) return Handshake.XOnXOff;
            return Handshake.None;
        }

        private void btnOpenSerial_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_serialPort != null && _serialPort.IsOpen)
                {
                    WriteSerialLog("PORT ALREADY OPEN", Brushes.Gold, false);
                    return;
                }

                string portName = (cmbCOM?.Text ?? "").Trim();
                if (string.IsNullOrEmpty(portName))
                {
                    WriteSerialLog("NO COM PORT SELECTED", Brushes.Red, false);
                    return;
                }

                int baud = 9600, dataBits = 8;
                try { baud = Convert.ToInt32(cmbBaud.Text); } catch { }
                try { dataBits = Convert.ToInt32(cmbDataBits.Text); } catch { }

                try { _serialPort?.Dispose(); } catch { }
                _serialPort = null;

                _serialPort = new SerialPort
                {
                    PortName = portName,
                    BaudRate = baud,
                    DataBits = dataBits,
                    Parity = GetSelectedParity(),
                    StopBits = StopBits.One,
                    Handshake = GetSelectedHandshake(),
                    DtrEnable = chkDTR?.IsChecked == true,
                    RtsEnable = chkRTS?.IsChecked == true,
                    ReadTimeout = 500,
                    WriteTimeout = 1000,
                    ReadBufferSize = 8192,
                    WriteBufferSize = 8192
                };

                _serialPort.DataReceived += Serial_DataReceived;
                _serialPort.ErrorReceived += Serial_ErrorReceived;
                _serialPort.Open();

                if (txtSerialStatus != null)
                {
                    txtSerialStatus.Text = "CONNECTED";
                    txtSerialStatus.Foreground = Brushes.LimeGreen;
                }

                if (btnOpenSerial != null) btnOpenSerial.IsEnabled = false;
                if (btnCloseSerial != null) btnCloseSerial.IsEnabled = true;

                UpdateModemLines();

                _reconnectAttempts = 0;
                if (txtReconnectStatus != null)
                    txtReconnectStatus.Text = "Connected";

                WriteSerialLog($"{portName} OPENED @ {baud} {dataBits}{GetSelectedParity()}",
                              Brushes.LimeGreen, false);
                Log($"SERIAL CONNECTED : {portName}", Brushes.LightGreen);
            }
            catch (UnauthorizedAccessException)
            {
                SetSerialErrorState();
                WriteSerialLog($"{cmbCOM?.Text} ACCESS DENIED - Port is in use", Brushes.Red, false);
            }
            catch (IOException ex)
            {
                SetSerialErrorState();
                WriteSerialLog($"{cmbCOM?.Text} DEVICE ERROR - {ex.Message}", Brushes.Red, false);
            }
            catch (Exception ex)
            {
                SetSerialErrorState();
                WriteSerialLog($"{cmbCOM?.Text} ERROR : {ex.Message}", Brushes.Red, false);
                Log(ex.Message, Brushes.Red);
            }
        }

        private void SetSerialErrorState()
        {
            if (txtSerialStatus != null)
            {
                txtSerialStatus.Text = "ERROR";
                txtSerialStatus.Foreground = Brushes.Red;
            }
            if (btnOpenSerial != null) btnOpenSerial.IsEnabled = true;
            if (btnCloseSerial != null) btnCloseSerial.IsEnabled = false;
        }

        private void btnCloseSerial_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_serialPort != null)
                {
                    try { _serialPort.DataReceived -= Serial_DataReceived; } catch { }
                    try { _serialPort.ErrorReceived -= Serial_ErrorReceived; } catch { }
                    try { if (_serialPort.IsOpen) _serialPort.Close(); } catch { }
                    try { _serialPort.Dispose(); } catch { }
                    _serialPort = null;
                }

                if (txtSerialStatus != null)
                {
                    txtSerialStatus.Text = "DISCONNECTED";
                    txtSerialStatus.Foreground = Brushes.Red;
                }

                if (btnOpenSerial != null) btnOpenSerial.IsEnabled = true;
                if (btnCloseSerial != null) btnCloseSerial.IsEnabled = false;

                if (txtReconnectStatus != null) txtReconnectStatus.Text = "Disconnected";

                WriteSerialLog("Serial Port Closed", Brushes.Orange, false);
                Log("Serial Disconnected", Brushes.Orange);

                SetModemOff();
            }
            catch (Exception ex)
            {
                WriteSerialLog(ex.Message, Brushes.Red, false);
            }
        }

        private void Serial_ErrorReceived(object sender, SerialErrorReceivedEventArgs e)
        {
            Dispatcher.BeginInvoke(new Action(() =>
            {
                WriteSerialLog($"Serial Error: {e.EventType}", Brushes.Orange, false);
            }));
        }

        private void Serial_DataReceived(object sender, SerialDataReceivedEventArgs e)
        {
            try
            {
                if (_serialPort == null || !_serialPort.IsOpen) return;

                int bytes = _serialPort.BytesToRead;
                if (bytes <= 0) return;

                byte[] buffer = new byte[bytes];
                int read = _serialPort.Read(buffer, 0, bytes);
                if (read <= 0) return;

                Interlocked.Add(ref rxBytes, read);

                byte[] chunk = new byte[read];
                Array.Copy(buffer, chunk, read);

                Dispatcher.BeginInvoke(new Action(() =>
                {
                    if (txtRX != null)
                        txtRX.Text = $"RX : {rxBytes} Bytes";

                    string displayData = FormatDisplayData(chunk, read, isHexMode, specialCharsMode);

                    if (isDeleteEOL)
                        displayData = displayData.Replace("\r", "").Replace("\n", "");

                    if (!isHideData)
                        WriteSerialLogNoTimestamp(displayData, Brushes.Lime);

                    UpdateModemLines();

                    if (chkAutoLog?.IsChecked == true)
                        ExportDataToCSV(chunk, "Serial_Data");
                }));
            }
            catch (Exception ex)
            {
                Dispatcher.BeginInvoke(new Action(() =>
                {
                    WriteSerialLog(ex.Message, Brushes.Red, false);
                }));
            }
        }

        // ==================== SEND BUTTONS ====================

        private void btnSend1_Click(object sender, RoutedEventArgs e)
            => SendSerialData(txtSend1?.Text ?? "", chkHex1?.IsChecked == true);

        private void btnSend2_Click(object sender, RoutedEventArgs e)
            => SendSerialData(txtSend2?.Text ?? "", chkHex2?.IsChecked == true);

        private void SendSerialData(string data, bool sendAsHex)
        {
            try
            {
                if (_serialPort == null || !_serialPort.IsOpen)
                {
                    WriteSerialLog("Serial Port Not Open", Brushes.Red, false);
                    return;
                }

                if (string.IsNullOrEmpty(data)) return;

                byte[] bytes;
                try
                {
                    bytes = BuildPayload(data, sendAsHex, isCRLF);
                }
                catch (FormatException)
                {
                    WriteSerialLog("Invalid HEX string (odd length or non-hex chars)", Brushes.Red, false);
                    return;
                }

                if (bytes.Length == 0) return;

                _serialPort.Write(bytes, 0, bytes.Length);

                Interlocked.Add(ref txBytes, bytes.Length);
                if (txtTX != null) txtTX.Text = $"TX : {txBytes} Bytes";

                if (isLocalEcho)
                {
                    string echoText = (sendAsHex || isHexMode)
                        ? BytesToHexString(bytes)
                        : SafeAsciiString(bytes);
                    WriteSerialLogNoTimestamp("TX: " + echoText, Brushes.DeepSkyBlue);
                }
            }
            catch (Exception ex)
            {
                WriteSerialLog($"Send Error: {ex.Message}", Brushes.Red, false);
            }
        }

        #endregion

        // ============================================================
        // ============ PAYLOAD BUILDER (SHARED) ======================
        // ============================================================

        /// <summary>
        /// Builds the byte payload for Serial / TCP Client / TCP Server.
        /// CR/LF is appended in BOTH ASCII and HEX modes when enabled.
        /// </summary>
        private byte[] BuildPayload(string data, bool sendAsHex, bool appendCRLF)
        {
            byte[] payload;

            if (sendAsHex)
            {
                payload = HexStringToByteArray(data);
            }
            else
            {
                payload = Encoding.ASCII.GetBytes(data);
            }

            if (appendCRLF)
            {
                byte[] crlf = { 0x0D, 0x0A };
                byte[] combined = new byte[payload.Length + crlf.Length];
                Array.Copy(payload, 0, combined, 0, payload.Length);
                Array.Copy(crlf, 0, combined, payload.Length, crlf.Length);
                payload = combined;
            }

            return payload;
        }

        /// <summary>
        /// Hercules-style HEX parser. Accepts spaces, tabs, dashes, commas,
        /// colons, semicolons, and 0x prefix (both cases).
        /// </summary>
        private byte[] HexStringToByteArray(string hex)
        {
            if (string.IsNullOrWhiteSpace(hex)) return new byte[0];

            string cleaned = hex
                .Replace(" ", "")
                .Replace("\t", "")
                .Replace("-", "")
                .Replace(",", "")
                .Replace(":", "")
                .Replace(";", "")
                .Replace("\r", "")
                .Replace("\n", "")
                .Replace("0x", "")   // ✅ lowercase
                .Replace("0X", "");  // ✅ uppercase

            if (cleaned.Length == 0) return new byte[0];

            if (cleaned.Length % 2 != 0)
                throw new FormatException("Hex length must be even");

            byte[] bytes = new byte[cleaned.Length / 2];
            for (int i = 0; i < bytes.Length; i++)
                bytes[i] = Convert.ToByte(cleaned.Substring(i * 2, 2), 16);

            return bytes;
        }

        private string BytesToHexString(byte[] data)
        {
            if (data == null || data.Length == 0) return "";
            StringBuilder sb = new StringBuilder(data.Length * 3);
            for (int i = 0; i < data.Length; i++)
            {
                sb.Append(data[i].ToString("X2"));
                if (i < data.Length - 1) sb.Append(' ');
            }
            return sb.ToString();
        }

        private string SafeAsciiString(byte[] data)
        {
            if (data == null || data.Length == 0) return "";
            StringBuilder sb = new StringBuilder(data.Length);
            foreach (byte b in data)
                sb.Append((b >= 32 && b < 127) ? (char)b : '.');
            return sb.ToString();
        }

        // ============================================================
        // ==================== TCP CLIENT ============================
        // ============================================================

        #region TCP Client

        private async void btnTcpConnect_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_tcpClient != null && _tcpClient.Connected)
                {
                    WriteTcpLog("ALREADY CONNECTED", Brushes.Gold);
                    return;
                }

                string ip = (txtTcpIP?.Text ?? "").Trim();
                int port;

                if (!IPAddress.TryParse(ip, out _))
                {
                    WriteTcpLog("INVALID IP ADDRESS", Brushes.Red);
                    return;
                }

                if (!int.TryParse(txtTcpPort?.Text, out port) || port < 1 || port > 65535)
                {
                    WriteTcpLog("INVALID PORT", Brushes.Red);
                    return;
                }

                SaveCurrentSettings();

                _tcpClient = new TcpClient { NoDelay = true };

                var connectTask = _tcpClient.ConnectAsync(ip, port);
                if (await Task.WhenAny(connectTask, Task.Delay(5000)) != connectTask)
                {
                    WriteTcpLog("CONNECTION TIMEOUT (5s)", Brushes.Red);
                    try { _tcpClient.Close(); } catch { }
                    _tcpClient = null;
                    return;
                }
                await connectTask;

                _tcpStream = _tcpClient.GetStream();
                _tcpClientCts = new CancellationTokenSource();

                if (txtTcpStatus != null)
                {
                    txtTcpStatus.Text = "CONNECTED";
                    txtTcpStatus.Foreground = Brushes.LimeGreen;
                }

                if (btnTcpConnect != null) btnTcpConnect.IsEnabled = false;
                if (btnTcpDisconnect != null) btnTcpDisconnect.IsEnabled = true;

                _reconnectAttempts = 0;

                WriteTcpLog($"TCP CONNECTED : {ip}:{port}", Brushes.LimeGreen);

                _ = Task.Run(() => TcpClientReceiveLoop(_tcpClientCts.Token));
            }
            catch (Exception ex)
            {
                if (txtTcpStatus != null)
                {
                    txtTcpStatus.Text = "ERROR";
                    txtTcpStatus.Foreground = Brushes.Red;
                }
                WriteTcpLog("TCP CONNECTION FAILED : " + ex.Message, Brushes.Red);
            }
        }

        private void btnTcpDisconnect_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                try { _tcpClientCts?.Cancel(); } catch { }
                try { _tcpStream?.Close(); } catch { }
                try { _tcpClient?.Close(); } catch { }
                _tcpStream = null;
                _tcpClient = null;
                _tcpClientCts = null;

                if (txtTcpStatus != null)
                {
                    txtTcpStatus.Text = "DISCONNECTED";
                    txtTcpStatus.Foreground = Brushes.Red;
                }

                if (btnTcpConnect != null) btnTcpConnect.IsEnabled = true;
                if (btnTcpDisconnect != null) btnTcpDisconnect.IsEnabled = false;

                WriteTcpLog("TCP DISCONNECTED", Brushes.Orange);
            }
            catch { }
        }

        private async void btnTcpSend_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_tcpClient == null || !_tcpClient.Connected || _tcpStream == null)
                {
                    WriteTcpLog("TCP NOT CONNECTED", Brushes.Red);
                    return;
                }

                string data = txtTcpSend?.Text ?? "";
                if (string.IsNullOrEmpty(data)) return;

                bool sendAsHex = chkTcpHex?.IsChecked == true;
                byte[] bytes;

                try
                {
                    bytes = BuildPayload(data, sendAsHex, isTcpCRLF);
                }
                catch (FormatException)
                {
                    WriteTcpLog("Invalid HEX string", Brushes.Red);
                    return;
                }

                if (bytes.Length == 0) return;

                await _tcpStream.WriteAsync(bytes, 0, bytes.Length);

                Interlocked.Add(ref txBytes, bytes.Length);
                if (txtTX != null) txtTX.Text = $"TX : {txBytes} Bytes";

                if (isTcpLocalEcho)
                {
                    string echoText = (sendAsHex || isTcpHexMode)
                        ? BytesToHexString(bytes)
                        : SafeAsciiString(bytes);
                    WriteTcpLog("TX: " + echoText, Brushes.DeepSkyBlue);
                }

                // Hercules does NOT clear the send box
                // txtTcpSend.Clear();  <-- intentionally removed
            }
            catch (Exception ex)
            {
                WriteTcpLog("TCP SEND ERROR : " + ex.Message, Brushes.Red);
            }
        }

        private async Task TcpClientReceiveLoop(CancellationToken token)
        {
            byte[] buffer = new byte[8192];

            try
            {
                while (!token.IsCancellationRequested &&
                       _tcpClient != null && _tcpClient.Connected &&
                       _tcpStream != null)
                {
                    int count = await _tcpStream.ReadAsync(buffer, 0, buffer.Length, token);
                    if (count <= 0) break;

                    Interlocked.Add(ref rxBytes, count);

                    byte[] chunk = new byte[count];
                    Array.Copy(buffer, chunk, count);

                    Dispatcher.BeginInvoke(new Action(() =>
                    {
                        if (txtRX != null) txtRX.Text = $"RX : {rxBytes} Bytes";

                        string displayData = FormatDisplayData(chunk, count, isTcpHexMode, tcpSpecialCharsMode);
                        if (isTcpDeleteEOL)
                            displayData = displayData.Replace("\r", "").Replace("\n", "");

                        if (!isTcpHideData)
                            WriteTcpLogNoTimestamp(displayData, Brushes.LimeGreen);

                        if (chkAutoLog?.IsChecked == true)
                            ExportDataToCSV(chunk, "TCP_Client_Data");
                    }));
                }
            }
            catch (OperationCanceledException) { }
            catch (ObjectDisposedException) { }
            catch
            {
                Dispatcher.BeginInvoke(new Action(() =>
                {
                    if (_tcpClient != null && _tcpClient.Connected)
                        WriteTcpLog("TCP RECEIVE STOPPED", Brushes.Red);
                }));
            }
        }

        #endregion

        // ============================================================
        // ==================== TCP SERVER ============================
        // ============================================================

        #region TCP Server

        private void TcpSrv_Start_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_tcpServer != null)
                {
                    WriteTcpServerLog("TCP SERVER ALREADY RUNNING", Brushes.Gold, false);
                    return;
                }

                int port;
                if (!int.TryParse(TcpSrv_Port?.Text?.Trim(), out port) || port < 1 || port > 65535)
                {
                    WriteTcpServerLog("INVALID PORT", Brushes.Red, false);
                    return;
                }

                if (!CheckPortAvailability(port))
                {
                    WriteTcpServerLog($"PORT {port} IS ALREADY IN USE", Brushes.Red, false);
                    return;
                }

                SaveCurrentSettings();

                _tcpServerCts = new CancellationTokenSource();
                _tcpServer = new TcpListener(IPAddress.Any, port);
                _tcpServer.Start();

                WriteTcpServerLog($"TCP SERVER STARTED ON PORT {port}", Brushes.LimeGreen, false);
                WriteTcpServerLog("Waiting for clients...", Brushes.Cyan, false);

                // Fire-and-forget so UI stays responsive
                _ = Task.Run(() => AcceptTcpServerClientsAsync(_tcpServerCts.Token));
            }
            catch (ObjectDisposedException) { }
            catch (Exception ex)
            {
                WriteTcpServerLog("SERVER ERROR : " + ex.Message, Brushes.Red, false);
                _tcpServer = null;
            }
        }

        private async Task AcceptTcpServerClientsAsync(CancellationToken token)
        {
            while (!token.IsCancellationRequested && _tcpServer != null)
            {
                try
                {
                    TcpClient client = await _tcpServer.AcceptTcpClientAsync();
                    client.NoDelay = true;

                    lock (_tcpServerClientsLock)
                        _tcpServerClients.Add(client);

                    string endpoint = client.Client.RemoteEndPoint?.ToString() ?? "Unknown";

                    Dispatcher.BeginInvoke(new Action(() =>
                    {
                        WriteTcpServerLog("CLIENT CONNECTED : " + endpoint, Brushes.LimeGreen, false);
                    }));

                    _ = Task.Run(() => ReadTcpServerClientAsync(client, token));
                }
                catch (ObjectDisposedException) { break; }
                catch (OperationCanceledException) { break; }
                catch (Exception ex)
                {
                    Dispatcher.BeginInvoke(new Action(() =>
                    {
                        WriteTcpServerLog("ACCEPT ERROR : " + ex.Message, Brushes.Red, false);
                    }));
                }
            }
        }

        private async Task ReadTcpServerClientAsync(TcpClient client, CancellationToken token)
        {
            byte[] buffer = new byte[8192];
            NetworkStream stream = null;

            try
            {
                stream = client.GetStream();
                string endpoint = client.Client.RemoteEndPoint?.ToString() ?? "Client";

                while (!token.IsCancellationRequested && client.Connected)
                {
                    int count = await stream.ReadAsync(buffer, 0, buffer.Length, token);
                    if (count <= 0) break;

                    Interlocked.Add(ref rxBytes, count);

                    byte[] chunk = new byte[count];
                    Array.Copy(buffer, chunk, count);

                    Dispatcher.BeginInvoke(new Action(() =>
                    {
                        if (txtRX != null) txtRX.Text = $"RX : {rxBytes} Bytes";

                        string displayData = FormatDisplayData(chunk, count, isTcpSrvHexMode, tcpSrvSpecialCharsMode);
                        if (isTcpSrvDeleteEOL)
                            displayData = displayData.Replace("\r", "").Replace("\n", "");

                        if (!isTcpSrvHideData)
                            WriteTcpServerLogNoTimestamp($"[{endpoint}] RX: {displayData}", Brushes.LimeGreen);

                        if (chkAutoLog?.IsChecked == true)
                            ExportDataToCSV(chunk, "TCP_Server_Data");
                    }));
                }
            }
            catch (OperationCanceledException) { }
            catch { }
            finally
            {
                lock (_tcpServerClientsLock)
                    _tcpServerClients.Remove(client);

                try { stream?.Close(); } catch { }
                try { client?.Close(); } catch { }

                Dispatcher.BeginInvoke(new Action(() =>
                {
                    WriteTcpServerLog("CLIENT DISCONNECTED", Brushes.Orange, false);
                }));
            }
        }

        private async void TcpSrv_Send_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                List<TcpClient> targets;
                lock (_tcpServerClientsLock)
                    targets = _tcpServerClients.Where(c => c.Connected).ToList();

                if (targets.Count == 0)
                {
                    WriteTcpServerLog("NO CLIENT CONNECTED", Brushes.Red, false);
                    return;
                }

                string text = TcpSrv_Send?.Text ?? "";
                if (string.IsNullOrEmpty(text)) return;

                bool sendHex = TcpSrv_Hex?.IsChecked == true;
                byte[] data;

                try
                {
                    data = BuildPayload(text, sendHex, isTcpSrvCRLF);
                }
                catch (FormatException)
                {
                    WriteTcpServerLog("Invalid HEX string", Brushes.Red, false);
                    return;
                }

                if (data.Length == 0) return;

                int delivered = 0;
                foreach (var client in targets)
                {
                    try
                    {
                        var ns = client.GetStream();
                        await ns.WriteAsync(data, 0, data.Length);
                        delivered++;
                    }
                    catch { }
                }

                Interlocked.Add(ref txBytes, (long)data.Length * delivered);
                if (txtTX != null) txtTX.Text = $"TX : {txBytes} Bytes";

                if (isTcpSrvLocalEcho)
                {
                    string echoText = (sendHex || isTcpSrvHexMode)
                        ? BytesToHexString(data)
                        : SafeAsciiString(data);
                    WriteTcpServerLog("TX: " + echoText, Brushes.DeepSkyBlue);
                }

                // Hercules does NOT clear the send box
                // TcpSrv_Send.Clear();  <-- intentionally removed
            }
            catch (Exception ex)
            {
                WriteTcpServerLog("SEND ERROR : " + ex.Message, Brushes.Red, false);
            }
        }

        private void TcpSrv_Stop_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                _tcpServerCts?.Cancel();

                lock (_tcpServerClientsLock)
                {
                    foreach (var c in _tcpServerClients)
                        try { c.Close(); } catch { }
                    _tcpServerClients.Clear();
                }

                try { _tcpServer?.Stop(); } catch { }
                _tcpServer = null;
                _tcpServerCts = null;

                WriteTcpServerLog("TCP SERVER STOPPED", Brushes.Orange, false);
            }
            catch (Exception ex)
            {
                WriteTcpServerLog("SERVER STOP ERROR : " + ex.Message, Brushes.Red, false);
            }
        }

        private void TcpSrv_Clear_Click(object sender, RoutedEventArgs e)
        {
            if (TcpSrv_Log != null) TcpSrv_Log.Document.Blocks.Clear();
        }

        #endregion

        // ============================================================
        // ============ DISPLAY FORMATTING (HERCULES) =================
        // ============================================================

        #region Formatting

        private string FormatDisplayData(byte[] buffer, int count, bool hexMode, string specialChars)
        {
            if (buffer == null || count <= 0) return string.Empty;

            if (hexMode)
            {
                byte[] slice = new byte[count];
                Array.Copy(buffer, slice, count);
                return BytesToHexString(slice);
            }

            StringBuilder result = new StringBuilder(count);

            for (int i = 0; i < count; i++)
            {
                byte b = buffer[i];

                if (b == 0x0D) { result.Append('\r'); continue; }
                if (b == 0x0A) { result.Append('\n'); continue; }
                if (b == 0x09) { result.Append('\t'); continue; }

                if (b >= 32 && b <= 126)
                {
                    result.Append((char)b);
                    continue;
                }

                switch (specialChars)
                {
                    case "Dots": result.Append('.'); break;
                    case "Hex": result.Append($"[{b:X2}]"); break;
                    case "Decimal": result.Append($"[{b}]"); break;
                    default: result.Append(GetAsciiName(b)); break;
                }
            }

            return result.ToString();
        }

        private string GetAsciiName(byte b)
        {
            switch (b)
            {
                case 0x00: return "NULL";
                case 0x01: return "SOH";
                case 0x02: return "STX";
                case 0x03: return "ETX";
                case 0x04: return "EOT";
                case 0x05: return "ENQ";
                case 0x06: return "ACK";
                case 0x07: return "BEL";
                case 0x08: return "BS";
                case 0x0B: return "VT";
                case 0x0C: return "FF";
                case 0x0E: return "SO";
                case 0x0F: return "SI";
                case 0x10: return "DLE";
                case 0x11: return "DC1";
                case 0x12: return "DC2";
                case 0x13: return "DC3";
                case 0x14: return "DC4";
                case 0x15: return "NAK";
                case 0x16: return "SYN";
                case 0x17: return "ETB";
                case 0x18: return "CAN";
                case 0x19: return "EM";
                case 0x1A: return "SUB";
                case 0x1B: return "ESC";
                case 0x1C: return "FS";
                case 0x1D: return "GS";
                case 0x1E: return "RS";
                case 0x1F: return "US";
                case 0x7F: return "DEL";
                default: return $"[{b:X2}]";
            }
        }

        #endregion

        // ============================================================
        // ==================== MODBUS ================================
        // ============================================================

        #region Modbus

        public class ModbusManager
        {
            private SerialPort _sp;
            private NetworkStream _ns;

            public ModbusManager(SerialPort sp) { _sp = sp; }

            public ModbusManager(TcpClient tc)
            {
                if (tc != null && tc.Connected) _ns = tc.GetStream();
            }

            public byte[] ReadHoldingRegisters(byte slave, ushort start, ushort count)
            {
                byte[] req = new byte[8];
                req[0] = slave; req[1] = 0x03;
                req[2] = (byte)(start >> 8); req[3] = (byte)(start & 0xFF);
                req[4] = (byte)(count >> 8); req[5] = (byte)(count & 0xFF);
                ushort crc = ModbusCRC16(req, 0, 6);
                req[6] = (byte)(crc & 0xFF); req[7] = (byte)(crc >> 8);
                return Send(req);
            }

            public byte[] WriteSingleRegister(byte slave, ushort addr, ushort val)
            {
                byte[] req = new byte[8];
                req[0] = slave; req[1] = 0x06;
                req[2] = (byte)(addr >> 8); req[3] = (byte)(addr & 0xFF);
                req[4] = (byte)(val >> 8); req[5] = (byte)(val & 0xFF);
                ushort crc = ModbusCRC16(req, 0, 6);
                req[6] = (byte)(crc & 0xFF); req[7] = (byte)(crc >> 8);
                return Send(req);
            }

            private byte[] Send(byte[] req)
            {
                if (_sp != null && _sp.IsOpen)
                {
                    try { _sp.DiscardInBuffer(); } catch { }
                    _sp.Write(req, 0, req.Length);
                    Thread.Sleep(150);
                    int n = _sp.BytesToRead;
                    if (n > 0)
                    {
                        byte[] r = new byte[n];
                        _sp.Read(r, 0, n);
                        return r;
                    }
                }
                else if (_ns != null)
                {
                    _ns.Write(req, 0, req.Length);
                    _ns.Flush();
                    byte[] r = new byte[256];
                    int n = _ns.Read(r, 0, r.Length);
                    byte[] result = new byte[n];
                    Array.Copy(r, result, n);
                    return result;
                }
                return null;
            }

            private ushort ModbusCRC16(byte[] data, int start, int len)
            {
                ushort crc = 0xFFFF;
                for (int i = start; i < start + len; i++)
                {
                    crc ^= data[i];
                    for (int j = 0; j < 8; j++)
                        crc = (crc & 1) != 0 ? (ushort)((crc >> 1) ^ 0xA001) : (ushort)(crc >> 1);
                }
                return crc;
            }
        }

        private void SendModbusCommand()
        {
            try
            {
                if (_serialPort == null || !_serialPort.IsOpen)
                {
                    WriteSerialLog("Serial port not open for Modbus", Brushes.Red, false);
                    return;
                }

                byte slave = 1;
                if (!string.IsNullOrEmpty(txtModbusSlaveId?.Text))
                    byte.TryParse(txtModbusSlaveId.Text, out slave);

                _modbusManager = new ModbusManager(_serialPort);
                byte[] response = _modbusManager.ReadHoldingRegisters(slave, 0, 10);

                if (response != null && response.Length > 0)
                {
                    WriteSerialLog("Modbus RX: " + BytesToHexString(response), Brushes.LimeGreen, false);
                    if (chkAutoLog?.IsChecked == true) ExportDataToCSV(response, "Modbus_Data");
                }
                else WriteSerialLog("No Modbus response", Brushes.Red, false);
            }
            catch (Exception ex)
            {
                WriteSerialLog($"Modbus Error: {ex.Message}", Brushes.Red, false);
            }
        }

        private void btnModbusRead_Click(object sender, RoutedEventArgs e) => SendModbusCommand();

        private void btnModbusWrite_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (_serialPort == null || !_serialPort.IsOpen)
                {
                    WriteSerialLog("Serial port not open for Modbus", Brushes.Red, false);
                    return;
                }

                byte slave = 1;
                if (!string.IsNullOrEmpty(txtModbusSlaveId?.Text))
                    byte.TryParse(txtModbusSlaveId.Text, out slave);

                _modbusManager = new ModbusManager(_serialPort);
                byte[] response = _modbusManager.WriteSingleRegister(slave, 0, 0);

                if (response != null)
                    WriteSerialLog("Modbus TX OK: " + BytesToHexString(response), Brushes.LimeGreen, false);
            }
            catch (Exception ex)
            {
                WriteSerialLog($"Modbus Write Error: {ex.Message}", Brushes.Red, false);
            }
        }

        private void btnModbusSend_Click(object sender, RoutedEventArgs e) => SendModbusCommand();

        #endregion

        // ============================================================
        // ==================== LOGGING ===============================
        // ============================================================

        #region Logging

        private void WriteSerialLog(string message, Brush color, bool showTime = true)
        {
            try
            {
                if (isHideData) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                string final = showTime ? $"[{DateTime.Now:HH:mm:ss.fff}] {message}" : message;
                p.Inlines.Add(new Run(final) { Foreground = color });

                if (txtSerialLogs != null)
                {
                    txtSerialLogs.Document.Blocks.Add(p);
                    TrimIfNeeded(txtSerialLogs);
                    txtSerialLogs.ScrollToEnd();
                }
            }
            catch { }
        }

        private void WriteSerialLogNoTimestamp(string message, Brush color)
        {
            try
            {
                if (isHideData || string.IsNullOrEmpty(message)) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                p.Inlines.Add(new Run(message) { Foreground = color });

                if (txtSerialLogs != null)
                {
                    txtSerialLogs.Document.Blocks.Add(p);
                    TrimIfNeeded(txtSerialLogs);
                    txtSerialLogs.ScrollToEnd();
                }
            }
            catch { }
        }

        private void WriteTcpLog(string message, Brush color)
        {
            try
            {
                if (isTcpHideData) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                p.Inlines.Add(new Run($"[{DateTime.Now:HH:mm:ss.fff}] {message}") { Foreground = color });

                if (txtTcpLogs != null)
                {
                    txtTcpLogs.Document.Blocks.Add(p);
                    TrimIfNeeded(txtTcpLogs);
                    txtTcpLogs.ScrollToEnd();
                }
            }
            catch { }
        }

        private void WriteTcpLogNoTimestamp(string message, Brush color)
        {
            try
            {
                if (isTcpHideData || string.IsNullOrEmpty(message)) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                p.Inlines.Add(new Run(message) { Foreground = color });

                if (txtTcpLogs != null)
                {
                    txtTcpLogs.Document.Blocks.Add(p);
                    TrimIfNeeded(txtTcpLogs);
                    txtTcpLogs.ScrollToEnd();
                }
            }
            catch { }
        }

        private void WriteTcpServerLog(string message, Brush color, bool showTime = true)
        {
            try
            {
                if (isTcpSrvHideData) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                string final = showTime ? $"[{DateTime.Now:HH:mm:ss.fff}] {message}" : message;
                p.Inlines.Add(new Run(final) { Foreground = color });

                if (TcpSrv_Log != null)
                {
                    TcpSrv_Log.Document.Blocks.Add(p);
                    TrimIfNeeded(TcpSrv_Log);
                    TcpSrv_Log.ScrollToEnd();
                }
            }
            catch { }
        }

        private void WriteTcpServerLogNoTimestamp(string message, Brush color)
        {
            try
            {
                if (isTcpSrvHideData || string.IsNullOrEmpty(message)) return;

                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                p.Inlines.Add(new Run(message) { Foreground = color });

                if (TcpSrv_Log != null)
                {
                    TcpSrv_Log.Document.Blocks.Add(p);
                    TrimIfNeeded(TcpSrv_Log);
                    TcpSrv_Log.ScrollToEnd();
                }
            }
            catch { }
        }

        private void Log(string message, Brush color)
        {
            try
            {
                Paragraph p = new Paragraph { Margin = new Thickness(0) };
                p.Inlines.Add(new Run($"[{DateTime.Now:HH:mm:ss}] {message}") { Foreground = color });

                if (txtLogs != null)
                {
                    txtLogs.Document.Blocks.Add(p);
                    TrimIfNeeded(txtLogs);
                    txtLogs.ScrollToEnd();
                }

                SaveLogToFile(message);
            }
            catch { }
        }

        private void TrimIfNeeded(RichTextBox box)
        {
            try
            {
                if (box.Document.Blocks.Count > MAX_LOG_BLOCKS)
                {
                    for (int i = 0; i < TRIM_LOG_BLOCKS; i++)
                        box.Document.Blocks.Remove(box.Document.Blocks.FirstBlock);
                }
            }
            catch { }
        }

        private void SaveLogToFile(string text)
        {
            try { File.AppendAllText("logs.txt", $"[{DateTime.Now:HH:mm:ss}] {text}\n"); }
            catch { }
        }

        #endregion

        // ============================================================
        // ============ MENU HANDLERS (HERCULES) ======================
        // ============================================================

        #region Menu Handlers

        // ---------- SERIAL ----------
        private void menuHexEnable_Click(object sender, RoutedEventArgs e)
        {
            isHexMode = menuHexEnable.IsChecked;
            WriteSerialLog("HEX Display : " + (isHexMode ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuCRLF_Click(object sender, RoutedEventArgs e)
        {
            isCRLF = menuCRLF.IsChecked;
            WriteSerialLog("CR/LF Append : " + (isCRLF ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuLocalEcho_Click(object sender, RoutedEventArgs e)
        {
            isLocalEcho = menuLocalEcho.IsChecked;
            WriteSerialLog("Local Echo : " + (isLocalEcho ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuDeleteEOL_Click(object sender, RoutedEventArgs e)
        {
            isDeleteEOL = menuDeleteEOL.IsChecked;
            WriteSerialLog("Delete EOL : " + (isDeleteEOL ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuNVT_Click(object sender, RoutedEventArgs e)
        {
            isNVT = menuNVT.IsChecked;
            WriteSerialLog("NVT : " + (isNVT ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuAscii_Click(object sender, RoutedEventArgs e)
        {
            specialCharsMode = "ASCII";
            if (menuDots != null) menuDots.IsChecked = false;
            if (menuHexadecimal != null) menuHexadecimal.IsChecked = false;
            if (menuDecimal != null) menuDecimal.IsChecked = false;
            WriteSerialLog("Special Chars: ASCII Names", Brushes.DeepSkyBlue, false);
        }

        private void menuDots_Click(object sender, RoutedEventArgs e)
        {
            specialCharsMode = "Dots";
            if (menuAscii != null) menuAscii.IsChecked = false;
            if (menuHexadecimal != null) menuHexadecimal.IsChecked = false;
            if (menuDecimal != null) menuDecimal.IsChecked = false;
            WriteSerialLog("Special Chars: Dots", Brushes.DeepSkyBlue, false);
        }

        private void menuHexadecimal_Click(object sender, RoutedEventArgs e)
        {
            specialCharsMode = "Hex";
            if (menuAscii != null) menuAscii.IsChecked = false;
            if (menuDots != null) menuDots.IsChecked = false;
            if (menuDecimal != null) menuDecimal.IsChecked = false;
            WriteSerialLog("Special Chars: Hexadecimal", Brushes.DeepSkyBlue, false);
        }

        private void menuDecimal_Click(object sender, RoutedEventArgs e)
        {
            specialCharsMode = "Decimal";
            if (menuAscii != null) menuAscii.IsChecked = false;
            if (menuDots != null) menuDots.IsChecked = false;
            if (menuHexadecimal != null) menuHexadecimal.IsChecked = false;
            WriteSerialLog("Special Chars: Decimal", Brushes.DeepSkyBlue, false);
        }

        private void menuTextMode_Click(object sender, RoutedEventArgs e)
        {
            WriteSerialLog("Text Mode : " + (menuTextMode.IsChecked ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuWordWrap_Click(object sender, RoutedEventArgs e)
        {
            isWordWrap = menuWordWrap.IsChecked;
            if (txtSerialLogs != null)
                txtSerialLogs.HorizontalScrollBarVisibility = isWordWrap
                    ? ScrollBarVisibility.Disabled : ScrollBarVisibility.Auto;
        }

        private void menuHideData_Click(object sender, RoutedEventArgs e)
        {
            isHideData = menuHideData.IsChecked;
        }

        private void menuCopy_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                var tr = new TextRange(txtSerialLogs.Document.ContentStart, txtSerialLogs.Document.ContentEnd);
                Clipboard.SetText(tr.Text);
            }
            catch { }
        }

        private void menuPaste_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (Clipboard.ContainsText() && txtSend1 != null)
                    txtSend1.Text = Clipboard.GetText();
            }
            catch { }
        }

        private void menuClear_Click(object sender, RoutedEventArgs e)
        {
            if (txtSerialLogs != null) txtSerialLogs.Document.Blocks.Clear();
        }

        // ---------- TCP CLIENT ----------
        private void menuTcpHexEnable_Click(object sender, RoutedEventArgs e)
        {
            isTcpHexMode = menuTcpHexEnable.IsChecked;
            WriteTcpLog("HEX Display : " + (isTcpHexMode ? "ON" : "OFF"), Brushes.DeepSkyBlue);
        }

        private void menuTcpCRLF_Click(object sender, RoutedEventArgs e)
        {
            isTcpCRLF = menuTcpCRLF.IsChecked;
            WriteTcpLog("CR/LF : " + (isTcpCRLF ? "ON" : "OFF"), Brushes.DeepSkyBlue);
        }

        private void menuTcpLocalEcho_Click(object sender, RoutedEventArgs e)
        {
            isTcpLocalEcho = menuTcpLocalEcho.IsChecked;
        }

        private void menuTcpDeleteEOL_Click(object sender, RoutedEventArgs e)
        {
            isTcpDeleteEOL = menuTcpDeleteEOL.IsChecked;
        }

        private void menuTcpNVT_Click(object sender, RoutedEventArgs e)
        {
            isTcpNVT = menuTcpNVT.IsChecked;
        }

        private void menuTcpAscii_Click(object sender, RoutedEventArgs e)
        {
            tcpSpecialCharsMode = "ASCII";
            if (menuTcpDots != null) menuTcpDots.IsChecked = false;
            if (menuTcpHexadecimal != null) menuTcpHexadecimal.IsChecked = false;
            if (menuTcpDecimal != null) menuTcpDecimal.IsChecked = false;
        }

        private void menuTcpDots_Click(object sender, RoutedEventArgs e)
        {
            tcpSpecialCharsMode = "Dots";
            if (menuTcpAscii != null) menuTcpAscii.IsChecked = false;
            if (menuTcpHexadecimal != null) menuTcpHexadecimal.IsChecked = false;
            if (menuTcpDecimal != null) menuTcpDecimal.IsChecked = false;
        }

        private void menuTcpHexadecimal_Click(object sender, RoutedEventArgs e)
        {
            tcpSpecialCharsMode = "Hex";
            if (menuTcpAscii != null) menuTcpAscii.IsChecked = false;
            if (menuTcpDots != null) menuTcpDots.IsChecked = false;
            if (menuTcpDecimal != null) menuTcpDecimal.IsChecked = false;
        }

        private void menuTcpDecimal_Click(object sender, RoutedEventArgs e)
        {
            tcpSpecialCharsMode = "Decimal";
            if (menuTcpAscii != null) menuTcpAscii.IsChecked = false;
            if (menuTcpDots != null) menuTcpDots.IsChecked = false;
            if (menuTcpHexadecimal != null) menuTcpHexadecimal.IsChecked = false;
        }

        private void menuTcpTextMode_Click(object sender, RoutedEventArgs e) { }

        private void menuTcpWordWrap_Click(object sender, RoutedEventArgs e)
        {
            isTcpWordWrap = menuTcpWordWrap.IsChecked;
            if (txtTcpLogs != null)
                txtTcpLogs.HorizontalScrollBarVisibility = isTcpWordWrap
                    ? ScrollBarVisibility.Disabled : ScrollBarVisibility.Auto;
        }

        private void menuTcpHideData_Click(object sender, RoutedEventArgs e) { isTcpHideData = menuTcpHideData.IsChecked; }

        private void menuTcpCopy_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                var tr = new TextRange(txtTcpLogs.Document.ContentStart, txtTcpLogs.Document.ContentEnd);
                Clipboard.SetText(tr.Text);
            }
            catch { }
        }

        private void menuTcpPaste_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (Clipboard.ContainsText() && txtTcpSend != null)
                    txtTcpSend.Text = Clipboard.GetText();
            }
            catch { }
        }

        private void menuTcpClear_Click(object sender, RoutedEventArgs e)
        {
            if (txtTcpLogs != null) txtTcpLogs.Document.Blocks.Clear();
        }

        // ---------- TCP SERVER ----------
        private void menuTcpSrvHexEnable_Click(object sender, RoutedEventArgs e)
        {
            isTcpSrvHexMode = menuTcpSrvHexEnable.IsChecked;
            WriteTcpServerLog("HEX Display : " + (isTcpSrvHexMode ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuTcpSrvCRLF_Click(object sender, RoutedEventArgs e) { isTcpSrvCRLF = menuTcpSrvCRLF.IsChecked; }
        private void menuTcpSrvLocalEcho_Click(object sender, RoutedEventArgs e) { isTcpSrvLocalEcho = menuTcpSrvLocalEcho.IsChecked; }
        private void menuTcpSrvDeleteEOL_Click(object sender, RoutedEventArgs e) { isTcpSrvDeleteEOL = menuTcpSrvDeleteEOL.IsChecked; }
        private void menuTcpSrvNVT_Click(object sender, RoutedEventArgs e)
        {
            isTcpSrvNVT = menuTcpSrvNVT.IsChecked;
            WriteTcpServerLog("NVT : " + (isTcpSrvNVT ? "ON" : "OFF"), Brushes.DeepSkyBlue, false);
        }

        private void menuTcpSrvAscii_Click(object sender, RoutedEventArgs e)
        {
            tcpSrvSpecialCharsMode = "ASCII";
            if (menuTcpSrvDots != null) menuTcpSrvDots.IsChecked = false;
            if (menuTcpSrvHexadecimal != null) menuTcpSrvHexadecimal.IsChecked = false;
            if (menuTcpSrvDecimal != null) menuTcpSrvDecimal.IsChecked = false;
        }

        private void menuTcpSrvDots_Click(object sender, RoutedEventArgs e)
        {
            tcpSrvSpecialCharsMode = "Dots";
            if (menuTcpSrvAscii != null) menuTcpSrvAscii.IsChecked = false;
            if (menuTcpSrvHexadecimal != null) menuTcpSrvHexadecimal.IsChecked = false;
            if (menuTcpSrvDecimal != null) menuTcpSrvDecimal.IsChecked = false;
        }

        private void menuTcpSrvHexadecimal_Click(object sender, RoutedEventArgs e)
        {
            tcpSrvSpecialCharsMode = "Hex";
            if (menuTcpSrvAscii != null) menuTcpSrvAscii.IsChecked = false;
            if (menuTcpSrvDots != null) menuTcpSrvDots.IsChecked = false;
            if (menuTcpSrvDecimal != null) menuTcpSrvDecimal.IsChecked = false;
        }

        private void menuTcpSrvDecimal_Click(object sender, RoutedEventArgs e)
        {
            tcpSrvSpecialCharsMode = "Decimal";
            if (menuTcpSrvAscii != null) menuTcpSrvAscii.IsChecked = false;
            if (menuTcpSrvDots != null) menuTcpSrvDots.IsChecked = false;
            if (menuTcpSrvHexadecimal != null) menuTcpSrvHexadecimal.IsChecked = false;
        }

        private void menuTcpSrvTextMode_Click(object sender, RoutedEventArgs e) { }

        private void menuTcpSrvWordWrap_Click(object sender, RoutedEventArgs e)
        {
            isTcpSrvWordWrap = menuTcpSrvWordWrap.IsChecked;
            if (TcpSrv_Log != null)
                TcpSrv_Log.HorizontalScrollBarVisibility = isTcpSrvWordWrap
                    ? ScrollBarVisibility.Disabled : ScrollBarVisibility.Auto;
        }

        private void menuTcpSrvHideData_Click(object sender, RoutedEventArgs e) { isTcpSrvHideData = menuTcpSrvHideData.IsChecked; }

        private void menuTcpSrvCopy_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                var tr = new TextRange(TcpSrv_Log.Document.ContentStart, TcpSrv_Log.Document.ContentEnd);
                Clipboard.SetText(tr.Text);
            }
            catch { }
        }

        private void menuTcpSrvPaste_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                if (Clipboard.ContainsText() && TcpSrv_Send != null)
                    TcpSrv_Send.Text = Clipboard.GetText();
            }
            catch { }
        }

        private void menuTcpSrvClear_Click(object sender, RoutedEventArgs e)
        {
            if (TcpSrv_Log != null) TcpSrv_Log.Document.Blocks.Clear();
        }

        #endregion

        // ============================================================
        // ============ NETWORK / DISCOVERY ===========================
        // ============================================================

        #region Network

        private bool CheckPortAvailability(int port)
        {
            try
            {
                var props = IPGlobalProperties.GetIPGlobalProperties();
                return !props.GetActiveTcpListeners().Any(ep => ep.Port == port);
            }
            catch { return true; }
        }

        private async void btnFindDevices_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                Devices.Clear();
                if (txtStatus != null)
                {
                    txtStatus.Text = "SCANNING";
                    txtStatus.Foreground = Brushes.Gold;
                }

                Log("Scanning network...", Brushes.Yellow);
                await ScanNetwork();

                if (txtStatus != null)
                {
                    txtStatus.Text = "READY";
                    txtStatus.Foreground = Brushes.LightGreen;
                }
                Log("Scan completed", Brushes.LightGreen);
            }
            catch (Exception ex) { Log(ex.Message, Brushes.Red); }
        }

        private async Task ScanNetwork()
        {
            try
            {
                string subnet = GetLocalSubnet();
                if (string.IsNullOrEmpty(subnet)) return;

                Log($"Scanning {subnet}.1-254", Brushes.Yellow);

                var tasks = new List<Task>();
                for (int i = 1; i <= 254; i++)
                {
                    int ip = i;
                    tasks.Add(Task.Run(async () =>
                    {
                        string fullIp = $"{subnet}.{ip}";
                        if (await PingHost(fullIp))
                        {
                            Dispatcher.BeginInvoke(new Action(() =>
                            {
                                Devices.Add(new DeviceModel
                                {
                                    ModuleName = $"Device_{ip}",
                                    IPAddress = fullIp,
                                    DeviceType = "Network Device",
                                    FirmwareVersion = "Unknown",
                                    MACAddress = "Unknown",
                                    Status = "Online",
                                    ResponseTime = MeasureResponseTime(fullIp)
                                });
                                if (txtDeviceCount != null)
                                    txtDeviceCount.Text = $"{Devices.Count} Devices Found";
                            }));
                        }
                    }));

                    if (tasks.Count >= 50) { await Task.WhenAll(tasks); tasks.Clear(); }
                }
                if (tasks.Count > 0) await Task.WhenAll(tasks);
            }
            catch (Exception ex) { Log($"Scan error: {ex.Message}", Brushes.Red); }
        }

        private string GetLocalSubnet()
        {
            try
            {
                var host = Dns.GetHostEntry(Dns.GetHostName());
                foreach (var ip in host.AddressList)
                {
                    if (ip.AddressFamily == AddressFamily.InterNetwork)
                    {
                        string s = ip.ToString();
                        int lastDot = s.LastIndexOf('.');
                        if (lastDot > 0) return s.Substring(0, lastDot);
                    }
                }
            }
            catch { }
            return "192.168.1";
        }

        private async Task<bool> PingHost(string ip)
        {
            try
            {
                using (var ping = new Ping())
                {
                    var reply = await ping.SendPingAsync(ip, 100);
                    return reply.Status == IPStatus.Success;
                }
            }
            catch { return false; }
        }

        private int MeasureResponseTime(string ip)
        {
            try
            {
                using (var ping = new Ping())
                {
                    var r = ping.Send(ip, 100);
                    if (r.Status == IPStatus.Success) return (int)r.RoundtripTime;
                }
            }
            catch { }
            return -1;
        }

        private void btnRefresh_Click(object sender, RoutedEventArgs e)
        {
            Devices.Clear();
            if (txtDeviceCount != null) txtDeviceCount.Text = "0 Devices Found";
            Log("Device list cleared", Brushes.Orange);
        }

        private async void btnApply_Click(object sender, RoutedEventArgs e)
        {
            try
            {
                string ip = txtModuleIP?.Text?.Trim();
                int port;
                if (!int.TryParse(txtPort?.Text, out port)) return;

                _tcpClient = new TcpClient();
                await _tcpClient.ConnectAsync(ip, port);
                _tcpStream = _tcpClient.GetStream();
                _tcpClientCts = new CancellationTokenSource();

                if (txtFooterStatus != null)
                {
                    txtFooterStatus.Text = "TCP Connected";
                    txtFooterStatus.Foreground = Brushes.LightGreen;
                }
                Log($"TCP Connected : {ip}:{port}", Brushes.LightGreen);

                _ = Task.Run(() => TcpClientReceiveLoop(_tcpClientCts.Token));
            }
            catch (Exception ex) { Log(ex.Message, Brushes.Red); }
        }

        private void btnRestore_Click(object sender, RoutedEventArgs e)
        {
            LoadDefaultValues();
            Log("Default settings restored", Brushes.Yellow);
        }

        #endregion

        // ============================================================
        // ============ CSV EXPORT ====================================
        // ============================================================

        #region CSV

        private void ExportLogToCSV()
        {
            try
            {
                string path = Path.Combine(AppDomain.CurrentDomain.BaseDirectory,
                    $"SerialLog_{DateTime.Now:yyyyMMdd_HHmmss_fff}.csv");
                var lines = new List<string> { "Timestamp,Data" };
                var tr = new TextRange(txtSerialLogs.Document.ContentStart, txtSerialLogs.Document.ContentEnd);
                foreach (var line in tr.Text.Split(new[] { '\n' }, StringSplitOptions.RemoveEmptyEntries))
                {
                    string t = line.Trim();
                    if (!string.IsNullOrEmpty(t))
                        lines.Add($"\"{t.Replace("\"", "\"\"")}\"");
                }
                File.WriteAllLines(path, lines);
                WriteSerialLog($"Log exported: {path}", Brushes.LightGreen, false);
            }
            catch (Exception ex) { Log($"CSV Export error: {ex.Message}", Brushes.Red); }
        }

        private void ExportTcpLogToCSV()
        {
            try
            {
                string path = Path.Combine(AppDomain.CurrentDomain.BaseDirectory,
                    $"TcpLog_{DateTime.Now:yyyyMMdd_HHmmss_fff}.csv");
                var lines = new List<string> { "Timestamp,Data" };
                var tr = new TextRange(txtTcpLogs.Document.ContentStart, txtTcpLogs.Document.ContentEnd);
                foreach (var line in tr.Text.Split(new[] { '\n' }, StringSplitOptions.RemoveEmptyEntries))
                {
                    string t = line.Trim();
                    if (!string.IsNullOrEmpty(t))
                        lines.Add($"\"{t.Replace("\"", "\"\"")}\"");
                }
                File.WriteAllLines(path, lines);
                Log($"TCP CSV Export: {path}", Brushes.LightGreen);
            }
            catch (Exception ex) { Log($"TCP CSV Export error: {ex.Message}", Brushes.Red); }
        }

        private void ExportDeviceListToCSV()
        {
            try
            {
                string path = Path.Combine(AppDomain.CurrentDomain.BaseDirectory,
                    $"DeviceList_{DateTime.Now:yyyyMMdd_HHmmss}.csv");
                var lines = new List<string> { "Name,IP,Type,FW,MAC,Status,Response" };
                foreach (var d in Devices)
                    lines.Add($"\"{d.ModuleName}\",\"{d.IPAddress}\",\"{d.DeviceType}\",\"{d.FirmwareVersion}\",\"{d.MACAddress}\",\"{d.Status}\",{d.ResponseTime}");
                File.WriteAllLines(path, lines);
                Log($"Device list exported: {path}", Brushes.LightGreen);
            }
            catch (Exception ex) { Log($"Device export error: {ex.Message}", Brushes.Red); }
        }

        private void ExportDataToCSV(byte[] data, string prefix)
        {
            try
            {
                string path = Path.Combine(AppDomain.CurrentDomain.BaseDirectory,
                    $"{prefix}_{DateTime.Now:yyyyMMdd_HHmmss_fff}.csv");
                var lines = new List<string> { "Index,Hex,Decimal,ASCII" };
                for (int i = 0; i < data.Length; i++)
                {
                    string asc = (data[i] >= 32 && data[i] <= 126) ? ((char)data[i]).ToString() : ".";
                    lines.Add($"{i},{data[i]:X2},{data[i]},{asc}");
                }
                File.WriteAllLines(path, lines);
            }
            catch { }
        }

        private void btnExportLog_Click(object sender, RoutedEventArgs e) => ExportLogToCSV();
        private void btnTcpExportLog_Click(object sender, RoutedEventArgs e) => ExportTcpLogToCSV();
        private void btnExportDeviceList_Click(object sender, RoutedEventArgs e) => ExportDeviceListToCSV();

        #endregion

        // ============================================================
        // ============ AUTO-RECONNECT ================================
        // ============================================================

        #region Auto-Reconnect

        private void InitializeAutoReconnect()
        {
            _autoReconnectTimer = new DispatcherTimer { Interval = TimeSpan.FromSeconds(5) };
            _autoReconnectTimer.Tick += async (s, e) =>
            {
                if (!_isAutoReconnectEnabled) return;

                if (_serialPort != null && !_serialPort.IsOpen && _reconnectAttempts < MAX_RECONNECT_ATTEMPTS)
                {
                    _reconnectAttempts++;
                    if (txtReconnectStatus != null)
                        txtReconnectStatus.Text = $"Reconnecting {_reconnectAttempts}/{MAX_RECONNECT_ATTEMPTS}";
                    await Task.Delay(500);
                    btnOpenSerial_Click(null, null);
                }
            };
        }

        private void ToggleAutoReconnect(bool enable)
        {
            _isAutoReconnectEnabled = enable;
            _reconnectAttempts = 0;

            if (enable)
            {
                _autoReconnectTimer.Start();
                Log("Auto-reconnect ON", Brushes.LightGreen);
                if (txtReconnectStatus != null) txtReconnectStatus.Text = "Enabled";
            }
            else
            {
                _autoReconnectTimer.Stop();
                Log("Auto-reconnect OFF", Brushes.Orange);
                if (txtReconnectStatus != null) txtReconnectStatus.Text = "Disabled";
            }
        }

        private void chkAutoReconnect_Checked(object sender, RoutedEventArgs e) => ToggleAutoReconnect(true);
        private void chkAutoReconnect_Unchecked(object sender, RoutedEventArgs e) => ToggleAutoReconnect(false);
        private void chkTcpAutoReconnect_Checked(object sender, RoutedEventArgs e) => ToggleAutoReconnect(true);
        private void chkTcpAutoReconnect_Unchecked(object sender, RoutedEventArgs e) => ToggleAutoReconnect(false);

        #endregion

        // ============================================================
        // ============ HARDWARE VALIDATION ===========================
        // ============================================================

        #region Hardware

        private void InitializeHardwareValidation()
        {
            try
            {
                Log($"CPU: {GetCPUInfoSafe()}", Brushes.Cyan);
                Log($"RAM: {GetRAMInfoSafe()}", Brushes.Cyan);
                Log($"Disk: {GetDiskInfo()}", Brushes.Cyan);
                Log($"Network: {GetNetworkAdapterInfo()}", Brushes.Cyan);
                Log($"OS: {Environment.OSVersion}", Brushes.Cyan);

                _hardwareMonitorTimer = new DispatcherTimer { Interval = TimeSpan.FromSeconds(30) };
                _hardwareMonitorTimer.Tick += (s, e) => MonitorSystemResources();
                _hardwareMonitorTimer.Start();
            }
            catch (Exception ex) { Log($"Hardware validation failed: {ex.Message}", Brushes.Red); }
        }

        private string GetCPUInfoSafe()
        {
            try
            {
                using (var s = new ManagementObjectSearcher("SELECT * FROM Win32_Processor"))
                {
                    foreach (ManagementObject o in s.Get())
                    {
                        string name = o["Name"]?.ToString() ?? "Unknown";
                        string cores = o["NumberOfCores"]?.ToString() ?? "?";
                        string threads = o["NumberOfLogicalProcessors"]?.ToString() ?? "?";
                        return $"{name} (C:{cores} T:{threads})";
                    }
                }
            }
            catch { }
            return Environment.GetEnvironmentVariable("PROCESSOR_IDENTIFIER") ?? "Unknown";
        }

        private string GetRAMInfoSafe()
        {
            try
            {
                using (var s = new ManagementObjectSearcher("SELECT * FROM Win32_ComputerSystem"))
                {
                    foreach (ManagementObject o in s.Get())
                    {
                        ulong total = Convert.ToUInt64(o["TotalPhysicalMemory"]);
                        return $"{total / (1024 * 1024 * 1024)} GB";
                    }
                }
            }
            catch { }
            return "Unknown";
        }

        private string GetDiskInfo()
        {
            try
            {
                var sb = new StringBuilder();
                foreach (var d in DriveInfo.GetDrives().Where(d => d.IsReady))
                    sb.Append($"{d.Name} {d.TotalSize / (1024 * 1024 * 1024)}GB ");
                return sb.ToString().Trim();
            }
            catch { return "Unknown"; }
        }

        private string GetNetworkAdapterInfo()
        {
            try
            {
                var nics = NetworkInterface.GetAllNetworkInterfaces();
                return $"{nics.Count(n => n.OperationalStatus == OperationalStatus.Up)}/{nics.Length} active";
            }
            catch { return "Unknown"; }
        }

        private void MonitorSystemResources()
        {
            try
            {
                using (var mem = new PerformanceCounter("Memory", "Available MBytes"))
                {
                    float avail = mem.NextValue();
                    if (avail > 0 && avail < 500)
                        Log($"Low memory warning: {avail:F0}MB", Brushes.Orange);
                }
            }
            catch { }
        }

        #endregion

        // ============================================================
        // ============ SETTINGS / TIMERS =============================
        // ============================================================

        #region Settings / Timers

        private void StartClock()
        {
            _clockTimer = new DispatcherTimer { Interval = TimeSpan.FromSeconds(1) };
            _clockTimer.Tick += (s, e) =>
            {
                if (txtTime != null) txtTime.Text = DateTime.Now.ToString("HH:mm:ss");
            };
            _clockTimer.Start();
        }

        private void StartModemMonitor()
        {
            _modemTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(300) };
            _modemTimer.Tick += (s, e) => UpdateModemLines();
            _modemTimer.Start();
        }

        private void UpdateModemLines()
        {
            try
            {
                if (_serialPort == null || !_serialPort.IsOpen) { SetModemOff(); return; }

                if (ledCTS != null) ledCTS.Fill = _serialPort.CtsHolding ? Brushes.LimeGreen : Brushes.Gray;
                if (ledDSR != null) ledDSR.Fill = _serialPort.DsrHolding ? Brushes.LimeGreen : Brushes.Gray;
                if (ledCD != null) ledCD.Fill = _serialPort.CDHolding ? Brushes.LimeGreen : Brushes.Gray;
            }
            catch { SetModemOff(); }
        }

        private void SetModemOff()
        {
            if (ledCTS != null) ledCTS.Fill = Brushes.Gray;
            if (ledDSR != null) ledDSR.Fill = Brushes.Gray;
            if (ledCD != null) ledCD.Fill = Brushes.Gray;
            if (ledRI != null) ledRI.Fill = Brushes.Gray;
        }

        private void LoadDefaultValues()
        {
            if (txtModuleName != null) txtModuleName.Text = "RFID Reader";
            if (txtModuleIP != null) txtModuleIP.Text = "192.168.1.200";
            if (txtPort != null) txtPort.Text = "5000";
            if (txtMask != null) txtMask.Text = "255.255.255.0";
            if (txtGateway != null) txtGateway.Text = "192.168.1.1";
            if (txtPCIP != null) txtPCIP.Text = "192.168.1.100";
            if (txtPCMask != null) txtPCMask.Text = "255.255.255.0";
            if (txtPCGW != null) txtPCGW.Text = "192.168.1.1";
            if (txtIPRange != null) txtIPRange.Text = "192.168.1.1 - 192.168.1.254";
            if (txtIPMask != null) txtIPMask.Text = "255.255.255.0";
        }

        private void LoadSavedSettings()
        {
            try
            {
                if (!File.Exists(_settingsFile)) return;
                foreach (var line in File.ReadAllLines(_settingsFile))
                {
                    if (string.IsNullOrWhiteSpace(line)) continue;
                    var parts = line.Split(new[] { '=' }, 2);
                    if (parts.Length != 2) continue;

                    string k = parts[0].Trim();
                    string v = parts[1].Trim();

                    if (k == "TcpClientIP" && txtTcpIP != null) txtTcpIP.Text = v;
                    else if (k == "TcpClientPort" && txtTcpPort != null) txtTcpPort.Text = v;
                    else if (k == "TcpServerPort" && TcpSrv_Port != null) TcpSrv_Port.Text = v;
                }
            }
            catch { }
        }

        private void SaveCurrentSettings()
        {
            try
            {
                var sb = new StringBuilder();
                if (txtTcpIP != null) sb.AppendLine("TcpClientIP=" + txtTcpIP.Text.Trim());
                if (txtTcpPort != null) sb.AppendLine("TcpClientPort=" + txtTcpPort.Text.Trim());
                if (TcpSrv_Port != null) sb.AppendLine("TcpServerPort=" + TcpSrv_Port.Text.Trim());
                File.WriteAllText(_settingsFile, sb.ToString());
            }
            catch { }
        }

        #endregion

        // ============================================================
        // ============ CLASSES + WINDOW CLOSE ========================
        // ============================================================

        #region Classes

        public class DeviceModel
        {
            public string ModuleName { get; set; }
            public string IPAddress { get; set; }
            public string DeviceType { get; set; }
            public string FirmwareVersion { get; set; }
            public string MACAddress { get; set; }
            public string Status { get; set; }
            public int ResponseTime { get; set; }
        }

        public class LogEntry
        {
            public DateTime Timestamp { get; set; }
            public string Type { get; set; }
            public string Data { get; set; }
            public Brush Color { get; set; }
        }

        #endregion

        protected override void OnClosing(CancelEventArgs e)
        {
            SaveCurrentSettings();

            try
            {
                _tcpServerCts?.Cancel();
                lock (_tcpServerClientsLock)
                {
                    foreach (var c in _tcpServerClients)
                        try { c.Close(); } catch { }
                }
                try { _tcpServer?.Stop(); } catch { }

                try { _tcpClientCts?.Cancel(); } catch { }
                try { _tcpStream?.Close(); } catch { }
                try { _tcpClient?.Close(); } catch { }

                if (_serialPort != null && _serialPort.IsOpen)
                {
                    try { _serialPort.DataReceived -= Serial_DataReceived; } catch { }
                    try { _serialPort.ErrorReceived -= Serial_ErrorReceived; } catch { }
                    try { _serialPort.Close(); } catch { }
                }
            }
            catch { }

            base.OnClosing(e);
        }
    }
}