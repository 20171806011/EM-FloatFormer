# 录制来源与独立复现

本研究使用三套已有的民用接收录制。下载属于数据准备时间。在线端到端同步计时从原始样点进入接收算法开始，另报离线数据装载边界。

| 设备与制式 | 公开数据 | 数据根目录下的位置 | 可检验的起点 |
| --- | --- | --- | --- |
| Pluto 850 MHz QPSK | [Mendeley Data v1](https://doi.org/10.17632/k72b4pnc5g.1) | `pluto/QPSKlink.mat` | 每列是一个 7,560 样点接收缓冲区，可在列内搜索。相邻列是否无缝采集缺少时间戳证明 |
| CTTC X310 QPSK | [Zenodo 4895133](https://doi.org/10.5281/zenodo.4895133) | `cttc/work/data/<capture>/` 及 `cttc/work/sources/source_QPSK.dat` | 每个会话有原始接收流 file_1.dat 和滤波流 file_2.dat。发射源文件可用于独立载荷评分 |
| 435 MHz OFDM | [固定发布版本](https://github.com/rikluost/sdr_ofdm_dataset_v1/tree/6f9821d6390d212884fea3d6621267ebe70c7246) | `ofdm/ofdm_valset_4_8_sdr.pth` | 742 个已同步 FFT 网格，可检验频域信道和相位重估。原始采样时钟未随网格发布 |

从 Mendeley 下载同名 MAT 文件。对 CTTC 分别解开九个 QPSK 会话压缩包，将每个会话的 `file_1.dat`、`file_2.dat`、`config.txt` 放在以压缩包主名命名的目录，再从 sources 压缩包解出所列 QPSK 发射文件。保留发布方原始字节。OFDM 数据使用表中固定版本的同名文件。

在本目录运行 `python verify_inputs.py DATA_ROOT`。程序对 30 个输入逐一核验长度与 SHA-256。清单包含全部 9 个会话的两种接收流和配置。记录来自同一采集的多个窗口共享设备与传播条件，统计外推的独立单位须按各模块写明的采集或会话计算。
