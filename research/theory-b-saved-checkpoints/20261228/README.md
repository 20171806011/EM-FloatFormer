# Theory B — 2026-12-28 正常保存阶段检查点

本目录保全在 08:56 UTC 研究会话因平台返回 Request blocked 前，已正常保存至 Library 的 16 个纯抽象数学阶段包（1073 至1669 节）。不是完成原验收或重新证明。所有原 ZIP 可读且目录完整；未重新运行证明脚本。最新 1669 包含 53 页摘要及 1768 页全稿、源文件和有限复算程序。

传输接口单请求 16 MiB 上限，较大的 ZIP 以两段保全原始字节。下载该文件的两段，在同目录依文件名顺序拼接即可还原完整 ZIP，例如：

```sh
cat EM-FloatFormer-B-Checkpoint-1669.zip.part01 EM-FloatFormer-B-Checkpoint-1669.zip.part02 > EM-FloatFormer-B-Checkpoint-1669.zip
```

Windows PowerShell 可使用 `cmd /c copy /b ...part01+...part02 ...zip`，替换为完整文件名。每一分片在上传前已按顺序与原件逐字节比对。较小 ZIP 直接下载。

|原档案|大小（bytes）|保存 UTC|文件|
|---|---:|---|---|
|EM-FloatFormer-B-Checkpoint-1073.zip|10059570|2026-12-28T01:00:18.047713+00:00|[EM-FloatFormer-B-Checkpoint-1073.zip](EM-FloatFormer-B-Checkpoint-1073.zip)|
|EM-FloatFormer-B-Checkpoint-1113.zip|10348956|2026-12-28T01:44:17.029324+00:00|[EM-FloatFormer-B-Checkpoint-1113.zip](EM-FloatFormer-B-Checkpoint-1113.zip)|
|EM-FloatFormer-B-Checkpoint-1159.zip|10641058|2026-12-28T02:23:00.368592+00:00|[EM-FloatFormer-B-Checkpoint-1159.zip](EM-FloatFormer-B-Checkpoint-1159.zip)|
|EM-FloatFormer-B-Checkpoint-1202.zip|10926488|2026-12-28T02:51:42.267861+00:00|[EM-FloatFormer-B-Checkpoint-1202.zip](EM-FloatFormer-B-Checkpoint-1202.zip)|
|EM-FloatFormer-B-Checkpoint-1256.zip|11316231|2026-12-28T03:39:11.574693+00:00|[EM-FloatFormer-B-Checkpoint-1256.zip](EM-FloatFormer-B-Checkpoint-1256.zip)|
|EM-FloatFormer-B-Checkpoint-1295.zip|11580509|2026-12-28T04:12:51.655494+00:00|[EM-FloatFormer-B-Checkpoint-1295.zip](EM-FloatFormer-B-Checkpoint-1295.zip)|
|EM-FloatFormer-B-Checkpoint-1325.zip|11788468|2026-12-28T04:24:54.761872+00:00|[EM-FloatFormer-B-Checkpoint-1325.zip](EM-FloatFormer-B-Checkpoint-1325.zip)|
|EM-FloatFormer-B-Checkpoint-1368.zip|12030113|2026-12-28T04:55:00.828773+00:00|[EM-FloatFormer-B-Checkpoint-1368.zip.part01](EM-FloatFormer-B-Checkpoint-1368.zip.part01), [EM-FloatFormer-B-Checkpoint-1368.zip.part02](EM-FloatFormer-B-Checkpoint-1368.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1412.zip|12266982|2026-12-28T05:24:53.826852+00:00|[EM-FloatFormer-B-Checkpoint-1412.zip.part01](EM-FloatFormer-B-Checkpoint-1412.zip.part01), [EM-FloatFormer-B-Checkpoint-1412.zip.part02](EM-FloatFormer-B-Checkpoint-1412.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1461.zip|12557130|2026-12-28T05:52:35.559240+00:00|[EM-FloatFormer-B-Checkpoint-1461.zip.part01](EM-FloatFormer-B-Checkpoint-1461.zip.part01), [EM-FloatFormer-B-Checkpoint-1461.zip.part02](EM-FloatFormer-B-Checkpoint-1461.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1511.zip|12871078|2026-12-28T06:36:23.025211+00:00|[EM-FloatFormer-B-Checkpoint-1511.zip.part01](EM-FloatFormer-B-Checkpoint-1511.zip.part01), [EM-FloatFormer-B-Checkpoint-1511.zip.part02](EM-FloatFormer-B-Checkpoint-1511.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1539.zip|13062112|2026-12-28T07:05:51.730594+00:00|[EM-FloatFormer-B-Checkpoint-1539.zip.part01](EM-FloatFormer-B-Checkpoint-1539.zip.part01), [EM-FloatFormer-B-Checkpoint-1539.zip.part02](EM-FloatFormer-B-Checkpoint-1539.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1556.zip|13179402|2026-12-28T07:24:52.124214+00:00|[EM-FloatFormer-B-Checkpoint-1556.zip.part01](EM-FloatFormer-B-Checkpoint-1556.zip.part01), [EM-FloatFormer-B-Checkpoint-1556.zip.part02](EM-FloatFormer-B-Checkpoint-1556.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1592.zip|13451204|2026-12-28T07:49:26.376273+00:00|[EM-FloatFormer-B-Checkpoint-1592.zip.part01](EM-FloatFormer-B-Checkpoint-1592.zip.part01), [EM-FloatFormer-B-Checkpoint-1592.zip.part02](EM-FloatFormer-B-Checkpoint-1592.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1627.zip|13723460|2026-12-28T08:06:24.763639+00:00|[EM-FloatFormer-B-Checkpoint-1627.zip.part01](EM-FloatFormer-B-Checkpoint-1627.zip.part01), [EM-FloatFormer-B-Checkpoint-1627.zip.part02](EM-FloatFormer-B-Checkpoint-1627.zip.part02)|
|EM-FloatFormer-B-Checkpoint-1669.zip|14059469|2026-12-28T08:51:26.513291+00:00|[EM-FloatFormer-B-Checkpoint-1669.zip.part01](EM-FloatFormer-B-Checkpoint-1669.zip.part01), [EM-FloatFormer-B-Checkpoint-1669.zip.part02](EM-FloatFormer-B-Checkpoint-1669.zip.part02)|
