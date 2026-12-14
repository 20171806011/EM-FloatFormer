# 本轮来源与不重复说明

**本轮是人工生成的民用基带 I/Q，不是公开场测、仪器轨迹、Fresh 或接收设备日志。**
独立 B 和 E1 两边分别构造数字 BPSK 同形三段，E4 核了 12 个主例的实际浮点 wire
和独立整数表示吻合，两个压力例另标。六对是相关的设计双胞，不是 12 个独立设备、
采集日、环境或可靠性试验；重复问数不是样本数。实际前端使用原地获准的原件，
保留 [Linux-only 诊断基准](../v2j_c_g2_linux_text_review/README.md) 的身份与历史否决，
不转载原件。合成源代码、固定证据窗规则和 post-score 摘要可见，原批次 I/Q/前缀不发布。

独立对照了以下既有产物，未把它们算进新结果：

- [DICHASUS CF1x/Q8](https://github.com/20171806011/EM-FloatFormer/tree/09590e67fae0476d3f1354d01ee69c35ade50397/research/dec10_q8_cf_prescore)
  已做仪器 x 坐标的两窗风险路由，并拒绝固定 chooser；同日两份 held parent 不是独立站点。
  其物理接收器、目标和证据获取顺序与本轮不同。**本轮没重读此前 byte ranges 或结果标签。**
- [DICHASUS ADxx/ARENA2036](https://github.com/20171806011/EM-FloatFormer/tree/8dc2070fc57163d31876015773260d4e7716763b/research/dichasus-adxx-sealed-intake)
  只是 27 TFRecord 目录和 2 个采集日的 lineage、multipart 关联核验；没有解封 TFRecord、
  校准、评分或真实模型输入。它本身是 CF1x 的替代入选方案，不是加一批独立样本；本轮
  没有重复其数据核查或抵扣任何跨日测试要求。
- [固定分配](https://github.com/20171806011/EM-FloatFormer/commit/762a7eb605ee6b4eec481058c64869bb20522d5d)
  和[自适应分配](https://github.com/20171806011/EM-FloatFormer/commit/b2534b86dd4cf9a5e841b0643798ef63637bcc00)
  是“每独立新记录一问”的错误率理论。这里每个前缀重复多问，不能借用那些结论声称
  达到独立抽样/一问的统计可靠性门。
- [旧 Stage A CPU 守卫](../v2j_c_stagea_live_audit/README.md) 检验随机薄层宿主的
  cache/控制，前述 Linux 基准验证 G2 原件和逐档前端绑定，但二者都未完成本轮真实前端
  BF16、公开晚问读出与参考反事实的联结。

这是相关既有有限产物的选择性查重，不是所有 500+ 分支、训练暴露史或已排队实验的
完整检索。没有更改、触发或评分任何先前排程或归档数据。
