# 在知道问题之前，接收机该记住什么？

EM-FloatFormer 项目，2026 年 12 月 2 日。副标题为《决策损失、共享相位参考与观测次序》。

[中文 PDF](paper_zh.pdf) · [English PDF](paper.pdf) · [中文 LaTeX](paper_zh.tex) · [English LaTeX](paper.tex) · [复算脚本](verify.py)

论文从一个接收机设计问题出发。早期读数必须先压缩，测量方案或评分目标在之后才揭晓。在有限决策模型中，可以精确判定哪些观测能够共用一条消息。四组例子依次考察分类与概率预测、共享相位参考下的选窗、带回卷测量的先后次序，以及未来查询数量对记忆的影响。

第 5 节补出了回卷双测量模型的零比特最优均方误差首项，并构造了一比特协议，证明两个次序的一比特最优风险均为噪声标准差的平方量级。表 2 给出具体协议的实际风险以及零比特最优风险。各节链接到所用项目记录的固定版本。

## 复算

在本目录下使用 Python 3，只需标准库。脚本枚举分类例子，计算相位例子的后验均值，用两个积分分辨率核对回卷模型的风险，然后向标准输出写入 JSON。可选参数用于额外计算一个指定的新测量比例。

```sh
python3 verify.py
python3 verify.py --fresh 3/8
```

英文稿使用 pdfLaTeX，中文稿使用 XeLaTeX，并需要 Noto Serif CJK SC、Noto Sans CJK SC 和 DejaVu Sans Mono 字体。两份源码均含参考文献，可独立编译。

```sh
latexmk -pdf paper.tex
latexmk -xelatex paper_zh.tex
```
