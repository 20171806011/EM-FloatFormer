# 如何复核，以及没有核到哪里

此包是在解析猜想、少量浮点探索和证书设计之后固定的，不是独立盲预注册。父包是 [42c8d15b 的重复抽噪协议](https://github.com/20171806011/EM-FloatFormer/tree/42c8d15bf49f81583b4e9c709ed91f46fc2e20f3/research/causal-two-read-repeat-residual)，其 SHA256SUMS 摘要为 `d0d4a80d88e220f558dfd64b84dc8b1738312053f5ee202c8531210f918a459f`。本包独立复述用到的假设，不导入、不写入该父包。

## 命令

在本目录运行：

```bash
python3 -I -B verify.py --cpu
M2_TOOLS=/path/to/m2-tools python3 -I -B verify.py
```

* 两种方式均要求 Python ≥3.10、标准库、不开 -O；本轮使用 Linux x86-64 / CPython 3.12。先核包内清单、文件集合、源文件和记录，再重新运行 `python3 -I -B exact.py`，完整结果逐字节比对。清单本身由外部摘要核对；不是签名。
* 默认方式另在空临时目录逐模块运行 **Lean 4.36.0**（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` 发布版）、`LEAN_NUM_THREADS=1`。实际命令为 `lean -j1 -t0 -DwarningAsError=true -o <模块名>.olean <模块名>.lean` 和 `leanchecker -v <模块名>`。回执逐字节比对，退出后清理临时目录。CPU 选项不启动 Lean。
* 工具根目录含 `lean-4.36.0-linux/bin` 和 `mathlib4`。ShortSign 只导入 Init；ShortBox 复用预建的 `mathlib4/.lake/build/lib/lean` 及 `.lake/packages/*/.lake/build/lib/lean`。核对 Mathlib 的 lake-manifest.json SHA-256 为 `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`，以及五个[直接导入源码](records/imports.sha256)摘要。没有重编整套 Lean 和数学库，不把这些摘要视为全部导入链的鉴证。

## 精确 CPU 检查

1. [exact.py](exact.py) 用整除带余检查的 Bareiss 计算，允许行交换并跟踪符号。共 8,771 个最大子式：七组有向空间、四组奇数扩充和三组偶数完整空间。每项另验反转行、反转列和同时反转。单次反转的符号为 $(-1)^{k(k-1)/2}$，双反转不变。偶数完整空间另用两种基计算九个有序评价实例，检验正的换基因子。
2. 用首块的行替换子式取得证明式 (2) 的 $W$，做相邻消去再反向重建。整数步骤 $(i,a,b,v)$ 对应将第 $i$ 行替换为 $(v R_i+a R_{i-1})/b$，要求整除，且 $b,v>0$。转置后就是列操作。起始矩阵按递增行列每行、每列至多一个正项。**负控**：不能一概写成满秩矩形对角阵。行数为 5 时，第五行在短边长为 8 列时全零，9 列时唯一正元在零基列 8；误用主对角会使第 3、4 例重建失败。程序把全部步骤重算后与 Lean 源中的证书文本逐字核对。
3. [exact.json](records/exact.json) 的 `boxes` 列表有 55 组。每组 `p=[a,b,c]` 表示闭区间 $[(a-b)/c,(a+b)/c]$。`center` 和 `radii` 除以 $10^8$ 后是原坐标中心和半宽。7 个 p=5/7 专用盒、24 个偶数达到盒、24 个偶数少一刀排除盒；共 526 个主行和 24 个漏行。所有端点、次序、不等式均用整数或 Fraction 严格判断。
4. 试算起点只是固定整数列表，最初按 Chebyshev 角度给出。最多 14 次有理 Newton 后取最近格点，**不以残差阈值或迭代收敛为证明**。每个盒重新消元，在节点逐项检验对角和缺行零值，再用最高项三角消元独立验证多项式所属空间。原函数以最小公倍数通分，Horner 与逐幂求和交叉核对；Taylor 系数以逐次平移和二项式公式交叉核对。`max_scaled` 是该盒所有主行的式 (3) 最大值，`omitted_scaled` 是式 (4)（若有）。局部方程的根无需表示成浮点数。

## 哪些是 Lean 内核实际重放的

* [ShortSign.lean](ShortSign.lean)：17 条。3 条分别检查 T=2、4、6 的有序评价反号，7 条检查首块消去数值，另 7 条检查从部分对角阵的相邻非负整数重建、正入口及 (2) 的全部元素。均为 `decide +kernel`，不使用 native_decide。消去函数无行交换，遇零主元返回 0；此处相应结果全非零。数值证书与“任意矩阵上的 Bareiss 等于行列式”是不同命题：后者并未在 Lean 证明。使用的消去恒等式是把每轮余项写成前导块增添一行一列的子式，交叉相乘相减后除前一轮前导子式（可对前导块取 Schur 补后验二阶行列式）；CPU 另检验整除。
* [ShortBox.lean](ShortBox.lean)：13 条。证明完备度量空间上的 9/10 收缩存在性、一元幂及归一多项式余项的 Lipschitz 控制、任意有限维闭盒标准化方程的根存在性、参数扰动和残差不为零、两起向的币区间与八格覆盖。最后的 exclude 在“固定起向的解全局唯一”和“原问题实现标准化方程”等明确假设下，把局部根与漏行非零组合为不存在全解。
* 实际打印的[正性模块公理](records/ShortSign.axioms.txt)、[收缩模块公理](records/ShortBox.axioms.txt)及 [ShortSign 回放](records/ShortSign.checker.txt)、[ShortBox 回放](records/ShortBox.checker.txt)。30 条均只用 propext、Classical.choice、Quot.sound 的子集。

**仍属书面或精确程序部分**：父包协议刚性、矩等价与选边，换基和行列式一般定理，正性分解为何推出 Haar，符号引理和全局唯一性，紧凸支撑与内点，具体 55 个盒的积分与数值及其到标准化方程的连接。没有从 Lean 直接导出完整的最小切点函数。此处也不涉及非零容差的渐近改进、任意噪声核、真实仪器或硬件费用。
