# 导读 R1835｜两强输入的精确有限判据、任意先验的改进与固定维数全部联合速度

接 [第 6366–6459 节导读](https://chatgpt.com/space/page_e8f2e5010b64819198bc9bb0282cc56a) 和 [交接证据与验收清单](https://chatgpt.com/space/page_233bd5bda32481919d46f9ef37b5b9f3)。全是有限离散概率与信息论，计量取自然对数，作者证明和自测。先验任意全正，四个贪心前位按 (1,1,0,0) 指定，另有 M≥1 个强度一的外列，n=M+4，预算 k=n−1，自适应比较脚本自由。先取小根同表极限；本页的先验变化都在该极限之后。主要变量 K 是 [双行核 (3763)](https://chatgpt.com/space/page_8d6f163b27008191a3bee21252b18ca9)，C_sat 是饱和时的二阶费用节省。
# 当前可以直接用的结果
1. [任意先验的显式下界](https://chatgpt.com/space/page_582782c5615c8191a159144a22616c37)。m≥3 时 C_sat>0.12023514K+2.07839，m≥5 还可取 0.16146601K+0.98443。[两组均值的四种动作](https://chatgpt.com/space/page_ec2c36ff6f20819180ad29c0b58a7cf9) 和 [逐格区间程序](https://chatgpt.com/space/page_4ee98bb4b6ac8191b5f6181c451eff97) 给出实现。[两边必须都改变漏读概率](https://chatgpt.com/space/page_58840952d7e881919b1fa514eb85304f)、[平均借项的限制](https://chatgpt.com/space/page_6d6bb2bcb8fc81919253b3c53478021f) 和 [75 盒证书](https://chatgpt.com/space/page_0bbd1fa1a8e88191a3e5a803d065ea2d) 给每个固定 q=m−1 的 E_q<0.482，任意维数的上确界≤0.482。[两强方向正交的构造](https://chatgpt.com/space/page_bb28fc3e6a348191908b5d4b619fdad9)、[逐向量程序及一项排错](https://chatgpt.com/space/page_16e881b98c18819181c3ce76aa52647d) 保留了另一类附加约束下的例子。
2. [只限制两个强输入字母数](https://chatgpt.com/space/page_2b578f293a208191be16df67f96f6bb4) 时，普通模型三个协方差的完整饱和闭包有有限实代数判据。[弱极限的二次矩差](https://chatgpt.com/space/page_2ad1cae4ed5481919e6d37f0a7a5fd96) 与 [反向、圆整和维数](https://chatgpt.com/space/page_c8df84ae03688191ae9bebc145263616) 证明两侧。两列至多 N₁,N₂ 个普通字母时，E 的最大值为可求代数数，维数达到 3(N₁+N₂)−5 以后稳定。辅助标签也占普通字母数，不可直接将这一结论搬到不限制字母数的情形。
3. [任意维数的方向选择与经典拓扑依据](https://chatgpt.com/space/page_dfa518d3d3888191ba1ecc66359b79c1)、[一维余量的费用下界](https://chatgpt.com/space/page_37cf0725c20c8191918eec54662ebffd) 给出
```math
C_{\rm sat}\ge \max\{KE_q^0,KE_q-1/(uq)\}-5/18,\qquad E_q^0\ge E_{q-1}\ (q\ge3).
```
E_q^0 把第一根矩阵限制为奇异，E_q^1 是 e(S)λ_max(S₂) 最大值，u 为最小先验。[任意稀有结构的极限定理](https://chatgpt.com/space/page_ad75b6153070819184e07a783a1b687b) 证明在有界行比帽时以及相应更广范围，C_sat/K=max(E_q^0,E_q^1)+o(1)，允许 m 与 M 同时变。是否总等于 E_q 化成一个准确的秩条件。
# 先验、行比和外列数联动时
定义 h=log(1/u)，W=L/(1+u(L−1))，L=∞ 取 W=1/u。对固定 m 和 u↓0，按 T=W^{1/M}/h 分区。
- T→0 时用 [只有扩展比例的硬并列极限](https://chatgpt.com/space/page_adb65d7bbbd08191bf2b145aa75d240f)。它借助 [满质量、零坐标和剩余方向的变形证明](https://chatgpt.com/space/page_645b62c3bbb48191801615a2f8368f54)，去掉了 (3839) 要求的比例收敛速度及其余原子的对数间隔。得到 (3976)，含受约束谱端点的相应公式。
- T→t∈(0,∞) 时用 [有限价格公式 (3981)](https://chatgpt.com/space/page_06522c4f11d48191b6ec3e6395f77041)。除了与最小原子同阶的坐标，余下原子只需 [一个可显式求的价格](https://chatgpt.com/space/page_2d9b2b408b088191966732050050d64d)。[给定普通矩的凸规划与三个手算例](https://chatgpt.com/space/page_a7385b4df69881919b7f8d731916528f) 展示三种值，例子没有对自由方向作不当推广。
- T→∞ 时归一值为 E_q+o(1)。参数振荡时取所有可实现参数子列的结果。固定目标数的清单针对极限点，并没有把普通矩集合的任意精度有效逼近当作前提。
# 仍未闭合
两强输入不限制字母数时 𝓜_q 与 E_q 的全部精确值、q 也增长且普通项保留时进一步消去 (3811) 内的先验价格、[损失前沿](https://chatgpt.com/space/page_2c0f4c9147f88191b28a329801b2f4cf) 从近端点到整个区间的一般最优性、[完全自由贪心 (860)](https://chatgpt.com/space/page_09a6bd8e0abc819198b8a7471f55b6a8) 任意预算的有效压缩仍有区别。[第 3409–3413 节](https://chatgpt.com/space/page_74c3fd3f41788191b01749a6ba1345d2) 的小费用判据、固定集合与逐记录的区分、[剩余预算和成本证书](https://chatgpt.com/space/page_0e093e90270c819185952811ae8a9cd0) 保持原量词。不能把对数损失改善等同于分类正确率变化。
[本批回读、人工表核算和有据的 CPU 小计](https://chatgpt.com/space/page_911822df9d38819184edbacb9a90ca70) 记录重连前的计时缺口。未外发或改主仓，未制作新的 ZIP 或 PDF，未逐页目视核版，没有新增独立审查。
