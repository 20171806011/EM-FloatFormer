# B869–908｜仅漏一列的联合线性系数、自由根最坏比与二读先验反例

承 [第 3937–4004 节](https://chatgpt.com/space/page_d735c217f29481918dce7f2894569c11)、[六条路线的交接及验收分级](https://chatgpt.com/space/page_233bd5bda32481919d46f9ef37b5b9f3) 与 [第 3409–3413 节](https://chatgpt.com/space/page_74c3fd3f41788191b01749a6ba1345d2)。以下均为作者证明和作者自检。只研究有限抽象概率和人工数表。读每列最多一次，效用为自然对数下的期望对数损失减少。O 是最优适应树价值，G 是真实逐历史贪心在并列时的最坏值。
先验 p 在有限支撑上全正，至少两态。u=min pₜ，单列双向行比帽 1<L≤∞，最大根信息 g，条件总相关上限 d。除另行说明，允许设计单列行。先固定 K>0，令 g↓0、d/g→K。出现小 K 的地方，再令 K↓0，最后才允许 k 增长。没有交换这些极限。联合支撑 𝓕c 是 (cO−G)/g 的上确界极限，R 是 G/O 的下确界极限。以下结果使用 [有限模型 (856)–(860)](https://chatgpt.com/space/page_09a6bd8e0abc819198b8a7471f55b6a8) 和 [双向证明](https://chatgpt.com/space/page_a58de341d83c81919a13f49431158f6d)。
# 公平二元的全费用结果
n=k+1。[可变分配构造](https://chatgpt.com/space/page_6fbc99d12f4881919f32c1e341449eba)、[自由根的整条上边界](https://chatgpt.com/space/page_c011a1cc4620819197c73516e690bdb9) 与 [三段显式式](https://chatgpt.com/space/page_91f4a73a6f3c8191927594c45684da20) 给出 k≥25 时，要求 G/g 上极限不超过 1+(k−1)t 的 O/g 最大上极限。对 k≥4、r=k−1、0<K<1/r，设 h=[K+√(K²+4(r−1)K)]/(2r)。[定理 872](https://chatgpt.com/space/page_bae7ef101bf88191ac7eb8a17638e7a9)、[条件分支](https://chatgpt.com/space/page_bd182cf0fddc8191b8e77b23b7d22b7b)、[首读交换](https://chatgpt.com/space/page_e85816e93ce881918f8fd25b4bdfb3b0) 与 [等号分类](https://chatgpt.com/space/page_fa8639f9ca4c8191a579312712c8722c) 得到
```math
R(K)\ge(1+h)^{-1},\qquad
  \text{取等当且仅当 }a_{k-1}=0 .
```
故 k≥25 全段取等，k=4,5 全段严格。k=3 按 (1145) 的两个候选给严格界。a 的零性尚待判定的预算是 5–23。[不同首列的余量](https://chatgpt.com/space/page_bb694af563188191a47c7ac7a3c0f9c2)、[两种支撑分离](https://chatgpt.com/space/page_72d328919e9481918f0214a2922f5444) 与 [非公平最坏比的严格号](https://chatgpt.com/space/page_00c6246bb2448191a2bc1fa68d48ad16) 给 u<1/2 的全费用包围，以下再把小 K 的首个严格差额求出。
# 非公平任意先验的同表线性差额
n=k+1，u<1/2，允许多个最轻原子。[先验因子与极限次序](https://chatgpt.com/space/page_6a54e43dc97c8191ae8a61397989f2b4)、[比较树的最优方向](https://chatgpt.com/space/page_e104f0753d8481919a20dd8b02524a33)、[条件均值与漏列方差](https://chatgpt.com/space/page_3c527abce71c8191902078a8712b86ad)、[三读的精确下界](https://chatgpt.com/space/page_34fedd47d1088191971430b2f71c624a)、[有限表](https://chatgpt.com/space/page_44e90ac8cf948191b250249d1688e758)、[二读与自由根定位](https://chatgpt.com/space/page_4c6f759f9b388191bd493aee1544a6f8)、[局部加性常数](https://chatgpt.com/space/page_a351d68d8c148191a8a9b58f6afe90bd) 先求 k=2,3 的闭式。
**所有固定预算。** 令 w=1−1/k，Aₖ=wŪ，Dₖ=1+B(w)/Ū，λₖ=J̄₀ Γₖ/(2wŪ)。[方差极值 (1187)–(1188)](https://chatgpt.com/space/page_70f0483ef4308191884c58f55657ca9e) 完全与 p、L 无关。[保持候选分数的鞅差微扰](https://chatgpt.com/space/page_bf91daab9080819195136efc3030dfea)、[固定根上的实现](https://chatgpt.com/space/page_12c7f63c5f2c819182d54b4de15ca01d) 给出等根的精确展开
```math
X_k=k+2\sqrt{A_k K}+D_k K+O(K^{3/2}),\quad
 {\cal F}_c=cX_k-k-\lambda_k K+o(K),\qquad
 R=(k+\lambda_k K)/X_k+o(K).
```
支撑对 c>0，若仅定最大根则 c≥1 同样适用。最佳局部加性系数见 (1199)。[逐读的加权平方下界](https://chatgpt.com/space/page_195af6d0e5508191a18ee87d1d95070e)、[漏列质量守恒](https://chatgpt.com/space/page_2d39e9ab2d0481919324f07a07b089a5)、[两组三列构造](https://chatgpt.com/space/page_8f43e4ae301481919fa6e7216a380df2) 与 [首列必须留到最后及全部第二编号下界](https://chatgpt.com/space/page_e20b5d331f648191b3bb226e899780ce) 证明 Γ₂=1/4，Γ₃=2/9，Γₖ=2/k^(5/2)+O(1/k³)。一般有限 k 的精确表示仍含趋零容差的下确界。
**自由根最坏比。** k=2,3 时同等根式。k≥4 时令 r=k−1。[定理 892](https://chatgpt.com/space/page_c60b48cfca408191951b3ca8417cf0cf)、[首列条件下的支撑](https://chatgpt.com/space/page_b5db158af32c81919bd9e330d46ec18d)、[不等强弱列](https://chatgpt.com/space/page_0f94ffcd63e4819198e333524ce68e96)、[弱列方差代价](https://chatgpt.com/space/page_81c32439e1108191b1195e3932904552)、[单树与同表比较](https://chatgpt.com/space/page_2b3382d2cb0c8191933d801397a2f754)、[上限截面及最坏比](https://chatgpt.com/space/page_8ed6ad6704308191973dd576e5625d7f) 给出
```math
R(K)=\frac{2+\lambda_r K}{2+2\sqrt{A_r K/r}+D_r K}+o(K).
```
最坏比附近只有一列强，其他弱列的极限强度都是 1/r。固定一个强根及 k 个 t 倍弱根时，单独比较主项用 Aₖ，联合差额用 Aᵣ。第 4067 节的首稿已在这一点及乘数范围上更正。[带系数的试读](https://chatgpt.com/space/page_2fba96384be08191ad24946b9539a44d)、[乘数延拓](https://chatgpt.com/space/page_961e30c438b48191a73d1beed5117f11)、[大乘数反例](https://chatgpt.com/space/page_59d243b3a75c8191bfc58d7ad181f8bd) 与 [三读完整转折](https://chatgpt.com/space/page_5830653d6b2481918f6692492b28cd2d) 证明同一联合支撑公式至少保持到 c=2r/(r−1)，超过 r² 就连平方根项也会变化。三读恰在 4 转折，任意正乘数的线性项由 (1232) 给出。
# 二读全段的先验反例与复算
任何 n≥3，k=2，等根且 G/g→2，包含公平二元。[二读联合支撑](https://chatgpt.com/space/page_768453abdb4081919536425e9c9effea)、[出现频率与最大先验分组](https://chatgpt.com/space/page_6bf14198719c8191ae08c0d8fe082c02)、[唯一乘子和全段反例](https://chatgpt.com/space/page_a1974527a9a481918c3c6e5a9db70d4e) 给出 O/g 最大极限的逐 K 一维反演。n=3 时对同最小原子、同有限帽的先验，若 (1237) 的最大分组量不同，则每个 K>0 的这一极值都严格不同。[同一费用的有理分离](https://chatgpt.com/space/page_007a404585c481919ed9a04f02862465) 取两组三态先验，各最小质量 1/10，在 L=2、K=0.14226 上差额超过 0.000639。[54 个原子及 832 次候选核验](https://chatgpt.com/space/page_c00b3d8b97748191934302c37179fbe4) 与 [非均匀先验和公平二元区间](https://chatgpt.com/space/page_f7a1c4629a74819193de1c61974ad968) 给出另外两组复算。
# 还缺什么
一般固定有限 k 的 Γₖ 闭式或给定精度停止算法、较高预算固定一强多弱的大乘数支撑、任意参数多列联合极值、完整通道行固定时的精确界仍要分开处理。[幂次定理](https://chatgpt.com/space/page_74c3fd3f41788191b01749a6ba1345d2) 的量词仍有效，本批没有把新的叠次极限当作任意联合趋近的全展开。原任务中固定集合次模、条件历史反例、平均与稀有历史、预算依赖和四字母与互补信息例见 [原验收索引](https://chatgpt.com/space/page_233bd5bda32481919d46f9ef37b5b9f3)，逐历史成本证书见 [继续价值与成本](https://chatgpt.com/space/page_0e093e90270c819185952811ae8a9cd0)。
**文献对照。** [Golovin 与 Krause](https://arxiv.org/abs/1003.3967) 处理逐历史自适应次模性，[Chen 等](https://proceedings.mlr.press/v40/Chen15b.html) 以可分性研究序贯互信息，[Fujii 与 Sakaue](https://proceedings.mlr.press/v97/fujii19a.html) 使用自适应次模比。[Cheng 等](https://proceedings.mlr.press/v180/cheng22a.html) 研究近似条件独立下的模态子集选择。[O’Donnell、Saks、Schramm、Servedio](https://www.microsoft.com/en-us/research/publication/every-decision-tree-has-an-influential-variable/) 把乘积空间决策树的方差与变量影响及读取概率相联。本批要求同一表、两条不同规则、显现前后的动作及仅漏一列的约束。所查资料未确认相同的常数公式，未据此宣称新颖性或优先权。
[回执与更正](https://chatgpt.com/space/page_1bc4d27a89788191aa5df1714518875c) 记录第 455–460 条进程及配置。各篇为私人原生文档，已回读核源，未另编 PDF 或 ZIP，未逐页目视排版，未完成独立复核。
