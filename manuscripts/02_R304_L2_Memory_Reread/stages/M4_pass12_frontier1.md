# M4 · 第十二轮独立反审（前沿 1：`T1.2b` — `IB`、`IW` 与 `TN`）

**当前阶段进度（Phase 1 + Phase 2 全部完成）：** 本轮独立冷启动红队审计已全面覆盖前沿 1（`T1.2b`）的两份 Pass-11 遗留待审草稿 `IB`（`stages/F1q_bellman.md`）、`IW`（`stages/F1q_weak.md`）及最新联合数值推进与障碍分析草稿 `TN`（`stages/F1q_numeric_push.md`）。

**最终判定：**
- **`IB`（`stages/F1q_bellman.md` + `repro/check_f1q_bellman.py`）：PASS**（所有恒等式、边界说明与有限复算均成立；合卷时须遵守 `SPEC.md` §3.1 对 `(C94)`、`(C97)` 的显式跨文件引用改写）。
- **`IW`（`stages/F1q_weak.md` + `repro/check_f1q_weak.py`）：PASS**（所有耦合、逆核对比、针得分与半数上界及协方差余项均成立；各限制边界明确，未夸大适用范围）。
- **`TN`（`stages/F1q_numeric_push.md` + `repro/check_f1q_numeric_push.py`）：PASS**（$10^{25}$ 尺度向外取整区间证书严谨无缺，`(TN1)` 动态网格全实轴覆盖无漏，$0.00005835$ 无条件首项下界严格成立，`(TN5)–(TN8)` 桥接与三重障碍分析无越界宣称；附注两处非阻塞文档注释微瑕见 §4.4）。

---

## 1. 审计标的指纹与自检脚本实跑记录

全部检查均在工作区 `closure_work/` 下执行，命令形式为 `python -B -S -X utf8 ...`（启用全部 `assert`，禁用 `-O`），未调用任何外部模型、网络或 Lean 工具，未改动 `baseline_BQ16/`、`EM-FloatFormer` 或任何被审草稿/证书。

| 简称 | 源文档路径 | 源文档 SHA-256（前 16 位） | 原证书路径 | 原证书 SHA-256（前 16 位） | 实跑结果（exit=0） |
|---|---|---|---|---|---|
| `IB` | `stages/F1q_bellman.md` | `6E72FFF5E4815C24` | `repro/check_f1q_bellman.py` | `474EFA37D02B7C2E` | `IB: exact transcript and message balances, changed optimizers 5 directed cells 60` |
| `IW` | `stages/F1q_weak.md` | `3D08CC1DE14BE401` | `repro/check_f1q_weak.py` | `016982160ADB3ABE` | `IW: reverse cells 24 pin comparisons 12288 nonzero correction verified` |
| `TN` | `stages/F1q_numeric_push.md` | `24F9E828938607C5` | `repro/check_f1q_numeric_push.py` | `04F9A78E84DDDF62` | `PASS TN1-TN6 (scale 10^25): 2216 dynamic grid nodes, 2 infinite limits, 459 quadratic identities; C=0.6546, Kc coeff > 0.000029175, read ratio > 0.00005835` |

完整 SHA-256：
- `stages/F1q_bellman.md`: `6E72FFF5E4815C24E70DA8CC3BE08BFB5B81A89D2F8A25C76EFF117CDA072574`
- `repro/check_f1q_bellman.py`: `474EFA37D02B7C2E1FFB6C1F2110169153630242F173DBA7BBD1781AD52D7EEC`
- `stages/F1q_weak.md`: `3D08CC1DE14BE40165741A332A0D16C6EDAA36F7239CA7C465D9B0CDBED47B32`
- `repro/check_f1q_weak.py`: `016982160ADB3ABEAB24600FD0ACF2A6891732D4F331BC1FEC5550670155036B`
- `stages/F1q_numeric_push.md`: `24F9E828938607C525A2919E5A4F5301ADB60D4F0F464EBFAB0B8DA272C859B1`
- `repro/check_f1q_numeric_push.py`: `04F9A78E84DDDF62B6D5859B026445F7C97F86429756FAA673B083498B656448`

---

## 2. `IB`（`stages/F1q_bellman.md`，`IB1–IB9`）逐行冷启动审计

### 2.1 `IB1`（lines 5–31）：变分余额、满支撑唯一性与一般比较律 `(IB1)–(IB2)`
1. **唯一性与满支撑：** 固定背景 $D$ 及 $\beta > 0$，保持真实 $U$ 边际 $r_u = P(U=u|D)$（仅取 $r_u>0$ 之支撑）。在条件概率单形乘积紧集上，$K_c(P) = \sum_{r_u>0} r_u D(p_u \Vert Q_{J(u)})$ 严格凸（因 $r_u>0$ 且 $Q_{J(u)}$ 满支撑），$K_m(P) = D(\sum r_u p_u \Vert \pi)$ 凸，故 $K_c + \beta K_m$ 存在唯一极小律 $P^*$。若某个 $r_u>0$ 满足 $p^*_u(x)=0$，从同行的正质量格向 $x$ 转移 $t>0$ 质量时，$K_c$ 产生主项 $r_u t\ln t$，$K_m$ 增量为 $O(t)$ 或 $\beta r_u t\ln t + O(t)$，净增量均严格为负，故 $P^*$ 必满支撑（亦对应 `stages/constant_audit_static.md` `(C94)` 的 $F=0$ 情形）。
2. **`(IB1)` 恒等式：** 对所有 $r_u>0$ 与余字 $x$ 成立 $\ln(p^*_u(x)/Q_{J(u)}(x)) + \beta \ln(m^*(x)/\pi(x)) = C_u$。将 $K_c(P)-K_c(P^*)$ 与 $\beta[K_m(P)-K_m(P^*)]$ 展开成 $E_{U|D}D(p_u\Vert p^*_u) + \beta D(m\Vert m^*)$ 加交叉项 $\sum_u r_u \sum_x (p_u(x)-p^*_u(x)) C_u = 0$，第二式精确成立（允许真表 $p_u$ 存在零概率格，因 $p^*_u, m^*$ 满支撑且 $0\ln 0 = 0$）。
3. **`(IB2)` 一般比较律恒等式：** 取任意满足第一式的正表 $v_u(x), w(x)$（在当前 $U$ 支撑上），**不要求** $w$ 是 $v_u$ 按当前 $U$ 边际的混合。事实上，$E D(p_u\Vert v_u) - E D(p^*_u\Vert v_u) - E D(p_u\Vert p^*_u) + \beta[D(m\Vert w) - D(m^*\Vert w) - D(m\Vert m^*)] = \sum_u r_u \sum_x (p_u(x)-p^*_u(x)) [\ln(p^*_u(x)/v_u(x)) + \beta \ln(m^*(x)/w(x))]$，而中括号仅依 $u$（等于两驻点式常数之差），真表与星表使用同一当前边际 $r_u$，故交叉项为零。此设计正是 `IB2` 处理新后验时无需新旧边际匹配的核心。

### 2.2 `IB2`（lines 32–55）：真实重放 `(IB3)` 与消息平衡 `(IB4)`
1. **柱集与积参照更新：** 给定 $D$ 与仅读真实答复的自适应探查（允许提前停止、不读；独立带可先并入背景 $D$，或记入记录 $T$ 中并在给 $D$ 后独立于 $(U,X)$）。每个固定记录值 $T=t$ 对应已读位集合 $A(t)$ 上的一个柱；删去 $A(t)$ 后，两套积参照 $Q_{J(u)}$ 与 $\pi$ 在柱内条件化正好退化为余位上的积参照 $Q_{J(u), R(t)}$ 与 $\pi_{R(t)}$。
2. **条件化旧星表作为 `(IB2)` 比较律：** 按记录将全字拆为 $(T, X_{R(T)})$，KL 链式法则配合真表权重 $P(U=u, T=t|D) = r_u p_u^T(t) = m^T(t) P(U=u|D, T=t)$，给出主消费项 $L_D(T)$ 与余字散度期望。对每个 $m^T(t)>0$ 的 $T=t$，旧星表条件化所得 $v_u = p^*_u(\cdot|T=t), w = m^*(\cdot|T=t)$ 均正，且将原字 `(IB1)` 第一式减去已读位的柱内固定对数项即得余位上的 `(IB1)` 驻点关系（仅改变依 $u$ 的常数 $C_u$）。套用 `(IB2)`（其中 $w = m^*(\cdot|T=t)$ 按星表后验混合，而非真实新后验 $U|D,T=t$ 的混合，恰依赖 `IB1` 的不混合放宽），立得精确等式 `(IB3)`：$\mathcal B(D) = L_D(T) + A_D(T) + E_T \mathcal B(D, T)$。非负项 $A_D(T)$ 因 $U$ 后验改变而通常严格为正，不可略去。
3. **消息平衡 `(IB4)`：** 对看真实 $U, X$ 生成的消息 $N$，余位与参照均不变，故直接以旧未条件化星表 $(p^*_u, m^*)$ 为 `(IB2)` 比较表，链式拆分得增量 $I(N; X|D, U) + \beta I(N; X|D)$。当 $N$ 仅依赖 $U, D$ 及独立带时 $I(N; X|D, U) = 0$，总增量 $\le \beta H(N|D)$；若 $N$ 依赖真字 $X$ 则第一项不再有 $\beta$ 因子抑制。

### 2.3 `IB3`（lines 56–70）：比较律内部校准 `(IB5)`
1. **对 `(C97)` 的调用验证：** 在固定背景 $D$ 与余长 $m_0$ 下，`(IB1)` 极小律 $P^*$ 对应 `stages/constant_audit_static.md` `(C94)`–`(C97)` 中 $F \equiv 0, L_e \equiv 0$（故 $B_x = w_x = 1, R_{x,e} = p^*(U|x)$）的情形，且 `IB1` 假设 $\beta \in (0, 1]$，完全落在 `(C97)` 要求 $-1/2 \le \beta < \infty$ 的区间内。
2. **代数核验：** 记 $r = m^*(y)\pi_x / [m^*(x)\pi_y]$（$y = x^j$），将 $x, y$ 两处 `(IB1)` 第一式相减消去其余位参照与 $C_u$，乘 $r_u$ 求和即得 $m^*(x)E_*[Q_y/Q_x|D,x] = m^*(y)r^\beta$，从而 $t = r^{1+\beta} = E_*[Q_y/Q_x|D,x]\pi_x/\pi_y$。由 $\pi_x + \pi_y = 1$ 与 $Q_x + Q_y = 1$ 精确给出 $E_*[\pi_x/Q_x - 1|D, x] = \pi_y(t - 1)$。因 $b, a \in (0,1)$ 固定，$t$ 落在由 $a, b$ 决定的紧正区间内，且 $E_*[\pi_x/Q_x - 1|D, x]$ 对 $E_*[J_j|D,x]$ 严格仿射、以 $l(x_j)$ 为零点（核对 $(1-\theta)Q_0 + \theta Q_1 = \pi_1$ 与 $\theta=(a-b)/(1-2b)$），故 $t-1$ 线性控制偏差 $E_*[J_j|D,x] - l(x_j)$。反向有向边 $(y \to x)$ 对应 $r^{-1}, t^{-1}$，配对相加 $m^*(x)\pi_y(t-1) + m^*(y)\pi_x(t^{-1}-1) = m^*(x)\pi_y(t-1)(1-t^{-\beta/(1+\beta)}) \ge c(a,b)\beta m^*(x)(t-1)^2$（因 $\beta \in (0,1]$ 且 $t$ 有统一正上下界）。另一方面，未配对前总和为 $\sum_j E_*[\pi_1(X_j)/Q_{J_j}(X_j) - 1]$，在条件乘积参照 $Q_J$ 下单列中心化且一致有界，逐位 Pinsker 加 Cauchy-Schwarz 给出 $\le C \sqrt{m_0 K_c(P^*)}$，合并得 `(IB5)`：$E_0^* \le (C/\beta)\sqrt{m_0 K_c(P^*)}$。

### 2.4 `IB4`（lines 71–114）：剩余问题、平均 `(C108)`、Pinsker 与边界
1. **去重有限终止与 `(IB7)`：** 在任意背景 $D$ 上，若存在有限长随机自适应探查 $T$ 使 `(IB7)` 失败，因重复位不改变记录分布与余位，且对随机带条件后 $L_D(T) = E_{R_0}L_D(T_{R_0}), A_D(T) = E_{R_0}A_D(T_{R_0})$，必存在一棵不重复读位的确定性树 $\tilde T \in \mathcal T_{\rm det}(D)$ 使 `(IB7)` 失败。非零确定性去重树在根部即先读取 1 位，故所有叶均至少新读 1 位，递归树深度至多 $n$ 轮必停。每轮由 `(IB3)` 消耗余额至少 $c q E(|R_t|\mid D_t)$，由初期余额 $E\mathcal B(W) \le (c_0+o(1))nq$ 得 $cq(n - Em_0) \le (c_0+o(1))nq$，即 $Em_0 \ge (1-c_0/c - o(1))n$，且终叶满足全探索版 `(IB7)`。
2. **费用与校准转移：** 合法重放仅揭示真实已读位与独立带，故真表 $E K_c \le c_0 nq$、$E K_m = O(nq)$ 均不增，给全原字后 $K_f$ 不变（$o(n)$）。由极小性 $E[K_c(P^*) + \beta K_m(P^*)] = O(nq)$，配合 $\sqrt q \ll \beta \ll 1$ 得 $E K_m(P^*) = O(nq/\beta) = o(n)$ 及 $E E_0^* \le (C/\beta)\sqrt{E m_0 \cdot E K_c(P^*)} = O(n\sqrt q/\beta) = o(n)$。
3. **平均余长版 `(C108)` 与 `(IB8)–(IB9)`：** 因给 $D$ 后 $P, P^*$ 具有相同 $U$ 边际，$H_*(U|D,X) - H(U|D,X) = [H_*(X|D,U)-H(X|D,U)] - [H_*(X|D)-H(X|D)]$（不论 $X$ 取全字或余字均成立，因已给位已在 $D$ 中固定）。由两表余字积参照 KL 均为 $o(n)$、Pinsker 及交叉熵，右边为 $o(n)$，故 $K_f(P^*) - K_f(P) = B[E_* d_H(U,f) - E d_H(U,f)] + o(n)$（均以全长 $n$ 位基准 $-n\ln(1-b)$ 结算）。对 $m_0(D) \ge m_{\rm cut}$ 的背景逐个套用 `constant_audit_return.md` `(C108)`（其不限制 $U$ 长度 $n$，目标判决 $f(W,X)$ 亦是给定 $(D, X_{\rm rem})$ 的确定整批判决），对 $m_0 < m_{\rm cut}$ 的背景仅损 $O(1) = o(n)$（因 $n \to \infty$），得 $E K_f(P^*) \ge 8\delta(E m_0 - m_{\rm cut}) - o(n) \ge c'' n$，推出 `(IB8)`。接着若每个 $f_i$ 为自适应树，折叠为只在余位提问的 $T_i$ 后，由共同 $U|D$ 边际与 Pinsker，$|P_*(U_i\ne f_i|D) - P(U_i\ne f_i|D)| \le \sqrt{L_D(T_i)/2}$，对 $i=1,\dots,n$ 求和与 Cauchy 给 $\sum_i E L_D(T_i) \ge 2(c')^2 n$，再逐 $D$ 应用 `(IB7)` 给 `(IB9)`。
4. **可选扩充与局限核验：** 扩充条件 $I(N;X|W,U) + \beta I(N;X|W) = o(nq)$ 及 $I(N;U|W,X) = o(n)$ 精准保持 $K_c(P^*) = O(nq), E K_m(P|W,N) = O(nq/\beta) = o(n), K_f = o(n)$。局限声明（line 112）完全诚实：`IB9` 仅给常数级平均单行散度（不直接给 $\Omega(n\ln k)$ 从而不单独闭合 `T1.2b`），且多个真实重放行不可共用同一背景余额直接相加。
5. **有限复算与合卷提示：** `check_f1q_bellman.py` 在 3-bit 非均匀表、$b=1/5, a=2/5, \beta=1$ 上利用素因子对数表严格校验 `IB1–IB5` 恒等式（5 种适应后继均满足新后验、新极小表均改变，及 60 个有向边配对单元），无浮点误差。**合卷提示（`SPEC.md` §3.1）：** 集成进 `build_monograph.py` 第 `11I` 章时，必须显式将 `(C94)`、`(C97)` 改写为指向 `[stages/constant_audit_static.md]` 的引用，避免 `T()` 函数把它们错误改写为不存在的 `(T94)`、`(T97)`。

---

## 3. `IW`（`stages/F1q_weak.md`，`IW1–IW11`）逐行冷启动审计

### 3.1 `IW1`（lines 5–27）：正式观察 $O$、隐藏配对 $L$ 与重放耦合 $Z$
1. **`(IW1)–(IW2)`：** 设 $K_c + K_m + K_G = O(nq)$、$K_f = o(n)$，取 $s \to 0$ 且 $q = o(s)$。按独立概率 $s$ 以 $\pi_1$ 重抽得 $O$，定义隐藏二元标签 $L = \Phi_U(O) = \Phi^U_{\mathcal L_U(W,U)}(O)$。由 `(GT1)` / `(GT4)`（其中 $\sigma = K_c + K_G = O(nq)$），固定 $W, U$ 时部分匹配处方 $\Phi_U$ 对每一位至多读取一个位置（或给常数），故 Hamming Lipschitz 常数至多为 1，从而 $d_H(\Phi_U(O), \Phi_U(X)) \le d_H(O, X)$ 逐样本成立，$E d_H(\Phi_U(O), \Phi_U(X)) \le ns$。结合 `(GT1)` 的 $E d_H(G, \Phi_U(X)) = O(n\ln^5 k/k)$ 及 $c_b^2 E d_H(f(W,X), G) \le K_f + \sigma = o(n)$，得出 `(IW2)`：$E d_H(L, G) + E d_H(L, f(W,X)) = o(n)$。
2. **重放版定义边界：** 允许存在边缘一致的耦合字 $Z$ 满足 $H(X\oplus Z) = o(ns)$；公用号码 $C$ 独立于 $(W,U,X,O)$（甚至不需额外要求 $C \perp Z$，因只使用 $I(C; U,X,O|W)=0$ 与 $H(E_\Delta|W,C) \le H(E_\Delta) = o(ns)$）；菜单 $N$ 满足 $H(N|W,C) = o(ns)$；自适应探查 $T$ 在 $Z$ 上仅看 $W,C,N$ 与此前回答（不可看未入菜单的 $O$），留余位 $R$ 满足 $E|R| \ge \alpha n$。令 $D = (W, O, C, N, T)$。结构清晰无漏洞。

### 3.2 `IW2`（lines 28–53）：针记录与正比例条件方差 `(IW3)–(IW4)`
1. **信息揭示顺序与费用控界（关键核对）：** 针记录 $P$ 伴随完全独立带 $C'$，且其熵条件为 $H(P|W, C, C', N, T, O_{B_0}) = o(ns)$（**特别注意条件中不包含 $O_R$**）。令 $D_0 = (W, C, C', N, T, E_\Delta, O_{B_0}, P)$（含 $E_\Delta = X\oplus Z$ 但不含 $O_R$）。
   - 先公开 $C, C'$（独立无费），再公开 $(N, E_\Delta)$（费用增至多 $H(N|W,C)+H(E_\Delta) = o(ns)$）；
   - 此时已知 $E_\Delta$，在 $Z$ 上重放 $T$ 等价于逐步揭示真实物理位 $X_{B_0}$ 及同时揭示对应的 $O_{B_0}$，按乘积参照链式法则，余位 $(X_R, O_R)$ 上的双层联合 KL 至多仍为 $o(ns)$；
   - 最后公开 $P$，双层 $(X_R, O_R)$ KL 增加至多 $H(P|W,C,C',N,T,O_{B_0}) = o(ns)$。故双层 $(X_R, O_R)$ 给 $D_0$ 的 KL 均为 $o(ns)$。
2. **逆核对比 `(41)` 与 `(IW4)`：** 给定 $D_0, U, O_R$，余位 $j \in R$ 的条件参照逆概率（$X_j \ne O_j$）精确为 $s(1-r_j)\pi_1(O_j)/[(1-s)r_j + s\pi_1(O_j)]$；边际参照 $\pi$ 在 $K_s$ 下不变，故边际逆概率为 $s\pi_1(1-O_j)$。二者均为 $O(s)$ 且对 $r_j$ 的偏导下界给出差值 $\Omega(s)$。套用 `(C110)` 的逆核平方根比较与混匀，由于两层 KL 均为 $o(ns)$，除以 $s$ 后加上 $O(ns^2)$ 即得随机集 $R$ 上求和平均的 `(IW4)`：$\sum_{j\in R} E(E[J_j|D_0, O_R] - l(O_j))^2 = o(n)$。同时在给定 $D_0$ 下把条件参照由 $(1-s)Q_J+s\pi_1$ 换回 $Q_J$ 的单点对数比仅 $O(s)$，故 $O_R$ 给两层的字费用均为 $o(n)$。
3. **众数代入 `(C108)` 得 `(IW3)`：** 取 $\widehat L_i$ 为给定 $(D, P, C')$（其可由 $(D_0, O_R)$ 确定）下 $L_i$ 的条件众数，有 $E d_H(L, \widehat L) \le 2 V(P)$。在给定 $(W, X, O, C, C')$ 后再公开 $(N, E_\Delta, P)$，利用 $(W, C, C', N, T, O_{B_0})$ 是 $(W, X, O, C, C', N, E_\Delta)$ 的函数，条件熵只会减小，故增加的关于 $U$ 的互信息仍至多 $o(ns)$；结合 $K_G = O(nq)$、换中心至多增 $B E d_H(G, \widehat L) \le 2B V(P) + o(n)$ 以及压缩条件到 $(D_0, O_R)$ 不增 KL，得 $U$ 给 $(D_0, O_R)$ 到 $Q_{\widehat L}$ 的费用至多 $2B V(P) + o(n)$。在每个 $|R(D_0)| \ge m_{\rm cut}$ 的背景 $D_0$ 上套用 `(C108)` 并对 $D_0$ 平均（结合 $E|R| \ge \alpha n$），即得 $V(P) \ge c_* n$（$c_* > 0$ 只依赖 $\alpha, a, b$）。

### 3.3 `IW3`（lines 54–72）：几何网格选针与不发针评分 `(IW5)–(IW7)`
1. **网格选格：** 取 $r \to 0$ 满足 $\sqrt r = o(s)$，选缓增 $h \to \infty$ 使 $v_0 = r, v_{j+1} = (1+h^3)v_j \le \sqrt r$ 的格数趋于无穷。每层增抽 $h^3 v_j$ 并公布 $L_i$ 真值（可重抽），累积至 $v_j$ 的期望抽取总数至多 $n[r + \sum_{t<j} h^3 v_t] = n v_j$，故给定签号的条件熵 $\le n v_j \ln 2 \le n\sqrt r \ln 2 = o(ns)$，满足 `IW2`。因总方差 $V_j \in [0, n]$ 单调不增，望远镜求和必存在只依 $(D, U)$ 联合律的格 $v = v_j$ 使两批均方变化 $V_j - V_{j+1} = o(n)$ 且 $V = V_j \ge c_* n$，此即 `(IW5)`。
2. **打分界与 `(IW7)`：** 由 $L_i \in \{0, 1\}$ 及 $p_i = E[L_i|D, P]$，$E[|L_i - p_i|\mid D, P] = 2 p_i(1-p_i)$，从而 $E \sum_i A_i(D, U) = \frac{n}{2V} (2V) = n$，且 $0 \le A_i \le \frac{n}{2V} \le \frac{1}{2c_*}$。结合 `(IW2)` 的 $E d_H(f(W,X), L) = o(n)$，立得 `(IW7)`：$E \sum_i H_i(D, U, X) = n - o(n)$。按趋零网距向下离散化权亦仅改 $o(n)$。

### 3.4 `IW4`（lines 73–120）：全校准下的半数上界 `(IW8)–(IW10)`
1. **通过 `(C10a)` 的收缩：** 对任意在余位上的比较字 $Y$（重放版中已读位 $Y_{B_0}$ 由 $D$ 确定，故 $f_i(W, Y)$ 是 $(D, Y_R)$ 的确定函数；且新针 $P, P'$ 只按 $D, U$ 独立于 $Y_R$ 重抽）。按正式观察 $O_R$ 更新边际参照 $\pi_R$ 后，各位较小的先验概率 $\min(p_j, 1-p_j) = s\min(a, 1-a)$ 或 $s(1-a) \le Cs$（且条件参照化为 $\mathcal R_{p_j}(Y_j|J_j) = Q_{J_j}(\cdot|O_j)$，给 $Y_j$ 后理想后验仍为 $l(Y_j)$）。由 `stages/constant_audit_sequential.md` `(C10a)` 极小先验界得 $R'(s) \le r_*(Cs) \to 0$。以独立概率 $w = hv$ 抽行发布 $f_i(W,Y)$ 合为消息 $M$（含签号），链式展开知 $I(Y_R; M|D) \le n w \ln 2$。代入 `(C10a)` 及 `(IW8)`（注意 $w = hv \ge hr \gg r$，故 $nr = o(nw)$）得 `(IW10)`：$I(U; M|D) = o(nw)$，且因给 $(D,U)$ 后 $P \perp M$，有 $I(U; M|D, P) \le I(U; M|D) = o(nw)$。
2. **鞅顺序揭示与二元恒等式 `(117)`：**
   - 按 $P' \perp M \mid (D, U, P)$ 用数据处理得 $I(M; P'|D, P) \le I(M; U|D, P) = o(nw)$。按行顺序揭示 $P'$ 的抽取与值（历史 $\mathcal G_i$），每步抽签独立于 $(\mathcal G_i, M, L_i)$，Pinsker 得 $2 h^3 v \sum_i E(E[L_i|\mathcal G_i, M] - E[L_i|\mathcal G_i])^2 \le o(nhv)$，即均方和为 $o(n/h^2) = o(n)$。
   - 合并 `(IW5)`（投影 $E[L_i|\mathcal G_i]$ 到 $p_i$），再由 $L^2$ 收缩向 $(D, P, M)$ 投影得 $\sum_i E(E[L_i|D,P,M] - p_i)^2 = o(n)$；再向消息顺序历史 $\mathcal H_i$ 投影得 $\sum_i E(p_i^- - p_i)^2 = o(n)$（其中 $p_i^- = E[L_i|\mathcal H_i]$）。
   - 对 $M$ 按 $\mathcal H_i$ 做链式展开并利用 $L_i$ 是 $(D, U)$ 函数得 $w \sum_i I(L_i; f_i(W,Y)\mid \mathcal H_i) \le I(U; M|D, P) = o(nw)$。每行用 $|E[(L_i - p_i^-)(2 f_i - 1)\mid \mathcal H_i]| \le \sqrt{2 I(L_i; f_i|\mathcal H_i)}$、Cauchy-Schwarz 及 $p_i^-$ 换回 $p_i$ 得 $\sum_i |E[(L_i - p_i)(2f_i(W,Y) - 1)]| = o(n)$。
   - 逐项核对二元恒等式 `(117)`：对任意 $l_*, z_* \in \{0,1\}$ 及 $p \in [0,1]$，$|l_* - p|(2\cdot 1_{\{z_*=l_*\}} - 1) = (l_* - p)(2z_* - 1)$ 四种情形均恒等。撤销额外独立签 $P$ 求期望，常数项 $\frac{n}{4V} \cdot 2V = \frac{n}{2}$，乘积项绝对值和 $\frac{1}{4c_*} o(n) = o(n)$，精确得出 `(IW9)`（实为 $n/2 + o(n)$）。

### 3.5 `IW5`（lines 121–133）：实际屏蔽与独立重抽的协方差余项 `(IW11)`
1. **严格推导验证：** 记 $D_b = (W, O)$、$T_0 = (C, N, T)$，则 $D = (D_b, T_0)$，而 $L_i = \Phi_U(O)_i$ 仅由 $(D_b, U)$ 决定。故在固定 $(D_b, U)$ 下 $L_i \in \{0, 1\}$ 为定值，从而 $E[|L_i - p_i|\mid D_b, U] = |L_i - E[p_i\mid D_b, U]|$ 精确成立！
2. 对使用隐蔽屏蔽后（不看 $T_0$ 的隐藏权 $\bar A_i(D_b, U) = E[A_i(D, U)\mid D_b, U]$，等价于给定 $(D_b, U)$ 独立重抽 $T_0'$）的终点总分，减去耦合 `(IW6)` 总分：二分之一常数部分抵消；余项应用 `(117)` 消去 $L_i(2f_i - 1)$ 项，并利用给定 $(D, U)$ 时 $P \perp Y$（故可先对 $P$ 积分把 $p_i$ 替换为 $\bar p_i(D, U) = E[p_i|D, U]$），即得精确协方差余项 `(IW11)`：
   $$ \frac{n}{4V}\sum_i E\operatorname{Cov}\big(\bar p_i(D,U),\, 2 f_i(W,Y)-1 \mid D_b, U\big). $$
   同时起点处因 $0 \le \bar A_i \le 1/(2c_*)$ 与 $E \sum_i \bar A_i = n$，起点结论 $n - o(n)$ 仍然保持。
3. **使用边界与有限复算：** line 131 明确指出两重边界：（i）`(C99)` 的固定强度屏蔽仅给小但固定比例残差时不能硬套 `(IW8)` 小阶，增大屏蔽强度时亦须重核 `(IW3)` 正方差比例；（ii）即使满足 `(IW8)`，也不可仅因 $2f_i - 1$ 是一比特判决就断定 `(IW11)` 为 $o(n)$。`check_f1q_weak.py` 精确校验了 24 个单点逆核单元、12288 格两批针方差分解、`(117)` 及 3-bit 非均匀表上的 `(IW11)` 非零协方差差额，诚实说明该有限例不替代渐近界。

---

## 4. `TN`（`stages/F1q_numeric_push.md`，`TN1–TN8`）逐行冷启动审计

### 4.1 区间算术引擎、截断余项与熵根包围（`check_f1q_numeric_push.py` lines 12–173）
1. **向外取整类 `I`（$M = 10^{25}$）：** `down(p, q) = p // q` 与 `up(p, q) = -((-p) // q)`（分母均正且除法强制 `assert t.l > 0`）严格实现向下与向上取整；加减乘除分别对四角极值及正区间反函数端取外包，`s < t` 检验 `s.r < I(t).l` 严格分离，无浮点混入。
2. **泰勒余项与尺度：**
   - `exp(x)` 限 $|x| < 80$，缩放 $y = x/256$ 使 $|y| < 0.3125$；27 阶泰勒余项至多 $\frac{(0.3125)^{28}}{28!(1-0.3125/29)} \ll \frac{3}{28!} < 10^{-29} < 10^{-25}$（代码 line 93 已 `assert 3 * M < factorial(28)`），扩充 $\pm 1$ ULP 严格包围，且 $e^{-0.3125} > 0.73 > 0$ 保证 8 次平方均落在非负区间内单调外包。所有实际带入 `exp` 的主要对数项（`l[j]*km[j]`, `s - km[j]`, `(s*l[j]-ln(v))/R`）均在 $[-1, 4]$ 量级，仅 `v = 1 - t + t*exp(s)` 在左段取极大负自变量（$s \ge -67$），因 $1-t > 0.79$ 故 `v.l > 0.79 M` 绝对远离零。
   - `core(x)` 限 $x \in (0.999999, 2.000001)$ 使 $|t| = |(x-1)/(x+1)| < 0.334$，59 阶 `atanh` 余项 $\le \frac{2(0.334)^{61}}{61(1-0.334^2)} < 10^{-27} < 10^{-25}$（line 110 已 `assert`），`ln(x)` 利用 $\ln$ 单调性分别取 `ln1(x.l).l` 与 `ln1(x.r).r`。
3. **熵根单调配对：** $H(x)$ 在 $(0, 1/2)$ 严格递增，由 `2*H(d0) < LOG2 < 2*H(d1)` 夹得 $d \in (d_0, d_1)$；用交叉端点 `H(b0)+H(b0+d1) < LOG2 < H(b1)+H(b1+d0)` 严格夹得 $b \in (b_0, b_1)$，推得 $R \in (0.5900833, 0.5900834)$（独立高精度浮点验证 $R \approx 0.5900833752110045$）。

### 4.2 `TN1`（lines 14–52）：自由倾斜截距与全实轴动态网格认证
1. **双截距 $(\zeta_0, \zeta_1) = (3, 0.0052)$ 的合法性：** 在 `(T76)` 整字收费证明中，原已分别证得 $\sum_e E[(J_e - l_1)1_{\{Z_e=1\}}] = o(n)$ 与 $\sum_e E[(J_e - l_0)1_{\{Z_e=0\}}] = o(n)$，两者各自独立成立，故线性组合 $\sum_e E[\lambda_{Z_e}\zeta_{Z_e}(p_{Z_e}-l_{Z_e})] = o(n)$ 对**任意一对**固定 $(\zeta_0, \zeta_1) \in \mathbb{R}^2$ 均成立（不受任意非 $\mathcal G$-可测随机坏集 $\mathcal B$ 影响）。释放 $\zeta_1$（原 `(T75)` 固定 $\zeta_1 = 0$）完全无损。
2. **对偶函数 $v_j(s)$ 与阈值：** 按分段单边导数与严格凹性核对，$k_j^- = \zeta_j - C/l_j$，$k_j^+ = \zeta_j + C/(1-l_j)$；对 $C=0.6546$，$k_0^- < -66 < -1 < k_1^- < 0 < k_1^+ < k_0^+$（数值约 $-66.084, -0.952, 2.075, 3.661$）。在 $[k_j^-, k_j^+]$ 上 $v_j(s) = l_j s$，外段为 $l_j k' + g(s-k', l_j)$，与脚本 lines 225–233 完全一致。
3. **全实轴无遗漏分段覆盖：** 因 $v_j$ 凸、$R>0$ 且 $g''(s, \theta) \le 1/4$，$L(s) + s^2/8$ 在全 $\mathbb R$ 上凸。
   - **中心段 $[s_{\mathrm{mid},L}, s_{\mathrm{mid},R}] \subset (k_1^-, k_1^+)$：** 由二阶导比较恒等式 $R l(x)(1-l(x)) - (l_1-l_0)^2 x(1-x) = (1-R)(l_1-l_0)^2 (x-a)^2 \ge 0$（脚本 lines 285–295 独立核验 459 个有理点）及 $s=0$ 同值同切（或对偶比较）直接给出 $L(s) \le 0$。
   - **双无穷外段 $(-\infty, s_{\min}]$ 与 $[s_{\max}, +\infty)$：** 由端点动态选取 $s_{\min} = \lfloor k_0^-\rfloor - 1 < k_0^-$ 与 $s_{\max} = \lceil k_0^+\rceil + 2 > k_0^+$，使两支均落入相应外部。化为逻辑坐标 $u = \theta e^s / (1-\theta+\theta e^s) \in (0,1)$ 后，$e^{L(s)/R}$ 是 $u$ 的正仿射函数的 $1/R$ 次幂的凸组合（$1/R > 1$），且脚本 lines 187–189 严格验证两无穷端极限 $u_0 < 1$（约 $0.3641$）、$u_1 < 1$（约 $0.999914$）。
   - **动态过渡网格（2216 节点）：** 三段 $[s_{\min}, -3]$（步长 $h_1 = 1/25$）、$[-3, s_{\mathrm{mid},L}]$（步长 $h_2 = 1/250$，在 `-3` 精确衔接）、$[s_{\mathrm{mid},R}, s_{\max}]$（步长 $h_3 = 1/25$）由 $(k_0^-, k_1^-, k_0^+, k_1^+)$ 动态定界，每节点严格验证 $e^{L(s)/R} < \exp(-1/(32 h^{-2} R))$ 且与端点 `km[j], kp[j]` 保持严格区间分离，由 $L + s^2/8$ 全局凸性控制任意子区间上浮至多 $h^2/32$，从而无缝覆盖整条实轴。
4. **$R_{\mathrm{eff}} > R$ 与对称性边界说明（line 51）：** 所陈述凸包不可缩小性（任何满足 $\phi_j(l_j)=0, \phi_j(0), \phi_j(1) \le C$ 的凸函数均 $\le C\omega_j$）及对抗坏列可集中于单一比特值而迫使惩罚取 $\max(C_0, C_1)$ 均严密正确。

### 4.3 `TN2`（lines 53–90）：多元测试信道与无条件推进 `(TN4)`
1. **一般 $r$-元信道代数 `(TN2)–(TN3)`：** 交叉熵与散度展开准确给出 $d_0, v, P, N$。在 $(1-b)P > bN$ 与 $(1-b)N > bP$ 下，归一化得分 $h_i \in [0, 1]$ 满足 $E\sum h_i \le n \tilde w + o(n)$，且恒有尺度不变量 $\tilde w \max(P, N) = (1-b)[\theta P + (1-\theta)N]$。当 $P \le N$（本节参数经认证 $P \in (0.8169, 0.8170) < N \in (1.6370, 1.6371)$）时，`(TN3)` 的 $c_{\mathrm{opt}} = \Delta/(4Cw)$ 与单向系数 $\Delta^2 / (8 C w N)$ 精确无误；且两种等价的 $\Delta$ 展开式（`Delta` 与先验混合 `D2`）均落入 `(0.0148238, 0.0148239)` 并交集非空。
2. **下界推进 `(TN4)`：** 参数 $(s_0, s_1, z_0, z_1, m) = (.007714, .648808, .105458, .844201, .090625) \in (0,1)^5$ 与 $c = 0.00644385$ 严格满足 $(1-b)P > bN$、$(1-b)N > bP$ 与 $4Cw > 0$，脚本认证单向系数 `limit` $\in (0.000029175, 0.000029176)$，双向和 $2\cdot\text{limit} > 0.00005835$（约 $5.83509 \times 10^{-5}$）。极限次序与双向局部/整读中心取优完全沿用 `(T78)–(T81)`，无任何新增隐含假设。多元讨论中诚实标明为“联合优化显示归并回二元支撑”，并在脚本中核验了 3-元输出分裂的 $(P, N, \Delta)$ 严格不变性，不越界宣称全局解析唯一性定理。

### 4.4 `TN3–TN4`（lines 91–150）：`IB+IW` 桥接、条件门槛 `(TN7)` 与三重障碍 `(TN8)`
1. **无条件双轨桥接 `(TN5)–(TN6)`：** 在 `(TN5)` 下，先只用 $(W, X)$ 运行 `IB4` 停止环路得到 $D_1 = (W, T_{\mathrm{bg}})$（确定性自适应树，完全不看 $O$）。对重放版 `(IW1)` 取 $Z = X$、$N = \varnothing$（$C = \varnothing$），则 $H(X\oplus Z)=0$、$H(N|W,C)=0$、选址仅看 $(W, X_{B_0})$ 而不知 $O$，且由 `IB4` 得 $E|R| \ge (1 - c_0/c - o(1))n \ge \alpha n$（$\alpha = (1-c_0/c)/2 > 0$）。于是 `IB` 在 $D_1$ 上与 `IW` 在 $D=(W,O,T_{\mathrm{bg}})$ 上无条件同时成立，无背景记号混用。
2. **条件关闭门槛 `(TN7)`：** 给定同时满足全校准 `(IW8)`、给定 $(D_b, U)$ 独立重抽 $T_{\mathrm{bg}}'$ 保分 $\ge (1-\delta_1)n$ 及屏蔽协方差控制 $\Delta_{\mathrm{cov}}(Y) \le (1/2-\delta_0)n$（$\delta_0 > \delta_1$）的比较字 $Y$（$Y_{B_0}=X_{B_0}$），按 `(IW9)`（耦合总分 $\le (1/2+o(1))n$）与 `(IW11)`（独立重抽得分 $=$ 耦合总分 $+ \Delta_{\mathrm{cov}}(Y)$）严格导出 $(1-\delta_1)n \le (1-\delta_0+o(1))n$ 之矛盾。方向与符号完全正确。
3. **三重结构障碍 `(TN8)`：** `(B1)` 逐行散度 $\Omega(1)$ vs $k$-问树容许 $O(\ln k)$、`(B2)` $O_R$-后验速率 $E_{\mathrm{obs}} = o(nr^2)$ vs `(IB5)` 无 $O_R$ 全局界 $O(n\sqrt q/\beta)$、`(B3)` 依赖 $Y$ 之屏蔽触发非零 `(IW11)` 协方差余项，三项均精准刻画现有工具的诚实停点，无任何过宣。
4. **合卷接口与两处非阻塞注释微瑕：**
   - **合卷接口（`SPEC.md` §3.1）：** `F1q_numeric_push.md` 已直接引用 `(T75)–(T81)`、`(T1)–(T5)`、`(T99)`，集成至第 `11J` 章时**绝不可**再施加 `T()` 正则替换；本地链接 `(stages/F1q_bellman.md)`、`(stages/F1q_weak.md)` 从 `closure_work/` 解析均有效。
   - **非阻塞微瑕 1：** `F1q_numeric_push.md` line 150 括号内写“验证 $E\sum A_i=n$ 与 `(TN7)` 协方差恒等式 `detached - coupled == (n/(4V))*cov`”，但 `check_f1q_numeric_push.py` lines 355–367 实际显式 `assert` 了 `V_pin > 0` 与 `detached - coupled == ...`，未显式编写 `assert sum(wt*a_bar) == 2*V_pin`（该恒等式已在 `check_f1q_weak.py` line 112 显式 `assert`，且在此 3-bit 表上由定义自动成立）。
   - **非阻塞微瑕 2：** `check_f1q_numeric_push.py` docstring 与输出行仍写 `TN1-TN6`（反映添加 `TN7–TN8` 编号前的早期脚本版本），而 `F1q_numeric_push.md` 正文使用 `TN1–TN8`。此差异纯属标签记述命名，不影响任何证明、区间或检查。

