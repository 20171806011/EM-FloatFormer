# M4 第十二轮｜Frontier 2（RB 与 HY）的独立红队逐行复核与修补终审

**最终判定（Pass-12 Gate 2 终审）：**
* **`stages/F2p_robust.md`（`RB1–RB6`）与 `repro/check_f2p_robust.py` + `repro/check_a12c_robust.py`：PASS（无条件准入）。** 原稿一字未改，所有证明链及 166 项独立逆向检验全数通过。
* **修订后 `stages/F2p_hybrid.md`（`HY1–HY10`）与 `repro/check_f2p_hybrid.py` + `repro/check_a12c_hybrid.py`：全部 6 项初审缺陷（含原 `HY7` 之 `QUARANTINE` 及顺带检出的 `KT` 接口 $W_e$ 漏 $p^{-1}$ 因子）均已完全修复，零回归，全卷 PASS（受限范围条件准入）。**
* **诚实边界（不关闭 `T2.1b / T2.2c`）：** `RB` 与 `HY` 共同确立了无地址熵惩罚的鲁棒投影锐常数（$K_* \in (3.588699, 3.588700)$）、极限向后转移指数 $\delta \to 1/3$、广义 Orlicz/对数尾部扩展及宏观活跃尺度（$\mu B \gg e^{-4h}$）下的无小背景流混合下界；但由 `HY4`（`HY8–HY10` 三元定量障碍）严格确认，无预定配对且无 $C_0 k$ 列次数上限的临界中带（`T2.1b / T2.2c`）仍属 **OPEN（未决）**，不能由当前单向或静态开机路线关闭。

---

## 1. 终审版本、运行命令与文件指纹

路径相对 `closure_work/`，行数按 UTF-8 LF 文本统计，SHA-256 按原始字节计算。在 CPython 3.12.7 下开启断言（禁用 `-O`，`-B -S -X utf8` 仅标准库）运行全部 4 份脚本均返回退出码 `0`。

|文件|行数|字节数|SHA-256|验证结果摘要|
|---|---:|---:|---|---|
|`stages/F2p_robust.md`|187|11,649|`557CA02A53C3F9E4D94A4780E364252F1EABAE00C621FD2550DB9A19DE191209`|与初审字节完全一致（`RB1–RB6`）|
|`repro/check_f2p_robust.py`|159|5,574|`CD0D6E0B25943425FBDA190430449808F0397399CD8449E6F5297C5501F43F7B`|`RB exact checks PASS: 256 adaptive tapes, 427 KL comparisons, 8 reverse cells, 9 report types, 72 edge checks`|
|`repro/check_a12c_robust.py`|1,121|48,536|`A7BEA32457927FA53F2868C7EBED24033614B619ABD7CF0D727B9FCD1FD22B16`|`PASS check_a12c_robust.py: 166 adversarial checks passed (RB1_scalar=77, RB1_adaptive=2, RB2_reversal_pde=24, RB3_RB4_heat_edge=63)`|
|`stages/F2p_hybrid.md`（已修订）|216|20,471|`51EF746E7910400A2D36F3BC564CC3890A79732E55D82F6E62C5A5F5FC8F27AC`|已修复全部初审缺陷（`HY1–HY10`）|
|`repro/check_f2p_hybrid.py`（已修订）|432|18,085|`0E4907813FD8698F64EA2F4F406A638F6AFD03921F00C669D5311C1B179D920F`|`HY exact checks PASS: 1485 integer-power checks, 304 gamma-grid checks, 15 characteristic line checks, 45 Bregman checks, 243 KT-RB6 pairings, K* in [3.588699, 3.5887], K_miss(2) in [0.795905, 0.795906]`|
|`repro/check_a12c_hybrid.py`|784|33,163|`5B8BD70627BE21D7BAE8A88256F2756AD748A13886EB1CE8BC85AB37B1820A07`|`PASS check_a12c_hybrid.py: 555 adversarial checks passed (HY1_HY4=428, HY5_HY6_delta=38, HY7_KT_RB6_4bit=62, HY3_HY8_HY10=27)`|

**依赖核查范围。** 逐行核对与 `stages/M2_envelope.md` (`GP`)、`stages/M2_stationary.md` (`KT`)、`stages/F2p_progressive.md` (`PX`)、`stages/F2p_hjb.md` (`HJ`)、`stages/F2p_endpoint.md` (`ET`)、`stages/F2p_pulse.md` (`EO`)、`stages/F2p_bridge.md` (`BR`) 及 `stages/M4_pass11_critical.md` 的交叉接口，全部一致无越界借用。

---

## 2. `F2p_robust.md` (`RB1–RB6`) 复核摘要与独立验证

（初审全部结论不变，原稿及原脚本字节未动；核心审计要点如下。）
1. **`RB1`（`RB1–RB2`，第 5–54 行）—— PASS：** 独立 $U_i\sim\mathrm{Unif}[0,1]$ 耦合中 $r_i=\Pr(i\in S\mid A,S_{<i})$ 仅依赖 $(A,U_{<i})$，与 $U_i$ 及 $T_{\ne i}$ 独立；给定 $(A,S_{<i},T)$ 时 $S'_i$ 仅与 $T_i$ 相关，链规则得 $I(S';A\mid T)\le 8 J_s$。标量界 $2p D_2(\min(1,r/(2p))\Vert 1/2)\le 8 D_2(r\Vert p)$ 在 $r\in[0,1], 0<p\le 1/2$ 全域成立（$r\ge 2p$ 支利用 $\ln(r/p)-1+p/r$ 单调增，$r\le 2p$ 支利用 $D_2''\ge 1/(2p)$ 与 $\chi^2$）。无 $|S\setminus T|\ln k$ 地址惩罚。
2. **`RB2`（`RB3–RB4`，第 55–112 行）—— PASS：** 在 $0<t\le 1$（从而 $1-\tau\ge e^{-1}$）及固定内点常量 $\nu>0$ 下，$m_i, l_{a,i}\asymp_\nu \tau$、$|l_{1,i}-l_{0,i}|\gtrsim_\nu \tau$、$(1-\eta_i^t)l_{0,i}+\eta_i^t l_{1,i}=m_i$ 且 $\eta_i^t\in[\nu_\eta, 1-\nu_\eta]$（$\nu_\eta=\nu^2/(1-\nu)$）。抽样多项式 $\Phi(x,y)$ 偏导由联合凸性与未报位折回给出 $\partial_y\Phi\le (C_1/\tau)\partial_x\Phi + C_1 K_c'/[\tau(1-x-y)]$（$C_1=C_1(\nu)\ge 1$）；沿特性线从 $(2C_1p/\tau, 0)$ 到 $(0, 2p)$（$0<p\le c\tau, c\le 1/(4C_1)$）保持 $1-x-y\ge 1/2$，得 (RB3)–(RB4)。
3. **`RB3`（`RB5`，第 113–121 行）—— PASS：** Gibbs 变分配合 $\delta\le 1/C$ 及 Jensen 外移 $S\sim\nu_p$。
4. **`RB4`（`RB6`，第 122–186 行）—— PASS：** $\beta>0$ 下 $-\epsilon\ln\epsilon$ 熵增益压过 $-M_{t_f}$ 之 $-O(\epsilon)$ 凹性损失，保证最优律 $\rho_*$ 在正质量大背景下处处严格正；KKT 条件使 $\rho_*$ 亦为线性代理 $\max_\rho\{E_\rho(F_{t_f}-\beta\ln r)-K_{t_f}(\rho)\}$ 之唯一极值点，软化 $m=\ln(r+\zeta)$ 给出 $\le\mathcal H_*$。向后热核导数 $\partial_t U_t$ 与 $w_e e^{F_t}$ 边对称性精确消去得 $E_{\rho_t}[w_e c_e]=E_{\rho_t}[w_e\pi_e(1-x_e)(e^{z_e}-1)]$。第 185 行诚实提示小 $\beta$ 精度及 $\zeta=1$ 显式 $\beta\ln 2$ 不可在小尺度下遗漏。
5. **独立对抗证书 `check_a12c_robust.py`（PASS，166 项）：** 禁用 `-O`，零导入，自建 $10^{24}$ 外向有理区间算术及公分母指数乘积 KL；独立构造 3 维混合字母表强相关非积律、2 位非对称 $(W,Y,X,S,Z)$ 含 $p/\tau\in\{1/100, 1/100\}$ 稀有反排模型、解析 $\partial_s(N_s g)$ 热生成元及 3 位非对称势 $F$ 逐边抵消检查，确认无作弊或边界漏洞。

---

## 3. `F2p_hybrid.md` (`HY1–HY10`) 修复核查与独立验证（Gate 2 复审）

逐项对照初审列出的 6 项缺陷及连带代码修正进行回归与完备性复验：

1. **缺陷 #1 修复确认（`HY1` 第 81 行文字精度）—— PASS：**
   - *初审问题：* 笼统宣称 $\gamma=2$ 将 (RB1) 隐含常数“缩减四分之三以上”（实测 $\nu=1/2$ 时总常数只降约 $59\%$）。
   - *修复验证：* 第 81 行已准确拆分为：常数底数由 $9$ 降至 $1+K_*\approx 4.5887$（缩减约 $49.0\%$），$\ln(1/\nu)$ 惩罚系数由 $(\ln 2-1/2)^{-1}\approx 5.1774$ 降至 $K_{\rm miss}(2)\approx 0.7959$（缩减约 $84.6\%$，使整体常数 $C_\nu(2)$ 对小 $\nu$ 缩减四分之三以上）。`check_a12c_hybrid.py` 第 225–238 行以 $10^{26}$ 有理区间严格核实了上述百分比及 $\nu=1/200$ 时缩减逾四分之三；`check_f2p_hybrid.py` 第 103–111 行亦将 $K_{\rm miss}(2)$ 夹逼升级至 $10^{-6}$ 分辨率 $(0.795905, 0.795906)$。
2. **缺陷 #2 修复确认（`HY2` 式 (HY5)–(HY6) 特性线放缩方向反转）—— PASS：**
   - *初审问题：* 第 93 行将 $\frac{C_1 K_c'}{C_1-\tau}\ln\frac{1-\gamma p}{1-u}$ 错误地放缩为 $\le u\kappa_{\rm line}(u) K_c'$（因 $h(t)=-\ln(1-t)$ 严格凸且 $\gamma p < u$，实为 $> u\kappa_{\rm line}(u)$），并带入 (HY6) 第 100 行与 `check_f2p_hybrid.py` 第 221–222 行。
   - *修复验证：* 第 4 行与第 87–107 行已彻底删除错误放缩，明确利用严格凸函数 $h(t)=-\ln(1-t)$ 在 $[\gamma p, u]$ 上割线斜率严格小于右端切线斜率 $h'(u)=(1-u)^{-1}$：
     \[
      \Phi(0, \gamma p) \le u K_m' + \frac{C_1 K_c'}{C_1-\tau}\ln\!\left(\frac{1-\gamma p}{1-u}\right) \le u\left[K_m' + \frac{1}{1-u} K_c'\right],
      \tag{HY5}
     \]
     并在第 96 行一并列出精确积分因子 $\kappa_{\rm ex}(s,u)=\frac{1}{u(1-s)}\ln\frac{1-su}{1-u} < (1-u)^{-1}$（$s=\tau/C_1\in(0,1)$，验算 $su=\gamma p$ 恒等）。`(HY6)` 第 100 行同步改为 $2u[1+(1-u)^{-1}]$。推论（第 104–107 行）在固定 $\nu>0$ 与 $0<t\le 1$ 下取 $\gamma=\min\{\sqrt{\tau/(C_1 p)},\tau/(4C_1 p)\}\to\infty$，由 $C_1(\nu),\nu_\eta$ 独立于 $(\gamma,p,\tau)$ 且 $(1-u)^{-1}\to 1$ 严格给出 $\liminf_{p/\tau\to 0}\delta(\gamma,p/\tau)\ge 1/3$。`check_f2p_hybrid.py` 第 195–229 行（15 组积分验证 $-\ln(1-u) < A(s,u) < u/(1-u)$）与 `check_a12c_hybrid.py` 第 339–402 行（38 组验证跨至 $p/\tau=10^{-120}$）全部通过。
3. **缺陷 #3 修复确认（`HY3` 命题 2 第 117–118 行尾部对数因子与一致 $\theta$）—— PASS：**
   - *初审问题：* 第 118 行仅写 $\beta(u)=o(u^2)$ 时，在 $\beta=u^2/\ln u$ 下 (PX2) 第三项 $\frac{u^2}{\beta\ln^2(e+\beta)}\to 0$。
   - *修复验证：* 第 117 行将 $\beta$ 规范化为广义逆 $\inf\{t\ge 1/k:\psi(t)\ge 4C_0/\alpha\}$；第 118 行明确要求沿序列存在一致远离零的 $\theta\in(0,1)$ 与 $\beta(u)\ge 1/k$ 满足 $\beta\ln^2(e+\beta)=o(u^2)$，且下界表达式补全为 $1+\min\{(u^2/\beta)^{1/3}, \frac{u^2}{\beta\ln^2(e+\beta)}\}\to\infty$。`check_a12c_hybrid.py` 第 666–701 行对一阶矩发散的对数尾与慢增带进行了对抗性有理检验。
4. **缺陷 #4 与 #5 修复确认（`HY3` 定理 3 (`HY7`) 原 `QUARANTINE` 解除 — 宏观活跃度下界、符号及 $W_e$ 因子）—— PASS：**
   - *初审问题：* (a) $\zeta=1$ 带来不随 $\mu B$ 缩放的 $\beta_*\ln 2=\Theta(v e^{-4h})$，缺乏 $\mu B\gg e^{-4h}$ 前提时在 $B=\Theta(1),k\to\infty$ 下破坏 $H_0$ 下界与 (PX14)；(b) $m_{t_*}$ 混用 $\rho_{t_*}$ 与 $\rho_*$；(c) 命题 2 下未用 $\alpha_{\rm eff}=\theta\alpha$；(d) 另第 169 行旧版 KT 接口 $W_e$ 漏写 $p^{-1}$ 因子。
   - *修复验证：*
     - 第 5 行与第 128–132 行显式增设宏观活跃尺度下界前提 $\beta_*\ln 2 = o(v\mu B)$（即 $\mu B \gg e^{-4h} \iff B \gg \frac{k}{T e^{4h}}$），证明第 147–150、165 行据此合法完成 $H_0$ 吸收并避免向 (PX14) 注入超额偏移；`check_f2p_hybrid.py` 第 323–335 行显式反衬了 $B=1$ 失败与宏观 $B$ 通过，第 505–517 行 `check_a12c_hybrid.py` 验证了比值 $<10^{-6}$。
     - 第 133、137–142、169–172 行已将末端最优律振幅准确区分记为 $m_*^{\rm opt}:=\mu E_{\rho_*} A_S$（不再混为 $m_{t_*}$），并全篇统一使用 $\alpha_{\rm eff}$（(PX1) 取 $\alpha$，命题 2 取一致 $\theta\alpha$）。
     - 第 174 行已补回 $W_e = \exp(-3v\mu p^{-1}\sum_{i\in I\cap S:e\in T_i} a_i)$ 中的 $p^{-1}$ 因子，使之与 $F_{t_f}=3v\mu A_S$ 精确对应；`check_a12c_hybrid.py` 第 488–655 行在独立 4 位（16 字）非对称图上用阻尼不动点求解 $\rho_*$ 至 $<10^{-12}$ 残差，逐对核实了 `W_e` 边不变性与 (KT4)–(KT6) 全套恒等式。
5. **缺陷 #6 修复确认（`HY4` 第 201 行星形拥塞记号微调）—— PASS：**
   - *初审问题：* 原第 196 行字面令 $g_1=1$ 与二元中心 $|J_1-\eta_1|<1$ 不符。
   - *修复验证：* 第 201 行已修订为 $f_1(x)=2x_1-1$（$a_1=1$）且在标准对称二元表下使 $E g_1(X)=\alpha B$（如 $\alpha=1/4, B=1$），完全合乎 `(GP0)/(PX1)`，并在 `check_a12c_hybrid.py` 第 719–742 行精确验证。
6. **无回归与阻塞边界复审（`HY8–HY10`）—— PASS：**
   所有 6 处修复均未引入任何文字、公式或引用回归。三元定量障碍 `HY8–HY10` 与 `check_a12c_hybrid.py` 交叉核验完全一致，且诚实确认 `T2.1b/T2.2c` 仍需结合双库边际 KL 与两臂对称性（如 `BR2`），当前保持 **OPEN**。

---

## 4. 终审各声明核定清单

|标记 / 命题|所在文件与行号|终审裁决|精确适用边界与验证依据|
|---|---|---|---|
|`RB1–RB2` (`RB1`)|`F2p_robust.md` 5–54|**PASS**|任意有限字 $A$、$\nu$-下界积律 $\theta$、$0<p\le 1/2$、独立 $T\sim\nu_{2p}$；无地址熵惩罚；79 项独立对抗检验通过。|
|`RB3–RB4` (`RB2`)|`F2p_robust.md` 55–112|**PASS**|固定 $\nu>0$、$0<t\le 1$（$\tau=1-e^{-t}$）、$0<p\le c(\nu)\tau$；$C_1$ 仅依 $\nu$；24 项反排与 PDE 检验通过。|
|`RB5` (`RB3`)|`F2p_robust.md` 113–121|**PASS**|由 (RB4) 得 $\delta\le 1/C$，含 Jensen 外移 $S\sim\nu_p$；由独立 2 位联合模型检验通过。|
|`RB6` (`RB4`)|`F2p_robust.md` 122–186|**PASS**|固定 $0<t_f\le 1, 0<p\le c(1-e^{-t_f}), \beta>0, \zeta>0$；小 $\beta$ 精度及 $\zeta=1$ 时 $\beta\ln 2$ 不可略；63 项热生成元与边代数检验通过。|
|`HY1–HY4` (`HY1`)|`F2p_hybrid.md` 8–82|**PASS**|全耦合倍率 $\gamma>1$、$0<p\le 1/\gamma$、$r\in[0,1]$ 全局锐常数；$K_*\in(3.588699,3.588700)$，$K_{\rm miss}(2)\in(0.795905,0.795906)$；428 项区间/锐度检验通过。|
|`HY5–HY6` (`HY2`)|`F2p_hybrid.md` 83–108|**PASS**|已修复切线斜率 $(1-u)^{-1}$ 上界；固定 $\nu>0$、$0<t\le 1$ 下 $p/\tau\to 0$ 得 $\liminf \delta\ge 1/3$；38 项特征线与单调收敛检验通过。|
|命题 2 (`HY3`)|`F2p_hybrid.md` 109–120|**PASS**|广义连续/Orlicz 尾部，一致 $\theta\in(0,1)$ 且慢增带满足 $\beta\ln^2(e+\beta)=o(u^2)$；由一阶矩发散样本检验通过。|
|`HY7` + KT 接口 (`HY3`)|`F2p_hybrid.md` 124–179|**PASS（受限范围）**|显式条件：$\beta_*\ln 2 = o(v\mu B)$（即 $\mu B\gg e^{-4h}$）、区分 $m_*^{\rm opt}=\mu E_{\rho_*} A_S$ 与 $m_{t_*}$、含 $p^{-1}$ 的 KT 配对 $W_e$；62 项 4 位图 KKT 与配对检验通过。|
|`HY8–HY10` (`HY4`)|`F2p_hybrid.md` 181–215|**PASS**|三元定量障碍严格确立无预定配对及无 $C_0 k$ 列上限下 `T2.1b/T2.2c` 仍属 **OPEN**；27 项障碍见证通过。|
