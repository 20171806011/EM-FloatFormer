# 不知道最优读者时，按后验重抽能保证什么

## 一个紧的平方根界

固定一条已知记录分布 $q$ 和可行的写入核 $F(m\mid r)$。另有一个不许重写的隐藏位 $Y$，满足 $\Pr(Y=1\mid r)=\theta_r$。写入的本地随机性在给定 $r$ 后与 $Y$ 独立。读者只见 $m$，按共同核 $G(s\mid m)$ 返回旧格式记录。记

$$
\delta_G=\operatorname{TV}(\mathcal L(s,Y),\mathcal L(r,Y)).
$$

定义后验逆核 $D_m(r)=q_r F(m\mid r)/W_m$，其中 $W_m=\sum_r q_rF(m\mid r)$。零质量名字的行可任意补齐。这个逆核只需要记录分布和写入方式，无需知道 $\theta$。则任意 $G$ 都满足

$$
\boxed{\delta_D^2\le\delta_G}.
$$

这控制的是联合总变差。在固定已知 $q$ 下，哪怕有许多不同的二元标签条件分布，同一 $D$ 也能逐项满足这条统计界。若 $q$ 随隐藏输入改变，就不能从不同 $q$ 计算多张后验表供读者暗中选择。

### 证明

给定 $m$，原记录服从 $D_m$，读出服从 $G_m$，两者条件独立。记 $\mu_m=\sum_r D_m(r)\theta_r$。考虑 $[0,1]$ 中的平方损失 $f(s,Y)=(\theta_s-Y)^2$。在固定 $r,m,s$ 时，代入 $E[Y\mid r,m,s]=\theta_r$ 可得

$$
E[f(s,Y)-f(r,Y)\mid r,m,s]=(\theta_r-\theta_s)^2 .
$$

这个共同检验的期望增量不超过总变差。以 $\mu_m$ 为中心展开平方，交叉项为零，因此

$$
\delta_G\ge E(\theta_r-\theta_s)^2
=E(\theta_r-\mu_m)^2+E(\mu_m-\theta_s)^2 .
$$

另一方面，给两边都加上名字 $m$。后验读出下，固定 $m,s$ 的标签概率是 $\mu_m$，原来是 $\theta_s$，而 $(m,s)$ 的边际相同。二元分布的总变差就是参数差的绝对值。删掉 $m$ 不增大总变差，故

$$
\delta_D\le E|\theta_r-\mu_m|
\le\sqrt{E(\theta_r-\mu_m)^2}.
$$

若写入确定，则从两边的记录都可恢复对应名字，第一步不等式取等。未用的名字应先删去或直接忽略其零权。上述各式合并即得结论。

### 费用和支撑

若 $q$ 处处正、无额外解码费用，后验逆核的正读边恰好对应同一名字下正写边的原记录。于是式 (1) 的安全性等价于对每个已用名字

$$
\max_{r:F(m\mid r)>0}c_r-\min_{r:F(m\mid r)>0}c_r\le b .
$$

多项费用可逐坐标检查。仍须另查读许可、菜单、隐藏标记的联合支撑。若某记录上 $Y$ 为确定值，同一名字下另一记录可能使该记录出现原来不可能的标签。平方根界本身不能防止这种情况。所有 $\theta_r$ 严格在零一之间且 $q$ 处处正时，原联合支撑为全域。

见 [CarryBrier](CarryBrier.lean)、[CarryCanonical](CarryCanonical.lean)、[CarryInverse](CarryInverse.lean) 的 `brier_identity`、`dispersion_lower`、`canonical_upper`、`canonical_exact`、`posterior_bound` 与 `diameter`。

## 一族全支撑、费用相同的紧例子

取 $n\ge2$，$2n$ 个等概率记录 $(i,-),(i,+)$，$i=0,\ldots,n-1$。设 $h=1/(n+1)$，两个符号共用 $\theta_i=(i+1)h$。费用全相同，读写均许可。写入确定，负号送到 $\max(i-1,0)$，正号送到 $\min(i+1,n-1)$。每个名字恰有两个来源，名字均匀。名字 $m$ 的条件标签概率在内点为 $\theta_m$，在两端为 $3h/2,\ 1-3h/2$。

* 后验 $D$ 在该名字的两个真实来源中均匀抽取。内点平均绝对偏差为 $h$，两端为 $h/2$。故 $\delta_D=(n-1)/(n(n+1))$。
* 另一共同读者 $G_0$ 无论来源如何，均匀抽取 $(m,-),(m,+)$。它同样精确保留记录边际。内点无误差，两个端点的条件参数只差 $h/2$，故 $\delta_{G_0}=1/(n(n+1))$。
* 任何共同读者都不能更好。设 $a=3h/2$。用以下固定检验，记录在左端时取 $Y$，在右端时取 $1-Y$，其他位置取常数 $a$。任一名字的条件标签概率都在 $[a,1-a]$ 中，所以读出的期望分至少为 $a$。原行在两端的均分是 $h$，中间是 $a$，总均分为 $a-h/n$。因此任意读者的总变差至少 $h/n$，无需预先限制其输出边际。

于是

$$
\frac{\delta_D^2}{\inf_G\delta_G}=\frac{(n-1)^2}{n(n+1)}\longrightarrow1,
\qquad \inf_G\delta_G\longrightarrow0 .
$$

常数不能统一改小，任何大于 $1/2$ 的幂在乘任意固定常数后也会被这族例子违反。所有格子原来都正，硬账单完全相同。差距来自如何使用共同读者。

[CarryReflect](CarryReflect.lean)、[CarryCell](CarryCell.lean)、[CarryEndpoint](CarryEndpoint.lean)、[CarryOptimal](CarryOptimal.lean) 通过相邻反射置换写出来源分组。入口为 `line_exact`、`sharp_factor`、`exact_marginals` 与 `full_right`。[check.py](check.py) 的 `line` 直接累计联合分布，并在小规模上另以有理线性规划验证最小值。
