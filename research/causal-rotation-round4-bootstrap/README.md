# B2 · Three blocks bootstrap an early state with many possible dates

**结论。** [固定模型](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md)中，如果自主机器的并集宽度不超过 $2^{-820}T^5$，则对每个充分大的记录分母，必有一个物理标签在 $T/4$ 之前至少 $\lceil\sqrt T\rceil$ 个不同日期可达。这个命题本身不是矛盾。它给 A 线后半段提供所需入口，**不假定**更新是可交换的、带显式计时器的或平移不变的。关键是把夹在两段数据之间的两种合法等待长度，转化为两次略有差别的旋转。若可复用日期不够快地增加，整数和集一方面必须很小，另一方面却能容纳许多互不相交的平移副本。

## 1. Contract and two inputs from A

Use $T=2q$, $\sigma=T^{-1/2}$, $\varepsilon=T^{-3/2}$, $S=\lceil\sqrt T\rceil$, where $q$ is any sufficiently large strict record denominator in the model. Let $W$ count the union of all physical labels. We use that, for $0<d<q$,
$$
 \|R^d-I\|_2 \ \ge |\sin(d\theta)| > 2/T. \tag{1}
$$
For completeness, writing $\beta=\theta/\pi$ and $p_d,p_q$ for nearest integers, $qp_d-dp_q$ is a nonzero integer (otherwise the shorter index has smaller error). Thus $1<2q\|d\beta\|_{\mathbb R/\mathbb Z}$; apply $\sin(\pi x)\ge2x$ on $[0,1/2]$. Only the weaker chord lower bound in (1) is used here.

For a finite input word $w$ introduce the packet coordinate
$$
 Y(w)=\frac1T\sum_{s=1}^{|w|}R^{-s}e_1w_s,\qquad
 Y(wv)=Y(w)+R^{-|w|}Y(v). \tag{2}
$$
The denominator is the **original** $T$. For a prefix ending on date $i$, the contribution of $w$ to the terminal coordinates after zero padding is $R^{T-i}Y(w)$. In particular the coordinates in (2) are independent of starting date; the test words are proof devices, not stored by the machine.

For a fixed starting label $m$, end label $z$ and length $\ell$, take all coordinates of words that send $m$ to $z$ in $\ell$ steps. A pair at Euclidean distance at most $2\sigma$ can share a receipt on either axis after a common prefix and common zero completion. Consequently its distance is at most $2\sqrt2\varepsilon$. Since $4\sqrt2\varepsilon\le2\sigma$, closeness at $2\sigma$ is an equivalence relation. Write $k(\ell,z)$ for the number of resulting packet classes. At that fixed length all representatives are separated by **strictly more** than $2\sigma$ and the class diameter is at most $2\sqrt2\varepsilon$. A grouping by simultaneous coordinate gaps at most $2\sigma$ in any one available rotated terminal frame gives the identical classes: its close pairs have Euclidean distance at most $2\sqrt2\varepsilon$. Every set is bounded and the class count finite, irrespective of measurability.

Here are the only two inputs needed from [A §§3–4](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/README.md#3-multi-frame-capacity), restated to fix their use. Take $m$ reachable at $r\in[1,S]$ distinct dates with span $<q$, all allowing $4n$ more inputs. For $n\le T/4$, $n\ge128T\varepsilon$, $n^2\ge1024T\varepsilon$:

1. **Multi-frame capacity:** $k(\ell,z)\le5S^2/r\le20T/r$ for every legal continuation length here.
2. **Block mass:** $\sum_{j=0}^{2n-1}\sum_z k(2j,z)\ge n^5 T/2^{22}$.

They apply from every such label, without observing its true date. In particular we are not assuming that sharing a date is already a contradiction.

## 2. A mixed small-sumset bound

For nonempty finite subsets $U,V$ of an abelian group with $N=|U|\le|V|$ and $D=|U+V|/N$, one has
$$
 |U-(V-V)|\le D^4 N. \tag{3}
$$
Indeed, the difference triangle gives
$$
 |U-(V-V)|\,|V|\le |U+V|\,|(V-V)+V|.
$$
To see it, fix one representation $u-w$ per difference with $w\in V-V$, then map the difference and $v\in V$ to $(u+v,w+v)$. Recover the difference by subtraction, and $v$ by the fixed representative. The Plünnecke–Ruzsa inequality gives $|2V-V|\le D^3 N$, proving (3). Here $2V=V+V$ is a sumset. There is **no** assumption on $U-V$, nor on a union with negatively rotated copies.

One short derivation of the borrowed cubic inequality follows [Petridis](https://arxiv.org/abs/1101.3507). Let $X\subseteq U$ be nonempty minimizing $d=|X+V|/|X|$. Then $|X+V+F|\le d|X+F|$ for finite $F$. Upon adjoining one translate $f$, the part $X'\subseteq X$ whose translate was already covered contributes at least $d|X'|$ already-covered sums in $X+f+V$; thus the increase is at most $d(|X|-|X'|)$. Induct. In particular $|X+2V|\le d^2|X|$. The same triangle yields $|2V-V||X|\le|2V+X||V+X|\le d^3|X|^2$. The formal proof uses the existing [pinned Mathlib theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean). The transfer from two physical separator lengths to (3), not the additive-combinatorial inequality itself, is the point of this argument.

## 3. The three-block step

Assume $W\le T^5/2^{820}$. Put $h=n/T$. From the mass bound some end label of each block satisfies
$$
 \sum_{\ell=0,2,\ldots,4n-2} k(\ell,z)
 \ \ge\ 2^{820}h^5T/2^{22}. \tag{4}
$$
Call this a heavy hop. The support of its lengths consists of lengths of genuine words taking its fixed starting label to that fixed end label.

At stage $j\ge0$ suppose the current label $m$ has $r$ available dates with
$$
 2^{748+40j}\le r<S,\qquad n=\lfloor T/2^{j+8}\rfloor,\quad h=n/T.
$$
The horizon check below ensures all paths used remain early and that $h\ge2^{-j-9}$.

**Claim.** At some label reached from $m$ within three blocks there are at least $2^{40}r$ distinct reachable dates, or at least $S$ if that threshold is met first. Count the dates obtained by appending the chosen paths to the original date set. Assume neither happens.

Choose consecutively heavy hops $m\to m_1\to m_2\to m_3$. At every starting label one may keep the original $r$ dates shifted by the length of any one fixed path to that label. The update is stationary, so those histories allow **every** word from the new starting label. A hop with $L$ supported lengths yields at least $L$ dates at the end label even from one fixed starting date. Consequently each hop has at most $2^{40}r$ supported lengths. By (4), using just the lower bound $h^5T/2^{22}$ there, both the first and third hops have a fixed length, say $a$ and $b_3$, with at least
$$
 h^5 T/(2^{62}r)
$$
classes. Select equal integer numbers $N$ of representatives from the two hops, taking the smaller of their two actual class counts. Denote the sets by $B,C$; keep one realizing word per representative. Their diameters are bounded and both sets lie in $[-1,1]^2$ by (2). The third hop's start may be justified using any one path to $m_2$ at this point.

The middle hop has at least $\rho r$ supported lengths where $\rho=h^5/2^{27}$, by (4) and the cap $20T/r$. Here $\rho r>2$ from the stage bounds. Among their angles **modulo $2\pi$** choose two with shortest circular separation. For their lengths $\ell,\ell'$ choose one connecting word each, and put
$$
 P=R^{-a-\ell},\quad Q=R^{-a-\ell'},\quad
 \lambda=\|P-Q\|_2.
$$
For planar rotations the difference acts by a similarity of scale $\lambda$; its squared norm factor is the squared chord. The full-circle pigeonhole bound and (1) give
$$
 2/T<\lambda\le 2\pi/(\rho r)<7/(\rho r). \tag{5}
$$
Here $0<|\ell-\ell'|<q$. Projective closeness alone would not give the upper chord bound for this choice of signs.

**Why independent choices, and why the two lengths need not coincide.** With the first middle word $w$ fixed, every choice in $B\times C$ is realizable as a concatenation from $m$ to $m_3$ of the same length $a+\ell+b_3$. By (2) the packet is
$$
 b+R^{-a}Y(w)+Pc.
$$
Here $b\in B$ and $c\in C$. A different middle word gives a second family at its own fixed length, with $Q$ replacing $P$ and a different constant translation. The same chosen third words are legal since **both** middle paths end at $m_2$. Apply multi-frame capacity separately to the two concatenated families from $m$. After subtracting the respective translations each of $B+PC$ and $B+QC$ is covered by at most $20T/r$ classes of diameter $2\sqrt2\varepsilon$. No class identification across lengths, shared terminal probe across lengths or change to the stopping rule is made.

**Transfer to an exact integer sumset.** Let $[x]=\lfloor x/\varepsilon\rfloor$ componentwise, with the same notation for pointwise images. Put
$$
 U=[B],\qquad V=[PC]\cup[QC],\qquad M=|U+V|.
$$
Separation gives $|U|=N\le|V|$. In an individual true class, the coordinate range of the separately rounded sums is less than $2\sqrt2+2<5$ in integer units. Thus at most 25 distinct sums occur there, even with floor carries. Counting both lengths gives
$$
 M\le1000T/r,\qquad D=M/N\le2^{72}h^{-5}. \tag{6}
$$

**A large family of disjoint translates.** Partition $[-1,1]^2$ into squares of side at most $\sigma/(8\lambda)$ with a consistent endpoint convention. Their number is at most
$$
 (1+16\lambda/\sigma)^2\le(128/(\rho r\sigma))^2
$$
by (5) and $\rho r\sigma\le1$ (an integer $r<S$ satisfies $r<\sqrt T$). A largest patch $C_0\subset C$ has
$$
 K=|C_0|\ge N h^{10}r^2/(2^{68}T)\ge h^{15}r/2^{130}. \tag{7}
$$
The map
$$
 U\times C_0\longrightarrow U-(V-V),\qquad
 (u,x)\longmapsto u-([Qx]-[Px])
$$
is injective. In physical units distinct $u$ are separated by more than $2\sigma-\sqrt2\varepsilon$. The true shifts $(P-Q)x$ vary over diameter at most $\sqrt2\sigma/8<\sigma/4$. After differencing two separately rounded shifts the error is at most $2\sqrt2\varepsilon$. For $T\ge8$ the translates belonging to distinct $u$ are therefore disjoint. For fixed $u$, distinct $x$ give true shift separation $>\lambda\,2\sigma>4\varepsilon$, also greater than $2\sqrt2\varepsilon$. No extra thinning is needed.

Apply (3): $NK\le D^4N$. Equations (6)–(7) imply
$$
 r\le2^{418}h^{-35}\le2^{733+35j},
$$
contrary to $r\ge2^{748+40j}$. This proves the claim. Only the additive sumsets in the proof are commutative; the transition law is unrestricted.

## 4. Seed, budget and conclusion

At $m_{\rm init}$ take $r=1$ and a seed block $n=\lfloor T/256\rfloor$. Its heavy end label has at least $2^{820-45-22}/20\ge2^{748}$ supported lengths using (4), $h\ge2^{-9}$ and the capacity $20T$. Hence it has that many dates before $T/64$. Stop if it already has $S$ dates. Otherwise use §3 at stages $j=0,1,\ldots$ until reaching $S$. Every unsuccessful threshold test increases the number of dates by a factor at least $2^{40}$, so only finitely many stages are used. For each active stage $2^{748+40j}<\sqrt T$, so $2^j<T^{1/80}$, $h\ge2^{-j-9}$ and $n\ge T^{79/80}/512$ for large $T$. Thus the conditions on $n$ in §1 hold throughout. Every path from inception uses fewer than
$$
 T/64+\sum_{j\ge0}12T/2^{j+8}=7T/64<T/4
$$
ticks. This verifies both the span and the remaining-horizon assumptions even for common words combining three hops. In particular a label is reached on at least $S$ dates by $T/4$. The huge constants are deliberately loose and are not estimates of a physical crossover.

This is an implication about **all** sufficiently large strict records, not an experiment at finite size. To apply it, combine A's block mass and multi-frame capacity, this early-date bootstrap, then A's separate post-bootstrap obstruction employing [C's annulus result](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/README.md). There is no reliance here on an already established $T^5$ lower bound or on the restricted additive controller theorem. For a different rotation, one needs the two uniform inputs of §1 and the lower chord scale of (1) on the relevant lengths. Neither a finite-period plant nor a merely dense orbit with uncontrolled nearest returns automatically has these properties.

## 5. Checkable boundary

- [Bootstrap.lean](Bootstrap.lean) verifies 17 declarations: the mixed sumset bound from the library inequality, the finite transfer, floor error and cardinality bounds, injectivity, planar similarity, the failure of the joint numerical and geometric hypotheses of a bad stage, and finite growth induction. Input vectors in its grid theorems are in units of $\varepsilon$, so the old separation is $2T$ and the lower shift gap is 4. It does **not** formalize the plant-to-packet and block-path selection argument, the real covering by patches, circular pigeonholing, the proof of A's input lemmas or the final post-bootstrap contradiction. The compiler and leanchecker were both run.
- [check.py](check.py) gives separate exact standard-library checks: 2,446 finite mixed-set comparisons, 972 scalar-stream word decompositions, 219,961 floor-pair instances in one small class, four record-return patch tests and a rational collision when the lower chord condition is removed. These are local fixtures, not a feasible controller search or a new holdout.
- From a clean copy of this folder run **bash replay.sh** with Python 3.12, Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and dependencies on an absolute LEAN_PATH. On a partial Mathlib build prepare the modules at that checkout first:

~~~bash
lake build Mathlib.Combinatorics.Additive.PluenneckeRuzsa Mathlib.Analysis.Real.Sqrt \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
~~~

The two extra stock modules needed beyond the prepared environment were Mathlib.Combinatorics.Enumerative.DoubleCounting and Mathlib.Combinatorics.Additive.PluenneckeRuzsa, compiled in dependency order with trust zero. No local modifications of their source or generated binaries are distributed.
