# Full support with a prescribed graph regime

This is a written extension of the [one-read theorem](DIAMETER.md). Old names are written deterministically before pricing; the read/stop policy may be deterministic or commonly randomized. All tolerances below are for the **all-price informed excess**, not raw loss.

## Any graph, including nonregular ones

Fix a simple graph $G$ on $n\ge2$ vertices, and an integer $d\ge\max(1,\Delta(G))$. Create one slot per edge. Give vertex $i$ an additional $d-\deg(i)$ distinct private slots, used by no other vertex in the clean channel. Fix an orientation for each edge. Each slot has two public tags indexed by a bit $b$. There are

$$
L=2(nd-|E(G)|)
$$

tags. Padding is a physical choice of receipt alphabet, not additional old memory. It gives each vertex $d$ incident slots and keeps the free informed saving equal. No optimality of this tag count is claimed.

Given old vertex $i$ and an unchanged fair target $Y$, choose one of the $d$ incident slots uniformly. Use $b=Y$ at a first endpoint or private slot and $b=1-Y$ at a second endpoint. Independently, with probability $0<\rho<1$, replace the entire tag by a uniform draw among the $L$ tags. The replacement can coincide with the original and is not announced. Thus every tag-bit atom has mass at least $\rho/(2L)$ in every history. The clean comparison sets $\rho=0$.

Define

$$
v=\rho/L,\quad w=v+(1-\rho)/(2d),\quad s=(w-v)/(2w),\quad U=2dws^2.
$$

A tag on an incident slot has mass $w$ and centered posterior $+s$ or $-s$ according to the bit it encodes for this vertex. All other tags have mass $v$ and centered posterior 0. Endpoints on an edge give opposite signs. Thus $U$ is indeed the same for every vertex. At $\rho=0$ the informed observer recovers the bit perfectly; this is **not** true after contamination.

## Exact cells where the induced graph is regular

Let $S$ contain $m\ge1$ vertices and let $G[S]$ be $r$-regular. Then

$$
\beta_m=\frac{(m-1)v}{w+(m-1)v},\qquad
D(S)=U\left[\frac rd+\left(1-\frac rd\right)\beta_m\right].
$$

To see this, minimize the uniform average of the members' excesses. Use centered report 0 on tags with two or zero active endpoints in $S$, and the active sign times $ws/[w+(m-1)v]$ on a tag with one active endpoint. Opposite signals cancel in the double case. There are $2m(d-r)$ singly active tags, each reducing the average excess from the constant report by $(ws)^2/[m(w+(m-1)v)]$. The resulting average is the displayed value.

Every member has $2r$ doubly active incident tags, $2(d-r)$ singly active incident tags, and $2(m-1)(d-r)$ singly active tags belonging to other vertices. These counts make each member's excess equal the average; no graph automorphisms are needed. Thus the average lower certificate is attained in worst case. This does not assert an analogous formula for arbitrary nonregular induced subsets.

## Exact width below the edge threshold

An edge pair costs

$$
E_* = U\left[\frac1d+\left(1-\frac1d\right)\beta_2\right].
$$

Any group containing such a pair costs at least that much, by restriction of a common policy. An independent set of size $m$ costs exactly $U\beta_m$. Consequently at every $0\le\epsilon<E_*$ a group passes iff it is independent and has size at most

$$
b(\epsilon)=\max\{1\le m\le n:U\beta_m\le\epsilon\}.
$$

The minimum number of old names is precisely the minimum number of colors in a proper coloring with each color class of size at most $b(\epsilon)$. The lower inequality in the capacity test is inclusive. At $\epsilon=E_*$ an edge pair can already pass, so the same characterization is not asserted there.

- At zero tolerance and $\rho>0$, even a nonedge pair has positive diameter $U\beta_2$. Width is $n$.
- At zero tolerance and $\rho=0$, width is the chromatic number $\chi(G)$; this recovers the [support-hole phenomenon](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md).
- For $0<\rho\le1/(4d)$ the explicit nonempty interval
  $$
  \boxed{\rho s^2\ \le\ \epsilon\ <\ U/d}
  $$
  gives width **exactly $\chi(G)$** with strictly positive tag-bit masses. Indeed on an independent group the clean incident supports are disjoint. Report the indicated signed $s$ on each such support and 0 elsewhere. A member incurs excess only on others' supports, at most $Lv s^2=\rho s^2$. An edge costs at least $U/d\ge(1-\rho)s^2/d>\rho s^2$. This is a sufficient window, not a claim that both its boundaries are best possible.

Example: a four-cycle with a fifth vertex attached by one edge, $d=3$, $L=20$, $\rho=1/12$. The interval $[3025/153228,605/8136)$ needs two names; exact compatibility needs five. The general result concerns old data alone, not the storage or computational cost of implementing the public report table.
