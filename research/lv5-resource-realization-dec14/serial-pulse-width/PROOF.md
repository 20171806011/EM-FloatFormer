# Serial pulse width: a de Bruijn handoff with a shared observation budget

## 1. A single physical model and operational contract

This extends the one-optional-pulse result in the pinned causal-realization
work, *Observable forecasts, positive memory, and adjustable sensing*
([EM-FloatFormer revision 2d6c656](https://github.com/20171806011/EM-FloatFormer/commit/2d6c65604adfb237bd515655afb01125621112b6)).
The physical model is unchanged. The binary latent state has conditional
success probability $p\in[L,U]=[1/4,3/4]$, starting at $1/2$. A pulse emits
an independent fair bit $e$ and then applies positive transition
$\Pr(X'=1\mid X=x,e)=\lambda x+(1-\lambda)L_e$, with $L_0=L$, $L_1=U$
and $\lambda=1/8$. The resulting filter is
$F_e(p)=\lambda p+(1-\lambda)L_e$. Skip leaves the physical law and the
remembered suffix unchanged. The target revealed after the final seal is
forecasting the noisy diagnostic bit $d(p)=1/4+\beta p$, $\beta=1/2$,
**without** observing it. The full-history reference forecasts after the
same actual actions and receipts, not under an unchosen action. Thus
a pulse may alter the target physical state; this is not deletion from
a fixed hidden-word recovery task.

There are at least $m$ old pulses, which fully support every length-$m$
word, then $H$ optional windows in a public phase clock. Skipping does
not shift the word or announce extra information; the clock advances on
either action. Both outcomes of any pulse are possible for every history
on which that pulse is chosen. The raw outcome is supplied only to that
atomic transition, and to the ideal full-history comparator. It is not a
persistent public signal, an input to any later controller decision or
to the final decoder, or a free actuator transcript. The controller
chooses from its actual live label. The resource is the worst-case sum
of optional pulses on an individual realized branch, with hard cap $B$.
At each declared seal there are at most $K_t$ reusable settled labels.
An action determined from a label adds no action flag, and a global
public clock gives no information about branch spend. We do not price
immutable transition code, time or erased atomic workspace; counted
scratch or an autonomous clock would change the problem. Arbitrary
branching within a label and uncharged work to re-read inaccessible
old flags are not part of this model.

The forecast must hold for **every** reachable old history and receipt
path. With independent auxiliary coins and zero failure, finitely many
receipt strings of the declared horizon allow a single seed good for
all strings (each physical reply sequence is possible whenever chosen).
Thus deterministic lookup tables suffice for this finite hard criterion.
No analogous claim is made for positive-average failure or expected
pulse cost. The examples below can retain the last $m-1$ flags until
the last old flag enters its atomic update. This uses $M=2^{m-1}$
labels at earlier old-acquisition seals; the examples with common cap
all include those seals. For the asymmetric interface example the
old-acquisition cap is stated separately. If other such seals have
a tighter cap, append the mandatory acquisition stages to the exact
certificate below instead of assuming a chargeless initializer.

### Robust suffix geometry

A terminal word $w$ is the last $m$ physical pulse flags. All diagnostic
predictions in a fixed suffix cylinder are in an interval of diameter
at most $\beta(U-L)\lambda^m$. Distinct $m$-cylinders are separated
by at least $\beta(U-L)(1-2\lambda)\lambda^{m-1}$. Indeed, at the
first differing flag read backward the first-level image intervals
have gap $(1-2\lambda)(U-L)$, then the common later flags multiply
this by successive $\lambda$ factors. Hence for any
$$
 \tfrac12\beta(U-L)\lambda^m\ \le \epsilon
 <\tfrac12\beta(U-L)(1-2\lambda)\lambda^{m-1},
 \qquad 0<\lambda<1/3,
$$
one terminal label must specify exactly one $m$-suffix, and its
cylinder midpoint suffices. Choosing $\epsilon$ strictly inside the
displayed nonempty interval gives margins at both sides. Nothing
relies on a rational resonance or zero likelihood. Exact local
replay checks the original rational example and the stronger strict
tolerance at the midpoint of this interval.

## 2. Exact interface for any finite number of windows

In time order let $\operatorname{tail}_m$ keep the last $m$ letters,
and let $\operatorname{lcs}$ denote longest common suffix.
A sealed label whose nonempty set of possible actual pairs
$(w,s)$ consists of current $m$-suffix $w$ and spent budget $s$
has a type
$$
\alpha\{(w,s)\}=(t,b)=(\operatorname{lcs}\{w\},\ \max s).
$$
It represents the suffix cylinder for $t$ together with the worst
spent amount $b$. The type is **a certificate annotation**, not
runtime storage in addition to a label. Write $(t,b)\preceq(u,d)$
when $u$ is a suffix of $t$ and $b\le d$ (the right-hand type may
contain more histories). The join is
$(\operatorname{lcs}(t,u),\max(b,d))$. Let $I$ be skip, and $L_e$
be a pulse with reply $e$:
$$
 I(t,b)=(t,b), \qquad L_e(t,b)=(\operatorname{tail}_m(te),b+1).
$$
A pulse is legal only if $b<B$. The successor type may be any
upper bound of the relevant image type, using **one label per old
label and reply**, not a label selected by the hidden member of
its cylinder.

**Finite serial width criterion.** For each phase choose at most
$K_t$ labeled types with spent bound at most $B$. The same single
initial encoder must cover all starting histories by the initial
types (for the end of the acquisition prefix, all $(w,0)$).
At each earlier optional phase choose skip with one successor,
or a legal pulse with one successor for each bit, all within the
next declared layer. Each successor bounds the corresponding type
image. The terminal types must have $|t|=m$. These conditions are
necessary and sufficient for one controller; no probabilities are
computed online. If the old acquisition itself is charged, include
each old pulse with the same two shifts and cost zero for this
optional-pulse ledger. Start from a known padded word and erase the
padding over the first $m$ old pulses. The future use of all
suffixes is then reached by the two mandatory outcomes at each step.

**Why this is exact.** At every phase record the real histories
reaching each state of an original controller. Its type is the
universal least upper bound of their actual pairs. Applying the
same pulse outcome to every such history sends its spent maximum
to $b+1$: the branch attaining $b$ permits that outcome too. For
suffixes, pushing any nonempty set through $w\mapsto
\operatorname{tail}_m(we)$ transforms its common suffix to
$\operatorname{tail}_m(te)$ exactly. If there were already at least
$m-1$ common bits, all new words agree after discarding only the
oldest; otherwise some two histories disagree on the bit just to
the left of the common suffix, and that bit survives the shift.
Skip is identity. Combining incoming images is exact by the join
description. This proves necessity via the original transition
tables and terminal separation. Sufficiency is the simple
induction: perform the chosen action, read only the current reply,
follow its one successor, and carry the abstract membership
invariant. At end report the cylinder midpoint. The true spent
integer, previous action and floating prediction never have to be
looked up externally; if distinguishing two spends is useful it
has to consume distinct settled labels. The label with mixed
spending can legally pulse iff its **maximum** can.

There are only $(2^{m+1}-1)(B+1)$ nonempty annotated types.
One may keep just a set (even an antichain) per layer: if a type
has an upper bound already present in that layer, reroute its
incoming edges to that dominating label and use the latter's
valid shared continuation. This does not allocate another label
in a subsequent layer. A directed graph of such width-limited
label families and whole-layer incident transitions gives an
exact Boolean reachability formulation. Its vertices depend on
suffix depth and $B$, not the number of physical old transcripts
or number of controller truth-table bits. This is **not** a
polynomial-time optimization claim.

The max bound and common suffix lose no relevant dependence here
only because outcome support is shared, the physical shift is the
same for all histories under one action, optional cost is known
and history-independent, and terminal tolerance gives exact
cylinder separation. If outcome support depends on omitted
history, the worst-spent point might not have that reply; if
each query cares about different features, need not collapse to
one suffix. This is a scoped tightening of the general predictive
state certificate, not a replacement for joint lifted cells.

## 3. Two optional windows: compressed incidence criterion

The shared budgets $B=0,1,2$ all make sense. For $B=0$ keep all
$2^m$ suffixes throughout. For $m=1$ the two constant-bit
self-loops force two terminal labels for any number of windows
(fair replies may keep either constant suffix), and keeping one
bit suffices for a common cap. The remaining formulas take $m\ge2$.

Let $V=\{0,1\}^{m-1}$ and $U=\{0,1\}^{m-2}$. A length-$m$ word
$x$ is an edge of the binary de Bruijn graph on $V$, with in/out
specified by its tail/prefix. Write $\operatorname{in}(C)$ and
$\operatorname{out}(P)$ for all edges incident to $C,P$ as terminal
and initial vertices, respectively. For $v\in V$, $\bar v$
drops its first bit; any two $V$-vertices with the same $\bar v$
are siblings. All sets count distinct edges/vertices, retaining
loops.

### Two-pulse credit ($B=2$)

Choose a subset $D\subseteq U$ of sibling pairs handled by
coarse first-pulse labels. Every $v$ with $\bar v\notin D$
is assigned exactly one scheme:
- $C$: no pulse, so distinguish the two incident input edges;
- $L$: skip first and pulse second, storing the tail $v$;
- $E$: pulse first with known tail $v$; use a declared mask
  $A_v\subseteq\{0,1\}$ telling for which first receipt exactly
  to pulse again. The full mask can always be absorbed into $D$,
  so only $\varnothing,\{0\},\{1\}$ are needed at $E$.

For $d=|D|$, $c=|C|$, and $M=2^{m-1}$, define the middle
pulse tails and middle skip edges:
$$
\begin{aligned}
 P &= L \cup \{ue:u\in D,e\in\{0,1\}\}
         \cup \{\bar v e:v\in E,e\in A_v\},\\
 S &= \operatorname{in}(C)\ \cup\
         \{ve:v\in E,e\notin A_v\}.
\end{aligned}
$$
The exact width criterion is existence of such a **single**
colored incidence cover with
$$
 \boxed{K_0\ge M-d+c,\quad K_1\ge |P|+|S|,\quad
 K_2\ge |S\cup\operatorname{out}(P)|.}
$$
For $P$ the spent types may be mixed $(0,1)$, but $1+1\le2$,
and for $S$ the next action is skip. Incoming edges reaching the
same pulse tail or skip suffix really can merge under these
conditions. Thus a middle label counts once, including when more
than one earlier decision leads to it.

**Why there is no better noncanonical encoder.** With only one
window left a skip label fixes the full suffix, and a pulse label
has a common $(m-1)$-tail, because one common response must work
for all histories on that label. Before the first window every
label must have an $(m-2)$-tail. A first pulse label spanning
both sibling tails must pulse on the second window for **both**
first replies; after either first reply the two possible full
suffixes are still distinct. If any such label serves a sibling
pair, assign all four full suffixes in that pair to it. After
either reply this adds no new middle suffixes to that existing
label. A first pulse label with a known $v$ and full mask can
likewise take the entire sibling pair: each of its pulse
successors knows only $\bar v e$ for the future pulse, so
the new sibling adds neither a new action label nor a new
terminal suffix. Otherwise, for an uncovered $v$ with a first
pulse label, assign both full suffixes to one existing such
label. After its first reply the suffix is always $ve$;
the existing second-window mask remains valid. Finally, when
$v$ has no first pulse label, if any input with that tail
pulses on the second window, assign both inputs to that skipped
first label and its common middle pulse label. The other input
adds no final suffix after a pulse. The sole remaining case is
$C$, requiring two no-pulse labels because their final suffixes
differ. These redirections preserve admissibility on all actual
prefixes, including prefixes longer than $m$. They need no new
labels: for each $D$ or remaining $v$ the retained initial
representative is an original label distinct across the listed
groups, because they cannot share the necessary tail; different
all-skip suffixes are likewise distinct. The middle labels
are counted once per actually required action/type, and no
terminal type should be duplicated. Terminal feasibility and
hard budget are witnessed by the explicit incidence controller.
This proves necessity and sufficiency of the three simultaneous
inequalities, not of their separate minimizations.

### One shared credit ($B=1$), despite two windows

No initial label may span two different $V$-tails, since
even the same eventual single response then leaves distinct
terminal suffixes. Normalize each $v$ to one of:
early pulse $E$; late pulse $L$; no pulse $C$. If any history
with tail $v$ pulses early, redirect the pair to an existing
initial such label. Both early replies from that label already
required the corresponding **skip** middle labels: its credit
is spent, so redirection adds none. If no early pulse but some
history pulses late, redirect to that late pulse. No-pulse tails
need both suffixes. This gives the exact asymmetric criterion:
$$
\begin{split}
 K_0&\ge M+|C|,\\
 K_1&\ge |L|+|\operatorname{out}(E)\cup\operatorname{in}(C)|,\\
 K_2&\ge |\operatorname{out}(E\cup L)\cup\operatorname{in}(C)|.
\end{split}
$$
Here $E,L,C$ partition $V$. For a common cap, postponing all
chosen pulses to the second window copies the first-seal
labels at the middle. The terminal set omits exactly the
edges from $C$ to $V\setminus C$, so neither adding a second
window nor splitting $E$ from $L$ can help. Thus the common
optimum is the one-window $\lceil4M/3\rceil$: $K\ge M+|C|$
and $K\ge 2M-2|C|$. For attainment, use the set $C$ of
vertices with an odd leading zero run before the first
1, adding the all-zero vertex only when $m-1$ is odd. The old
finite directed-cut proof gives exactly the claimed count:
for $n=m-1>0$ even the mutually nonadjacent $C$ has
$(M-1)/3$ elements and $2|C|$ outgoing cut edges; when $n$ is
odd this has $(M-2)/3$ elements, then adding the isolated
vertex relative to that set creates only its own loop, for
$|C|=(M+1)/3$ and $2|C|-1$ cut edges. For $n=0$ both loops
remain and two labels suffice. The same common-cap conclusion holds for
**any** number of optional windows at $B=1$: before its sole paid pulse,
a label can see no new signal, so whether it will eventually pulse
is a function of the initial label and known clock; afterward it
cannot pulse again. The same lower calls for one pulse type per used
tail and one suffix type per unmeasured edge. Postpone all selected
reads to the final window to attain it with the same width cap.
Neither budget accounting nor width is averaged across branches.

## 4. Two falsifications of independent cut composition

### A. Equal scalar widths, forgotten interface bit: smallest $m=2$

Consider asymmetric caps $(K_0,K_1,K_2)=(1,3,3)$ and $B=2$,
with separate earlier acquisition allowance of two labels
(the old controller can still compress to one at the first
optional seal). The following width-only validation falsely
admits:

1. **Stage A valid for a weaker task:** use the one initial
   label, pulse once, emit its new bit $e$ in two middle
   labels (within cap three). This exactly preserves the
   new receipt, not the current $m$-suffix. A
   full-history auditor sees that the set of actual middle
   suffixes is still all four words $00,01,10,11$.
2. **Stage B valid for a different input interface:** given
   an encoder allowed to *read that full middle suffix*,
   the one-window cut with $P=\{0\}$, $C=\{1\}$ gives
   three initial labels. Store the tail-0 pulse label
   and the two tail-1 skip suffixes. The terminal outcomes
   are $00,01,11$, hence exactly three terminal labels.
3. A checker that marks Stage A's middle width $\le3$ and
   Stage B's input width $\le3$ and uses only the measured
   suffix support accepts. But it has inserted a free
   recoding step that splits the real bits $e$ into labels
   according to the forgotten old bit. Genuinely joining
   two correct controllers that exchange the same exact
   suffix, with matching label semantics, has no such
   defect. In particular Stage A here is **not** a valid
   first-stage exact suffix certificate.

Actual infeasibility does not assume Stage A's action.
With only one initial label it either skips or pulses for
all old inputs. Skip leaves no old bit available and one
remaining pulse cannot forget both; pulse first yields one
label per actual $e$ at most, each still containing both
possible predecessor last bits. Therefore both such labels
must pulse again for every possible flag. This reaches all
four terminal words. It is impossible at $K_2=3$;
$(1,2,4)$ is attained by always reading twice. This is the
first nontrivial suffix depth for this kind of width-only
error: at $m=1$ the exact report need only remember the
one-bit receipt (and the two constant self-loops already
force width two for any valid terminal check).

### B. Correct live-label gluing, wrongly independent charge:
first failure at common cap $m=3$

At $m=3$ choose $D=\{0\}, L=\{01\}, C=\{11\}, E=\varnothing$.
The first four labels are: a common first-pulse label for tails
$00,10$, a delayed-pulse label for tail $01$, and the two skips
$011,111$. The middle four labels are pulses with tails
$00,01$ and skips with exact suffixes $011,111$. The same
middle pulse label $01$ is reached by one spent-1 branch
and some spent-0 branches. Its true allowed continuation
requires $B\ge2$. The five terminal labels are
$\{000,001,010,011,111\}$. This is a genuine controller of
widths $(4,4,5)$ and costs never exceeding two, and the old
prefix has width at most four. If the two windows instead use
independent cut solvers which each see one remaining credit,
or count only minimum spent at the mixed label, this exact
label wiring is falsely accepted at shared $B=1$.

The impossibility at shared $B=1$ is not specific to this
controller: the one-credit lower bound above gives $K\ge6$
when $M=4$. It is attained using the parity cut. For $B=2$,
we now show that 5 is optimal common width, even ignoring
all earlier memory. Let $T$ be the set of possible final
suffixes of any correct controller. Its complement cannot
contain a directed walk of length 2 (three vertices, repeats
allowed) on the binary de Bruijn graph with $m$-word vertices:
start in the first word of that walk and adversarially choose
the successive two flag outcomes whenever the controller
pulses. Each optional seal may skip, but skipping cannot
exit the complement. Thus any such walk yields an invalid
terminal register. Conversely this no-walk condition gives
a full-information policy: stop upon hitting $T$, and
otherwise pulse; it does not constitute a finite-width
upper bound. The three-bit graph has disjoint rotation
cycles $000$, $111$, $(010,101)$, and the length-four cycle
$001\to011\to110\to100\to001$.
Each loop requires one terminal representative and the
two-cycle requires at least one. The four-cycle requires
two since any three consecutive omitted bits give a walk.
Thus $K_2\ge1+1+1+2=5$. At $m=2$ the two loops and
two-cycle already force three, which a one-credit plan
attains, so $m=3$ is the smallest common-cap separation
between one and two shared credits. These claims also
hold for all tolerances in the scoped robust interval.

For a smaller asymmetric credit witness at $m=2$, use
$L=\{0\}$, $E=\{1\}$, $A_1=\{0\}$, $C=D=\varnothing$:
initial labels two, middle labels pulse tail 0 and skip
suffix 11, final $\{00,01,11\}$. It meets $(2,2,3)$ at
$B=2$, but at $B=1$, $K_0=2$ implies $C=\varnothing$ and
terminal width four. This matters even though both common
optima at $m=2$ are three.

### A topology-only extension of the terminal bound

For $H$ optional windows, a path of length
$h=\min(H,B)$ in terminal complement is impossible by
the same adversarial argument. Each rotation cycle of
length $\ell$ (binary necklace orbit) must consequently
contribute at least $\lceil\ell/(h+1)\rceil$ vertices to
$T$: runs of omitted vertices between hits have length
at most $h$. Summing over the disjoint rotation cycles
bounds every label arrangement/deterministic shift
controller. This is a lower bound, not a claim of equality
for all $m,H,B$. At $m=1,2,3,4$ and $H=B=2$, rotation alone
gives $2,3,4,9$; the alternative disjoint cycle packing
above improves the three-bit bound to five. At $m=4$
rotation has the two constant loops, one orbit $(0101,1010)$,
and three length-four orbits generated by $0001,0011,0111$.
Its lower bound is therefore $2+1+3\cdot2=9$.
The cover $D=\{01\},\ L=\{000,010,011,110\},\ C=\{100\}$,
$E=\{111\}$ with $A_{111}=\{0\}$ attains $(8,7,9)$.
The common optima in
these four cases are therefore $2,3,5,9$. Because the
terminal obstruction depends on the total number of allowable
pulses, not the number of blank clock windows, these same
four optima hold for **every** $H\ge2$ with total $B=2$:
use the certified two-window controller and skip the rest.
In particular this covers a genuinely shared two-credit
budget across three or more available windows. No larger-depth
frontier is extrapolated from these values.

## 5. Scope and primary related work

Heller, [On stochastic processes derived from Markov
chains](https://www.jstor.org/stable/2238129), treats
positive finite Markov realization of a *law*. Our
operational labels must forecast under the **actual**
public-phase experiment after compressing its private
history, not sample an equivalent new history. Nitinawarat
and Veeravalli, [Controlled Sensing for Sequential
Multihypothesis Testing with Controlled Markovian Observations
and Non-Uniform Control Cost](https://arxiv.org/abs/1310.1844),
study risk-constrained sequential sensing and cumulative
control cost, not this same-clock operational live-state
criterion. The pinned previous base gives its first
one-window cut and the general convex predictive atlas.
The new statement is the exact repeated-window cylinder
interface, its two-window colored incidence reduction,
and the demonstrable incompatibilities of width-only and
spend-reset decompositions in this class. No claim of
global novelty, tractability for general controlled sensing,
all model-specific widths closed-form, autonomous-clock
equivalence, or physical validation is made.
