# One probability, two possible answers, an unbounded write-width gap

两台预测器看同一串读数，分别只问一个固定问题：“下一个字母会是 0 吗？”
或“会是 1 吗？”正确的概率都只有 **1/8 和 3/8** 两档。
把容差固定为 1/16，两题所需的普通记忆一样多。若每次新读数到来时
只准改一位，第一题所需的寄存器却可以比第二题宽任意多倍。

更意外的是，给两题的逻辑状态重新编号后，任取两个状态，喂给它们同一串
新读数，每一拍两状态的预测差的绝对值，在两题中都完全一样。只看这种
距离，还是分不清哪一题难写。差别在于：从一个状态出发，走**不同**的
读数路径，最终有多少条路径能合到一起？

## A fixed scalar, not a delayed query

A passive source emits one letter per tick. The benchmark gives the
conditional probability of one fixed event on the **next** letter,
given all observations so far. Task X uses the event “next letter is
0”; task Y uses “next letter is 1”. Each task is deployed separately.
There is no late index, menu of queries, experimenter's action,
preannounced suffix or opportunity to wait before predicting.

A deterministic online controller stores b bits. On each letter it
may stay or toggle one bit in either direction. The writer sees the
old word, letter and public time. The report sees the updated word
and time only. Require absolute probability error ≤ ε at every finite
history, including the empty history. There is no hidden history,
persistent scratch, previous report or free extra write. Duplicate
physical representatives and clocked decoding are allowed. The
logical source has no clock input.

For each integer m ≥ 0, one such strictly positive finite source works
**simultaneously for every 0 ≤ ε < 1/8** and gives b_X > m b_Y.
At ε ≥ 1/8, the constant report 1/4 solves both tasks with zero bits.
The accuracy is fixed as the family grows. Unlike
[rolling-width](../causal-rolling-width/README.md), the spacing between
the two probability levels never shrinks.

| Quantity | Task X | Task Y |
|---|---:|---:|
| Current probability values | 1/8, 3/8 | 1/8, 3/8 |
| Next-letter partition by the immediate new probability | even / odd | even / odd |
| Next-letter partition by continued predictive behavior | d singletons | d singletons |
| Minimum unrestricted labels / bits | 2^L / L | 2^L / L |
| Latest necessary distinguishing offset, counting now as 0 | L−1 | L−1 |
| Minimum one-flip width below threshold | dk/3 < b_X ≤ k(d−1) | b_Y = d−1 |

Here d = 2^r = 2L + 2 and L = kr, with k ≥ 2. Thus along the family
Y needs 2L+1 bits and X needs order L²/log L. We give **bounds**, not
an exact X optimum. Full support does not mean a constant minimum
probability for every symbol of the growing alphabet. No expected
loss, fixed-alphabet, randomized-controller, real RF or chip-energy
claim is made.

## A checkable example

At d = 32, k = 3, L = 15, both need 15 unrestricted bits. Y needs
exactly **31** writable bits and X between **62 and 93**. The two
tasks have 32 distinct one-letter successors per state. After three
letters, X can reach 32,768 states from that state and Y only 1,152.

At d = 131,072 and L = 65,535, the [kernel-checked instance](FiniteCase.lean)
has b_Y = 131,071 and 185,792,266 ≤ b_X ≤ 505,278,705, a ratio
**greater than 1,417**. A stronger written count raises the lower
bound to 186,131,842, a ratio greater than 1,420. These are integer
bounds for a constructed family, not enumerations of huge registers.

* [Source, proof, limitations and finite counts](PROOF.md)
* [Kernel statements: fixed_family, physical_bounds, twins](Fixed.lean)
* [The two negative controls](Boundary.lean)
* [Reproduction, exact scope and dependencies](VERIFY.md)
* [Initial local lock](PREREG.md) and [independent CPU evidence](exact.json)

Offline from this directory with the pinned rolling-width sibling:

    bash verify.sh --fresh
