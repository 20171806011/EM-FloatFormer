# R287 — Cross both repairs and count all same-record reads

At each fair synthetic root let X,U,V,W and the separate reference R be independent fair bits. The target is X XOR R. The two repair switches independently change the registry from 0 to 1 and replace a hardwired slot-0 reader by a registry-following reader. All four arms see the same immutable archive and authenticated reference; address qualification does not see the production X.

| Archive world | no repair | only reader | only address | both |
|---|---:|---:|---:|---:|
| mixed defects: (U,X,W) | 16 | 16 | 16 | 32 |
| erased: (U,V,W) | 16 | 16 | 16 | 16 |
| distributed: (U,V,X XOR U XOR V) | 16 | 16 | 16 | 16 |

The last two worlds are not merely tied on accuracy. For k physical bits let one archive be uniform conditional on parity X, while another is fully uniform independent of X. On any fixed X, each proper subset has precisely the same joint uniform law in both worlds. An adaptive transcript on a root specifies the read values on some coordinate subset; conditioned on its independent decision coins and on the scorer's X,R, its likelihood is the probability of these assignments. If the *union* of all coordinates read at that root is proper, those likelihoods coincide. This applies to every such root, with any number of repeated observations and joint analysis of same-root arms obeying the union cap. It requires no additional data path or prior activity correlated with X beyond the stated transcript. Read all coordinates of the same authenticated record and use a fixed XOR decoder to distinguish the two worlds by success probability 1 vs 1/2. It is not a deterministic world decision on one finite erased record. Wrong-root mixing cannot replace same-record access.

If only the crossed arm succeeds, both repairs were required for this repair surface, not necessarily all possible routes. When none succeeds, report non-recovery rather than loss unless an independent limitation bounds all legal decoders (e.g. a genuine same-state collision on different truths or a formal information bound under declared sampling). A privileged reader that rereads original data or re-encodes is not proof of old archive retention. No physical data or Qwen was used.
