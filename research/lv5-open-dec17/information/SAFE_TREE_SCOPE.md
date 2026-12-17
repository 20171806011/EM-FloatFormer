# Lean core audit of the expandable coset-count argument

Replay from this directory using the command: lean -t 0 SafeTree.lean. Lean version 4.19.0; no Mathlib. The included log was produced with trust level zero.

**Payload and target:** Histories are abstract in the count and binary XOR vectors in the translation lemma. Target maps can differ between modes. The accumulated agreement is kernel membership for stacked linear targets.

**World knowledge:** Each world contributes its effective blind space U_i. Nested blindness lifts a difference inside U_i to every later world. The theorem accumulated_safe derives agreement for all later targets from the zero-error sharing of a seal label and blindness of the pair at level i.

**Resources:** The outer archive alphabet is Fin B (e.g., B=2^b), not a free shared random seed. Each branch quota is a count of permitted relative subcosets within its parent. Physical address and reply costs determine the blind spaces upstream; they are not identified with the branch quota.

Machine-proved:
1. Cert demands only that within a shared parent cell, matching local codes imply matching child tags. It allows reuse of local codes in different parent cells. Terminal separation expresses that agreement in every actual coset at full resolution identifies a history.
2. path_inj composes these local obligations by induction to derive full path injectivity. paths_length counts all budget-compatible paths by list induction. The length comparison is proved via using erase on the cover list; thus seal_capacity does not assume global injectivity or cardinality.
3. xor_child_sep shows how, from a common representative per shared parent and a quotient code on its acceptable differences, one obtains the branch's local separation. accumulated_safe is a separate bridge from world order to target agreement.
4. no_collapsed_branch rules out any certificate with quotas [2,1] on four histories. local_reuse explicitly gives two distinct histories with the same local code, still separated globally.

Paper, not Lean: equivalence of noisy observation supports to blind-space membership; construction of quotient codes of cardinality 2^(dim C_j−dim(C_j∩U_{j−1})); selecting a representative from each actual restricted class; computing ranks from an actual experiment schedule; complementary-space construction attaining the bound. This is therefore an independently checked generic lower-bound step, not a fully machine-verified noisy-geometry or upper-bound theorem. No RF, physical hardware, or training is involved.
