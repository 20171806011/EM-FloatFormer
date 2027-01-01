"""Strict Structural & Epistemic Verifier for the EM-FloatFormer Theorem DAG.

Enforces:
1. All edge endpoints exist in `nodes.json`.
2. Every node's verification tier belongs to the canonical 12-tier taxonomy.
3. Every node's linked documentation file exists on disk (ignoring #anchor).
4. Every edge type belongs to the 9 allowed typed edge labels.
5. The formal proof subgraph (PROVES, SPECIALIZES, REDUCES_TO, USES_LEMMA,
   QUANTITATIVELY_TRANSFERS) is strictly acyclic (DAG) and contains ZERO
   ANALOGOUS_TO, MOTIVATES, NUMERICALLY_SUPPORTS, or REFUTES edges.
6. No REFUTED or OPEN_FRONTIER node may be the source of a PROVES edge.
"""
from __future__ import annotations

import json
from collections import defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VALID_TIERS = {
    "KERNEL_VERIFIED_FULL",
    "KERNEL_VERIFIED_REDUCTION",
    "KERNEL_VERIFIED_LEMMA",
    "EXACT_CERTIFICATE_VERIFIED",
    "RIGOROUS_INTERVAL_VERIFIED",
    "NUMERICAL_REPRODUCED",
    "MANUSCRIPT_PROOF",
    "CONJECTURE",
    "OPEN_FRONTIER",
    "REFUTED",
    "EMPIRICAL_OFFLINE",
    "EMPIRICAL_PROSPECTIVE",
}
FORMAL_EDGES = {
    "PROVES",
    "SPECIALIZES",
    "REDUCES_TO",
    "USES_LEMMA",
    "QUANTITATIVELY_TRANSFERS",
}
CONTEXT_EDGES = {
    "NUMERICALLY_SUPPORTS",
    "MOTIVATES",
    "ANALOGOUS_TO",
    "REFUTES",
}


def main() -> None:
    nodes_data = json.loads((ROOT / "theorem_graph" / "nodes.json").read_text(encoding="utf-8"))
    edges_data = json.loads((ROOT / "theorem_graph" / "edges.json").read_text(encoding="utf-8"))

    nodes = {}
    for n in nodes_data["nodes"]:
        nid = n["id"]
        assert nid not in nodes, f"Duplicate node id: {nid}"
        assert n["tier"] in VALID_TIERS, f"Invalid tier {n['tier']} on {nid}"
        doc_path = n["doc"].split("#", 1)[0]
        full_doc = ROOT / doc_path
        assert full_doc.is_file(), f"Missing doc file for {nid}: {doc_path}"
        nodes[nid] = n

    adj = defaultdict(list)
    indeg = {nid: 0 for nid in nodes}
    formal_count = 0
    context_count = 0

    for e in edges_data["edges"]:
        u, v, et = e["from"], e["to"], e["type"]
        assert u in nodes, f"Unknown source node: {u}"
        assert v in nodes, f"Unknown target node: {v}"
        assert et in (FORMAL_EDGES | CONTEXT_EDGES), f"Invalid edge type: {et}"

        if et in FORMAL_EDGES:
            assert nodes[u]["tier"] not in {"REFUTED", "OPEN_FRONTIER", "CONJECTURE"}, (
                f"Forbidden formal proof edge from {nodes[u]['tier']} node {u} -> {v}"
            )
            adj[u].append(v)
            indeg[v] += 1
            formal_count += 1
        else:
            context_count += 1

    # Kahn topological sort to certify strict acyclicity of formal proof DAG
    q = deque([nid for nid, d in indeg.items() if d == 0])
    visited = 0
    while q:
        cur = q.popleft()
        visited += 1
        for nxt in adj[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)
    assert visited == len(nodes), f"Cycle detected in formal proof DAG! visited={visited}/{len(nodes)}"

    print(
        f"THEOREM_DAG_OK: nodes={len(nodes)}, formal_edges={formal_count}, "
        f"context_edges={context_count}, cycles=0, analogous_in_proof_dag=0"
    )


if __name__ == "__main__":
    main()
