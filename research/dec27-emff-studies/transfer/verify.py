"""Read local metadata only. Run with Python 3 and numpy, or --math-only."""
import argparse
from collections import Counter, defaultdict
import hashlib
from itertools import product
import json
from pathlib import Path


def check_path(h=6):
    paths = comparisons = cases_tight = 0
    for e in product((0, 1), repeat=h):
        paths += 1
        def j(a, b):
            return int(e[a] == 0 and e[b] == 1)
        adj = [j(a, a+1) for a in range(h-1)]
        delta = sum(adj) - j(0, h-1)
        assert delta == sum(x != y for x, y in zip(e, e[1:])) // 2
        cases_tight += int(delta == 0)
        for a in range(h):
            for b in range(a+1, h):
                s = sum(adj[a:b])
                assert max(0, s-delta) <= j(a, b) <= min(1, s)
                comparisons += 1
    return dict(conditions=h, binary_paths=paths, interval_checks=comparisons,
                single_change_or_constant=cases_tight, failed=0)


def metadata(path):
    import numpy as np
    with np.load(path, allow_pickle=False) as f:
        raw = f['meta_json'].tobytes()
    splits = {}
    for split, records in json.loads(raw)['records'].items():
        caps = {}
        for r in records:
            row = (r['protocol'], r['hardware'], r['sample_rate_hz'])
            assert caps.setdefault(r['capture_id'], row) == row
        splits[split] = caps
    return splits, hashlib.sha256(raw).hexdigest()


def graph(train, key):
    g = defaultdict(set)
    edge_counts = Counter((row[0], key(row)) for row in train.values())
    for p, h in edge_counts:
        g['p', p].add(('h', h))
        g['h', h].add(('p', p))
    comp = {}
    n = 0
    for root in g:
        if root in comp:
            continue
        n += 1
        stack = [root]
        while stack:
            v = stack.pop()
            if v not in comp:
                comp[v] = n
                stack.extend(g[v])
    nprot = sum(t == 'p' for t, x in g)
    return dict(protocols=nprot, tags=len(g)-nprot, edges=len(edge_counts),
                components=n, independent_cycles=len(edge_counts)-len(g)+n,
                tags_with_one_protocol=sum(t == 'h' and len(g[t, x]) == 1 for t, x in g)), comp


def audit(root):
    v3, sig3 = metadata(root/'v30_native_artifacts/wild_disjoint_bundle.npz')
    v4, sig4 = metadata(root/'v40_native_artifacts/wild_disjoint_bundle_v40.npz')
    train, test = v4['train'], v4['test_seen']
    assert not set(train).intersection(test)
    new = set(test).difference(*v3.values())
    hist = Counter(r[0] for r in train.values())
    out = {'meta_sha256': {'v3':sig3,'v4':sig4}, 'train_capture_ids':len(train),
           'test_seen_capture_ids':len(test), 'test_seen_ids_in_v3_train':len(set(test) & set(v3['train'])),
           'test_seen_new_ids':len(new), 'new_protocol_counts':dict(Counter(test[i][0] for i in sorted(new)))}
    for name, key in [('hardware',lambda r:r[1]), ('sample_rate_hz',lambda r:r[2]),
                      ('hardware_and_rate', lambda r:r[1:])]:
        info, comp = graph(train, key)
        by_tag = defaultdict(Counter)
        for row in train.values():
            by_tag[key(row)][row[0]] += 1
        for group, ids in [('test_seen',set(test)),('new',new)]:
            hits = repeat = known = known_hit = inside_missing = 0
            for k in ids:
                p, h = test[k][0], key(test[k])
                c = by_tag.get(h, hist)
                pred = min(c, key=lambda x: (-c[x],x))
                hits += int(p == pred)
                if h in by_tag:
                    known += 1
                    known_hit += int(p == pred)
                    repeat += int(p in c)
                    inside_missing += int(p not in c and comp['p',p] == comp['h',h])
            info[group] = dict(n=len(ids), majority_hits=hits, seen_pair=repeat,
                               seen_tag=known, seen_tag_hits=known_hit,
                               missing_pair_in_same_component=inside_missing)
        out[name] = info
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', type=Path, default=Path.cwd())
    ap.add_argument('--math-only', action='store_true')
    args = ap.parse_args()
    out = {'path_sanity_check':check_path()}
    if not args.math_only:
        out['capture_metadata'] = audit(args.root)
    print(json.dumps(out, ensure_ascii=False, indent=2))
