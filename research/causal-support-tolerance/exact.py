"""Offline exact arithmetic on the 16-column example and a three-column control."""
from collections import Counter
from itertools import permutations
from json import dumps

if not __debug__:
    raise SystemExit("Assertions must be enabled")

A = (24,32,33,48,49,16,17,5,10,11,13,7,14,6,9,15)
B = (24,5,10,11,13,9,14,15,6,7,17,33,49,16,32,48)
C = (24,13,11,10,5,9,6,7,14,17,49,33,15,16,48,32)
G = tuple(sorted(A))
INDEX = {g: 1 << j for j,g in enumerate(G)}
ALL = (1 << 16)-1
EARLY = B[:5]+(-1,)+B[5:]+(-2,-3)


def parity(x):
    return x.bit_count() & 1


def augment(bs, x):
    for y in bs:
        x = min(x, x ^ y)
    return bs+(x,) if x else bs


def rk(cols):
    v = ()
    for x in cols:
        v = augment(v,x)
    return len(v)


def all_ranks():
    """Independent physical-column rank for every subset, by deleting one column."""
    spaces = [()]*(ALL+1)
    for s in range(1,ALL+1):
        low = s & -s
        spaces[s] = augment(spaces[s ^ low],G[low.bit_length()-1])
    ranks = [len(b) for b in spaces]
    assert ranks[ALL] == ranks[ALL ^ INDEX[24]] == 6
    assert all(ranks[ALL ^ (1 << i)] == 6 for i in range(16))
    return ranks


def width(i,j,h,r=6,m=3):
    assert 0 <= h <= r and 0 <= j <= m and i >= r-h
    return (1 << (m*h+i-(r-h))) * ((1 << j)+((1 << (r-h))-1)*(1 << m))


def by_order(sched,u,v):
    """Cut counts with u or v the address that must remain visible."""
    if len(sched) == 16:
        sched += (-1,-2,-3)
    assert sorted(sched) == [-3,-2,-1]+list(G)
    table = []
    for t in range(20):
        rem = [a for a in sched[t:] if a > 0]
        i = 16-len(rem)
        j = t-i
        if 24 in rem:
            x = y = rk(rem+[u,v])
        else:
            x,y = rk(rem+[u]),rk(rem+[v])
        total = width(i,j,x)+width(i,j,y)
        assert total % 2 == 0
        table.append([t,i,j,x,y,total//2])
    return table


def sched_audit():
    assert sorted(B) == sorted(C) == list(G) and min(G)>0 and len(set(G))==16
    tables = {key:by_order(s,u,v) for key,s,u,v in [
        ("constant_late",B,48,48),("constant_early",EARLY,48,48),
        ("conditional_left",A,15,15),("conditional_right",B,48,48),
        ("conditional_fixed",C,15,48)]}
    assert [row[3] for row in tables["conditional_fixed"]] == (
        [6]*5+[5]*3+[4]*4+[3]*3+[2]+[1]*4)
    assert [row[4] for row in tables["conditional_fixed"]] == (
        [6]*5+[5]*3+[4]*4+[3]+[2]*3+[1]*4)
    assert max(row[5] for row in tables["conditional_fixed"]) == 52428800
    assert max(row[5] for row in tables["constant_late"]) == 18874368
    for name,left,right,expected in [
            ("constant","constant_late","constant_early",14680064),
            ("conditional","conditional_left","conditional_right",14974976)]:
        # First input 24 fixes a balanced half of each unrestricted route.
        # At t=0 both full alphabets are identical, so the average still works.
        joint = []
        for a,b in zip(tables[left],tables[right],strict=True):
            assert a[0] == b[0] and a[5] % 2 == b[5] % 2 == 0
            joint.append((a[5]+b[5])//2)
            assert max(a[5],b[5]) <= (1 << 25)  # two disjoint 24-bit payloads
        assert max(joint) == expected
        tables[name+"_shared"] = joint
    return tables


def exact_fixed(ranks, x, y):
    """Minimax over all last addresses, including all possible pair interleavings."""
    dp = [0]*(ALL+1)
    edges = 0
    for j in range(4):
        for s in range(ALL+1):
            rem, i = ALL ^ s, s.bit_count()
            if rem & INDEX[24]:
                cost = width(i,j,ranks[rem|INDEX[x]|INDEX[y]])
            else:
                cost = (width(i,j,ranks[rem|INDEX[x]])+width(i,j,ranks[rem|INDEX[y]]))//2
            previous = dp[s] if j else (1 << 48 if s else 0)
            z = s
            while z:
                low = z & -z
                prev = dp[s ^ low]
                if prev < previous:
                    previous = prev
                z ^= low
            edges += i + int(j>0)
            dp[s] = max(cost,previous)
    assert edges == 2293760
    return dict(cuts=4*(ALL+1), edges=edges, peak=dp[ALL],
                bits=(dp[ALL]-1).bit_length())


def rank_diagnostics(ranks):
    # If two columns span both 15 and 48 they are precisely those columns.
    pair = INDEX[15]|INDEX[48]
    candidates = [s for s,h in enumerate(ranks) if s.bit_count()==2 and ranks[s|pair]==h]
    assert candidates == [pair]
    lower = Counter(ranks[s] for s in range(ALL+1) if s.bit_count()==5 and s&pair==pair)
    assert sum(lower.values())==364 and min(lower) == 4
    assert ranks[pair | INDEX[24]] == 3
    assert min(width(11,j,h) for h in range(4,7) for j in range(4))==52428800
    assert min((width(14,j,x)+width(14,j,y))//2 for x in range(2,7)
               for y in range(2,7) for j in range(4) if max(x,y)>=3)==33849344
    return dict(remaining_pair=[15,48],remaining_five_rank_hist=sorted(lower.items()))


def uniform(ranks):
    # q(k) computed from every complement; also cross-check chosen short supports.
    q = [0]*17
    for rem,h in enumerate(ranks):
        i = 16-rem.bit_count()
        q[i] = max(q[i],6-h)
    assert q==[0]*4+[1]*3+[2]*3+[3]*3+[4]*2+[5,6]
    grouped = []
    for rank in range(7):
        k = q.index(rank)
        order = {1:(32,33,48,49),2:A[:7],3:B[:10],4:B[:13],5:B[:15],6:B}.get(rank,())
        assert len(order) == k
        assert len(set(order)) == k and set(order) <= set(G)
        s = 0
        costs = []
        for x in order:
            costs.append(width(s.bit_count(),0,ranks[ALL^s]))
            s |= INDEX[x]
        assert 6-ranks[ALL^s] == rank
        end = 37-3*rank
        peak = max([end]+[(v-1).bit_length() for v in costs])
        assert peak == max(end,25)
        grouped.append([k, max(i for i,val in enumerate(q) if val==rank),rank,end,
                        peak,max(end,24)])
    return grouped


def terminal_receipt():
    # Conditional on the first physical bit, G a is still uniform.
    rows = {}
    for priority in ["constant","conditional"]:
        hist = Counter()
        for a in range(1 << 16):
            z = 0
            s = a
            while s:
                low = s & -s
                z ^= G[low.bit_length()-1]
                s ^= low
            x = 48 if priority == "constant" or a & INDEX[24] else 15
            hist[1 if z in (0,x) else 2] += 1
        count = 8*(hist[1]*8 + hist[2]*64)
        assert hist == {1:2048,2:63488} and count==32636928
        rows[priority] = [hist[1],hist[2],count]
    return rows


def faces(s):
    x = s
    while True:
        yield x
        if not x:
            return
        x = (x-1)&s


def small_physical():
    # d=3,m=1. 24 legal fixed orders, 4 possible rows and 16 realized packages.
    cols = (1,2,3)
    prob = {}
    world_checks = support_checks = posterior_checks = 0
    for u in range(4):
        row = sum(parity(u&g)<<h for h,g in enumerate(cols))
        for y in range(16):
            p = [0]*32
            norm = 0
            for latent in range(32):
                expected = (latent & 7) | (parity(latent & (24|row)) << 3)
                mass = 1 + 16*(expected==y)
                norm += mass
                world_checks += int(mass>0)
                for q in range(32):
                    p[q] += mass*parity(q & latent)
            assert norm==64
            c = y ^ (parity(row & y)<<3)
            for q in range(32):
                quarter = 0 if not q else 2 if q>>3 in (1,2) else (
                    1+2*parity(c & ((q&7) | (8*(q>>3==3)))))
                assert p[q] == 16*quarter
                posterior_checks += 1
            prob[u,y] = p
    reports = {}
    for (u,y),p in prob.items():
        k = 1 + (y&1)
        high = 1 << k
        support = tuple(val != prob[u,y ^ high][q] for q,val in enumerate(p))
        for q,b in enumerate(support):
            qvw = q>>3
            expected = False if qvw in (1,2) else bool((q&high)>0) ^ (
                qvw==3 and bool(parity(cols[k]&u)))
            assert b == expected
            support_checks += 1
        reports[u,y] = tuple(p),support
    # For every prefix assignment, count complete common-suffix functions directly.
    checks = transitions = 0
    for order in permutations(range(4)):
        previous = {}
        seen = 0
        for t in range(5):
            if t:
                seen |= 1 << order[t-1]
            tail = list(faces(15^seen))
            labels, by_input, nxt = set(), {}, {}
            for v in faces(seen):
                for u in range(4):
                    sig = tuple(reports[u,v|w] for w in tail)
                    by_input[u,v] = sig
                    labels.add(sig)
                    if t:
                        low = 1 << order[t-1]
                        key = previous[u,v & ~low], bool(v & low)
                        assert nxt.setdefault(key,sig) == sig
                        transitions += 1
            rem = [g for h,g in enumerate(cols) if not seen & (1<<h)]
            i,j = 3-len(rem),int(bool(seen & 8))
            if seen & 1:
                predicted = sum(width(i,j,rk(rem+[g]),2,1) for g in (2,3))//2
            else:
                predicted = width(i,j,rk(rem+[2,3]),2,1)
            assert predicted == len(labels)
            previous = by_input
            checks += 1
    assert world_checks==posterior_checks==support_checks==2048 and checks==120
    return dict(world_checks=world_checks, posterior_checks=posterior_checks,
                high_priority_checks=support_checks, cut_checks=checks, transitions=transitions)


if __name__ == "__main__":
    ranks = all_ranks()
    result = dict(small=small_physical(), uniform=uniform(ranks), geometry=rank_diagnostics(ranks),
                  tables=sched_audit(), receipt=terminal_receipt(),
                  constant_fixed=exact_fixed(ranks,48,48), conditional_fixed=exact_fixed(ranks,15,48))
    assert result["constant_fixed"]["peak"] == 18874368
    assert result["conditional_fixed"]["peak"] == 52428800
    print(dumps(result,sort_keys=True,indent=2))
