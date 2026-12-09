from fractions import Fraction as F
from itertools import product


prior = F(3,4)
fee = F(1,256)
defer = F(11,20)
alpha = F(1,4)
arms = (0,1,2)
decisions = (0,1,2)


def table(q, lo, hi):
    return (q*(1-lo), q*lo, (1-q)*(1-hi), (1-q)*hi)


def decision_pay(y,d):
    return defer if d == 2 else int(d == y)


def best_accuracy(p):
    return max(p,1-p)


p0 = (1-prior,prior)
p1 = table(F(1,64),F(1,4),F(191,252))
p2 = table(F(1,2),F(5,8),F(7,8))
p2alias = table(F(1,2),prior,prior)
real = (p0,p1,p2)
for pmf in real + (p2alias,):
    assert all(x > 0 for x in pmf) and sum(pmf) == 1
    assert sum(pmf[1::2]) == prior


def business(j, choices):
    pmf = real[j]
    return (sum(pro*payout for pro,payout in (
        (pro,decision_pay(i%2,choices[i//2])) for i,pro in enumerate(pmf)
    )) - (fee if j else 0))


menus = {j: tuple(product(decisions,repeat=len(real[j])//2)) for j in arms}
best = {j:max(map(lambda ds:business(j,ds),menus[j])) for j in arms}
winner = max(best,key=best.get)
assert [best[j]-best[0] for j in arms] == [0,F(1,256),F(-1,256)]
assert winner == 1


def scalar_brier_gain(pmf):
    # Compute achieved expected Brier directly from exact per-outcome
    # labels and then subtract the prior Bayes risk.
    loss = 0
    for u,v in zip(pmf[::2],pmf[1::2]):
        p = v/(u+v)
        loss += u*p**2+v*(1-p)**2
    return prior*(1-prior)-loss


assert (scalar_brier_gain(p1),scalar_brier_gain(p2)) == (F(1,252),F(1,64))
naive = {j:best[j]+scalar_brier_gain(real[j]) for j in arms}
assert max(naive,key=naive.get) == 2
weight_checks = 0
for a,b in product(range(1,33),repeat=2):
    weight = F(a,b)
    n = max(33,64*b//a)+1
    q = F(1,n)
    low,high = F(1,4),(prior-q/4)/(1-q)
    tp = table(q,low,high)
    pp = F(1,4*n)
    exact_a = q*best_accuracy(low)+(1-q)*best_accuracy(high)-prior
    va,vb = scalar_brier_gain(tp), scalar_brier_gain(p2)
    assert all(x > 0 for x in tp) and sum(tp[1::2]) == prior
    assert exact_a == q/2 > pp
    assert va == F(1,4*(n-1)) and weight*(vb-va) > exact_a
    weight_checks += 1


def coupled_table(b):
    # Both physical potential pilots have a well-defined outcome law.
    # For this synthetic check, independently draw them GIVEN the same Y.
    return {(y,va,vb):p1[2*va+y]*b[2*vb+y]/p0[y]
            for y,va,vb in product(range(2),repeat=3)}


first,second = coupled_table(p2alias),coupled_table(p2)
assert all(x>0 for table_ in (first,second) for x in table_.values())
assert sum(first.values()) == sum(second.values()) == 1
assert all(sum(first[y,va,vb] for vb in range(2)) ==
           sum(second[y,va,vb] for vb in range(2))
           for y,va in product(range(2),repeat=2))
assert first != second
assert sum(first[y,va,0] for va in range(2) for y in (1,)) != sum(
    second[y,va,0] for va in range(2) for y in (1,))


def perturb(p):
    out = [p]
    for i,j in product(range(len(p)),repeat=2):
        if i == j or p[i] < F(1,256) or (i%2 != j%2 and len(p) > 2):
            continue
        a = list(p)
        a[i] -= F(1,256)
        a[j] += F(1,256)
        out.append(tuple(a))
    return out


def audit_expectation(reports):
    val = 0
    for a in arms:
        probs,report = real[a],reports[a]
        for i,prob in enumerate(probs):
            loss = sum((x-(i==j))**2 for j,x in enumerate(report))
            val += F(1,3)*prob*(-loss)
    return val


opt = alpha*audit_expectation(real) + (1-alpha)*best[winner]
tests, zeroes = 0,0
expected_optimal_policies = [
    ds for ds in menus[winner] if business(winner,ds) == best[winner]
]
for report in product(*(perturb(r) for r in real)):
    actual_audit = audit_expectation(report)
    ideal_gap = sum(sum((x-y)**2 for x,y in zip(report[j],real[j])) for j in arms)/3
    assert audit_expectation(real)-actual_audit == ideal_gap
    for j in arms:
        for ds in menus[j]:
            decision_gap = best[j]-business(j,ds)
            actual = alpha*actual_audit + (1-alpha)*business(j,ds)
            formula = alpha*ideal_gap + (1-alpha)*(best[winner]-best[j]+decision_gap)
            assert opt-actual == formula >= 0
            if formula == 0:
                assert report == real and j == winner and ds in expected_optimal_policies
                zeroes += 1
            tests += 1
assert zeroes == len(expected_optimal_policies) == 1

easy, hard = F(9,10), F(3,5)
answered_only = easy
all_eligible = (easy+hard)/2
assert answered_only > all_eligible
assert (easy+F(11,20))/2 < all_eligible < (easy+F(13,20))/2

print(f"business net gains A={best[1]-best[0]}, B={best[2]-best[0]}; rank A > no read > B")
print(f"terminal Brier gains A={scalar_brier_gain(p1)}, B={scalar_brier_gain(p2)}")
print(f"naive unit-weight Brier+business ranks B > A: {naive[2]} > {naive[1]}")
print(f"full-support reversals over exact rational weights={weight_checks}")
print("same visible joint (Y,chosen A) in both worlds; hidden B joint differs, independent referee retained")
print(f"enumerated report/action/terminal policy combinations={tests}; unique optimum={zeroes}")
print(f"conditional cherry-pick={answered_only}, full answered baseline={all_eligible}; genuine defer depends on external payoff")
