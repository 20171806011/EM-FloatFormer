#!/usr/bin/env python3
"""EM-FloatFormer 四槽闭环诊断，独立 CPU 算例（Python 3 + NumPy）。

运行 python em_four_slot_probe.py
目的：对于按槽位标号的 4×4 Hermitian Gram 矩阵，已保存可信边的模长
与所有可用三角环的复相位时，找出还需要定向四环相位的掩码。
节点规范为各槽独立的常相位。方向查询使用固定槽位顺序。
输入是一份由上游确定的可信边掩码，实验不估计这个掩码。
丢失边在行列式诊断里置零不代表其物理值为零。

参考
  EM-FloatFormer / research/dot91_four_pillar_math_proofs/
    DOT91_FOUR_PILLAR_THEOREMS.md（B、D）
  OpenAI / Synthetic arithmetic cohomology I, build/main.tex L9417–9487
    仅借用删点、匹配和闭环修正的思路。本文算的是普通复矩阵行列式。
  Chien, Waldron, arXiv:1312.5393（Bargmann 不变量）

这不是合成算术上同调的实现，也不对第 I 卷的三角形问题给出答案。
不读取模型或真实信号，不依赖训练。测试 CSV 输出可由调用方重定向。
"""
import itertools as it
import numpy as np

V = tuple(range(4))
EDGES = tuple(it.combinations(V, 2))
TRIS = tuple(it.combinations(V, 3))
RINGS = ((0,1,2,3), (0,1,3,2), (0,2,1,3))
SUBSETS = [s for n in range(5) for s in it.combinations(V, n)]
MATCHES = (((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))


def path(c):
    return tuple(zip(c, c[1:] + c[:1]))


def available(m, c):
    return all(m[i,j] for i,j in path(c))


def product(g, c):
    out = 1.
    for i,j in path(c):
        out = out * g[...,i,j]
    return out


def mask_for(edges):
    m = np.zeros((4,4), bool)
    for i,j in edges:
        m[i,j] = m[j,i] = True
    return m


def required_cycle(m):
    """Return a canonical oriented 4-cycle or None. On K4 all other cycles
    are triangles or split into two triangles over a retained nonzero chord."""
    m = np.asarray(m, bool)
    if m.shape != (4,4) or not np.array_equal(m, m.T):
        raise ValueError('Expected a symmetric 4x4 mask')
    for a,b,c,d in RINGS:
        if available(m,(a,b,c,d)) and not (m[a,c] or m[b,d]):
            return (a,b,c,d)
    return None


def patch(g, m, min_edge=0.):
    """One optional phase. Returns (ordered slot indices, phasor, valid).
    If valid is False never treat the zero sentinel as a measured phase.
    min_edge is a caller-chosen reliability threshold, not a calibrated cutoff.
    The mask must already exclude all edges below the reliability threshold.
    In a tensor implementation route by slot labels and conjugate on reversal.
    """
    c = required_cycle(m)
    if c is None:
        return None, 0j, False
    z = np.asarray([g[i,j] for i,j in path(c)],complex)
    if not np.all(np.isfinite(z)) or np.any(abs(z) <= min_edge):
        return c, 0j, False
    return c, np.prod(z/abs(z)), True


def residual(g, m):
    """Alternating deletion over subsets, minus the three two-edge matchings.
    For the masked off-diagonal H the alternating sum equals det(H).
    The remaining permutations on four vertices are oriented 4-cycles.
    """
    h = np.where(m, g, 0j)
    np.fill_diagonal(h, 0)
    a = h + np.eye(4)
    d = sum((-1)**(4-len(s)) * np.linalg.det(a[np.ix_(s,s)]).real
            for s in SUBSETS)
    assert abs(d-np.linalg.det(h)) < 1e-11
    return d - sum(abs(h[i,j]*h[k,l])**2 for (i,j),(k,l) in MATCHES)


def oriented_by_deletion(g,m):
    """Virtual phase shift of an edge, requiring original complex data.
    This algebraic probe need not preserve positive definiteness.
    It cannot recover a missing imaginary part from real minors alone.
    """
    c = required_cycle(m)
    if c is None:
        raise ValueError('Need one chordless cycle')
    i,j = c[:2]
    alt = g.copy()
    alt[i,j] *= 1j
    alt[j,i] = alt[i,j].conjugate()
    return (-residual(g,m) + 1j * residual(alt,m))/2


def recover_forest(g):
    """Diagonal pin experiment from Sec. 'Recovering the forest from sections'.
    Here the measured length is *defined* as det(G + pin), not the paper's
    arithmetic section length. On a Hermitian positive definite forest support,
    gauge phases can make every nonzero off-diagonal entry nonpositive.
    In that gauge the inverse is entrywise nonnegative. Thus absolute values
    suffice to recover the diagonal and edge magnitudes, never the raw phases.
    """
    def length(*verts):
        pin = np.zeros(4)
        for i in verts:
            pin[i] = 1.
        return np.linalg.det(g+np.diag(pin)).real
    l0 = length()
    l1 = np.array([length(i) for i in V])
    c = np.diag(l1/l0-1)
    for i,j in EDGES:
        x = (l1[i]*l1[j]-l0*length(i,j))/(l0*l0)
        if x < -1e-11:
            raise ArithmeticError("negative squared modulus beyond roundoff")
        c[i,j] = c[j,i] = np.sqrt(max(0.,x))
    return np.abs(np.linalg.inv(c))


def audit_masks():
    rng = np.random.default_rng(387)
    n_forest = n_tri = n_hole = n_relabel = 0
    maxerr = ferr = 0.
    for bits in it.product((False, True),repeat=6):
        m = mask_for(e for e,b in zip(EDGES,bits) if b)
        g = np.eye(4,dtype=complex)
        for i,j in EDGES:
            if m[i,j]:
                g[i,j] = rng.uniform(.1,.29)*np.exp(1j*rng.uniform(-np.pi,np.pi))
                g[j,i] = g[i,j].conjugate()
        assert np.linalg.eigvalsh(g).min()>0
        cycles = [c for c in RINGS if available(m,c)]
        expected = -2 * sum(product(g,c).real for c in cycles)
        maxerr = max(maxerr,abs(expected-residual(g,m)))
        hole, phase, valid = patch(g,m)
        if hole:
            n_hole += 1
            assert valid and not any(available(m,t) for t in TRIS)
            assert abs(oriented_by_deletion(g,m)-product(g,hole)) < 1e-11
            assert abs(abs(phase)-1)<1e-12
        elif any(available(m,t) for t in TRIS):
            n_tri += 1
        else:
            n_forest += 1
            ferr = max(ferr,np.max(abs(recover_forest(g)-abs(g))))
        for c in cycles:
            if c == hole:
                continue
            a,b,j,d = c
            if not m[a,j]:
                a,b,j,d = b,j,d,a
            assert m[a,j]
            v = product(g,(a,b,j))*product(g,(a,j,d))/abs(g[a,j])**2
            assert abs(v-product(g,c))<1e-12
        u = np.exp(1j*rng.uniform(-np.pi,np.pi,4))
        rotated = u.conj()[:,None]*g*u[None,:]
        for perm in it.permutations(V):
            mr = m[np.ix_(perm,perm)]
            gr = rotated[np.ix_(perm,perm)]
            c, v, ok = patch(gr,mr)
            assert (c is not None) == (hole is not None)
            if ok:
                w = product(g,tuple(perm[i] for i in c))
                assert abs(w/abs(w)-v)<1e-12
            n_relabel += 1
    assert (n_forest,n_tri,n_hole)==(38,23,3) and maxerr<1e-11
    assert ferr<1e-6   # sqrt of cancellation noise for zero entries
    print('forest_det_probes_per_example,max_abs_entry_error')
    print(11,format(ferr,'.3g'),sep=',')
    print('forest,triangles_suffice_with_cycles,extra_phase,masks_x_permutations,max_residual_error')
    print(n_forest,n_tri,n_hole,n_relabel,format(maxerr,'.3g'),sep=',')


def signal_demo():
    # Balanced pair of conjugate populations. W_0123 = +/- i / 256.
    c = RINGS[0]
    m = mask_for(path(c))
    g = np.eye(4,dtype=complex)
    for i,j in path(c):
        g[i,j] = (.25j if j==0 else .25)
        g[j,i] = g[i,j].conjugate()
    assert np.linalg.eigvalsh(g).min()>0
    assert product(g,c)==1j/256
    for s in SUBSETS:
        x = g[np.ix_(s,s)]
        assert abs(np.linalg.det(x)-np.linalg.det(x.conj()))<1e-12
    print('population_W,conjugate_W,determinant')
    print(product(g,c),product(g.conj(),c),np.linalg.det(g).real,sep=',')
    print('samples_per_slot,independent_pairs,even_features_accuracy,phase_patch_accuracy,full_gram_same_query_accuracy')
    rng = np.random.default_rng(304)
    L = np.linalg.cholesky(g)
    for n in (32,128,512):
        hits = direct = total = 0
        for _ in range(32):
            size = (128,4,n)
            x = (rng.normal(size=size)+1j*rng.normal(size=size))/np.sqrt(2)
            y = L@x
            # Independent constant phase offset per slot, as a nuisance variable.
            y *= np.exp(1j*rng.uniform(-np.pi,np.pi,(128,4,1)))
            y /= np.linalg.norm(y,axis=2,keepdims=True)
            corr = y@y.conj().swapaxes(1,2)
            for h in corr:
                # Negative example is the exact conjugate. Each pair shares noise.
                # All magnitude-only inputs coincide and triangles are unavailable.
                # Their balanced accuracy ceiling is exactly 1/2, by symmetry.
                _, phi, ok = patch(h,m)
                assert ok
                w = product(h,c)
                assert np.sign(w.imag)==np.sign(phi.imag) and w.imag!=0
                hits += int(phi.imag>0)
                direct += int(w.imag>0)
                total += 1
        assert hits==direct
        print(n,total,'0.5',f'{hits/total:.6f}',f'{direct/total:.6f}',sep=',')


if __name__ == '__main__':
    audit_masks()
    signal_demo()
