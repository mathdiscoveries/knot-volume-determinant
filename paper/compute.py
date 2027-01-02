"""Hermetic exact computation for `knot-volume-determinant`.

Every number below is derived from first principles with the standard
library only:

1. Tutte's rooted nonseparable planar map counts R(2..8) from the closed
   factorial formula 2(3E - 3)! / (E! (2E - 1)!).
2. pi, Catalan's constant G = 2 Lambda(pi/4), v_3 = 3 Lambda(pi/3), v_8 = 4G,
   exp(G/pi) and exp(v_3/pi) in a 70-digit context. G is compared by its
   Ramanujan and Lobachevsky series and v_3 by two evaluations of the
   Lobachevsky series, each to within 1e-60. Then all 25 nerve thresholds
   B_t(D) = floor(exp((6t - 2 - D) G / pi)) for t in {5, 6, 7, 8} with
   their distances to the nearest integer.
3. The worked 7-bond and 8-bond configurations: spanning-tree determinant,
   nerve degree sum D_max, Adams's conservative bigon-chain bound (BCB),
   the nerve bound and 2 pi log tau.
4. The residual witness maps E7.21 and E8.76 from their planar rotation
   systems: faces, Euler relation, spanning trees, determinants, nerve
   D_max, and the reflection involution sigma of E8.76.
5. Burton's Theorem 5.1 thresholds at t = 7 and t = 8, with gamma the
   positive root of gamma^5 = (gamma + 1)^2 found by bisection; the
   determinant estimate det > 2 gamma^(t-1) + 2 (c - t) gamma^((t-3)/2)
   at t = 7 and t = 8, checked over every twist-reduced part of the class
   maps in certs/t8-vt8.out, and the crossing thresholds it gives with the
   volume bound of Lackenby, Agol and Thurston. The same expression fails
   at t = 2 for the figure-eight knot, which is checked too.
6. Six negative-mutation controls, each of which must be caught.

The externally reported terminal t = 8 expansion tallies and SnapPy volume
enclosures are not recomputed here; the manuscript binds them to their Lean 4
arithmetic checks instead.
"""

# Standard Library
import decimal
from decimal import Decimal
from fractions import Fraction
import gzip
import itertools
import math
from pathlib import Path
import sys

# Ensure isolated runs (`python3 -I compute.py`) can import sibling ouropen_emit.
_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

# First Party
from ouropen_emit import Emitter

PREC = 70
D = Decimal


# --- Exact combinatorics ----------------------------------------------------


def tutte_rooted(edges):
    """Tutte (1963): rooted nonseparable planar maps with E >= 2 edges."""
    num = 2 * math.factorial(3 * edges - 3)
    den = math.factorial(edges) * math.factorial(2 * edges - 1)
    if num % den:
        raise ValueError('Tutte quotient is not an integer')
    return num // den


def spanning_trees(n_verts, edges):
    """All spanning trees of a multigraph, as tuples of edge indices."""
    out = []
    for comb in itertools.combinations(range(len(edges)), n_verts - 1):
        parent = list(range(n_verts))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        ok = True
        for idx in comb:
            ru, rv = find(edges[idx][0]), find(edges[idx][1])
            if ru == rv:
                ok = False
                break
            parent[ru] = rv
        if ok:
            out.append(comb)
    return out


def tree_terms(n_verts, edges, labels, sizes):
    """Per-tree products prod_{e in A(T)} a_e of the weighted tree sum."""
    terms = []
    for tree in spanning_trees(n_verts, edges):
        inside = set(tree)
        prod = 1
        for idx, (lab, size) in enumerate(zip(labels, sizes)):
            if (lab == 'b') == (idx in inside):
                prod *= size
        terms.append(prod)
    return terms


def weighted_tau(n_verts, edges, labels, sizes):
    """tau(a): bundles count when in T, paths count when outside T."""
    return sum(tree_terms(n_verts, edges, labels, sizes))


def bond_map(t):
    """Rotation system of the t-bond: two vertices, t parallel edges."""
    edges = tuple((0, 1) for _ in range(t))
    rot = (
        tuple((e, 0) for e in range(t)),
        tuple((e, 1) for e in reversed(range(t))),
    )
    return edges, rot


def trace_faces(rot):
    """Facial walks of a rotation system; dart (e, s) leaves edge e's end s."""
    nxt = {}
    for cyc in rot:
        for i, dart in enumerate(cyc):
            nxt[dart] = cyc[(i + 1) % len(cyc)]
    seen = set()
    faces = []
    for start in sorted(nxt):
        if start in seen:
            continue
        walk = []
        cur = start
        while cur not in seen:
            seen.add(cur)
            walk.append(cur)
            cur = nxt[(cur[0], 1 - cur[1])]
        faces.append(walk)
    return faces


def nerve_dmax(edges, rot, labels):
    """D_max of the nerve triangulation N of a part with S_1 empty.

    The vertices of N are the vertices and faces of H.  Corners join a
    vertex to each incident face; each bundle edge adds the H-edge and each
    path edge adds the dual edge between its two incident faces.
    """
    faces = trace_faces(rot)
    n_verts = len(rot)
    face_of_dart = {}
    for fi, walk in enumerate(faces):
        for dart in walk:
            face_of_dart[dart] = n_verts + fi
    nerve = set()
    for fi, walk in enumerate(faces):
        for e, side in walk:
            vert = edges[e][side]
            nerve.add(frozenset((vert, n_verts + fi)))
    for e, (u, v) in enumerate(edges):
        if labels[e] == 'b':
            pair = frozenset((u, v))
        else:
            pair = frozenset((face_of_dart[(e, 0)], face_of_dart[(e, 1)]))
        if len(pair) != 2 or pair in nerve:
            raise ValueError('nerve is not a simple triangulation')
        nerve.add(pair)
    deg = {}
    for pair in nerve:
        for node in pair:
            deg[node] = deg.get(node, 0) + 1
    n_nodes = n_verts + len(faces)
    if len(nerve) != 3 * n_nodes - 6:
        raise ValueError('nerve edge count is not 3V - 6')
    return max(sum(deg[x] for x in pair) for pair in nerve)


def reflection_edge_map(edges, rot, vmap):
    """Edge map of vmap if it reverses every vertex rotation, else None.

    The graph must be simple, since edges are looked up by their end
    vertices, and have no isolated vertex.
    """
    lookup = {}
    for idx, (u, v) in enumerate(edges):
        lookup[(u, v)] = (idx, 0)
        lookup[(v, u)] = (idx, 1)
    dart_img = {}
    edge_img = {}
    for idx, (u, v) in enumerate(edges):
        image = lookup.get((vmap[u], vmap[v]))
        if image is None:
            return None
        edge_img[idx] = image[0]
        dart_img[(idx, 0)] = image
        dart_img[(idx, 1)] = (image[0], 1 - image[1])
    if len(set(edge_img.values())) != len(edges):
        return None
    for u, cyc in enumerate(rot):
        mapped = [dart_img[d] for d in cyc]
        target = list(reversed(rot[vmap[u]]))
        if not any(
            mapped == target[k:] + target[:k] for k in range(len(target))
        ):
            return None
    return edge_img


# --- The determinant estimate at seven and eight twist regions --------------


def read_class_maps(path):
    """Class maps of the archived sweep: {name: (edges, rot)}.

    `certs/t8-vt8.out` lists one map per class up to duality and mirror
    image, with a line `edges u-v ...` and a line `rotation e+ e- | ...`
    (one cyclic order of darts per vertex; `e+` leaves the first end of
    edge e).
    """
    maps = {}
    lines = Path(path).read_text(encoding='utf-8').splitlines()
    for i, line in enumerate(lines):
        if not (line.startswith('E') and ': vertex degrees' in line):
            continue
        edges = tuple(
            tuple(int(x) for x in word.split('-'))
            for word in lines[i + 1].split()[1:])
        rot = tuple(
            tuple((int(word[:-1]), 0 if word[-1] == '+' else 1)
                  for word in cyc.split())
            for cyc in lines[i + 2].split(None, 1)[1].split('|'))
        maps[line.split(':', 1)[0]] = (edges, rot)
    return maps


def rooted_code(sigma, root):
    """Code of a rooted map: darts renumbered in order of first visit."""
    num = {root: 0}
    order = [root]
    for dart in order:
        for nxt in (sigma[dart], dart ^ 1):
            if nxt not in num:
                num[nxt] = len(order)
                order.append(nxt)
    return tuple((num[sigma[d]], num[d ^ 1]) for d in order)


def class_rooted_codes(edges, rot):
    """Rooted codes of a map, its dual, and the mirror images of both."""
    sigma = [0] * (2 * len(edges))
    for cyc in rot:
        darts = [2 * e + end for e, end in cyc]
        for k, dart in enumerate(darts):
            sigma[dart] = darts[(k + 1) % len(darts)]
    dual = [sigma[d ^ 1] for d in range(len(sigma))]
    out = set()
    for perm in (sigma, dual):
        inverse = [0] * len(perm)
        for dart, image in enumerate(perm):
            inverse[image] = dart
        for variant in (perm, inverse):
            out |= {rooted_code(variant, r) for r in range(len(perm))}
    return out


def twist_reduced_parts(edges, rot):
    """Twist-reduced parts of a plane map, as (bundle mask, singles mask).

    A part is twist-reduced when no two bundle-or-single edges have the
    same two ends and no two path-or-single edges lie beside the same two
    faces. Singles are labelled bundle.
    """
    t = len(edges)
    face = {}
    for idx, walk in enumerate(trace_faces(rot)):
        for dart in walk:
            face[dart] = idx
    ends = [frozenset(pair) for pair in edges]
    sides = [frozenset((face[(e, 0)], face[(e, 1)])) for e in range(t)]
    pairs = list(itertools.combinations(range(t), 2))
    same_ends = [1 << e | 1 << f for e, f in pairs if ends[e] == ends[f]]
    same_sides = [1 << e | 1 << f for e, f in pairs if sides[e] == sides[f]]
    full = (1 << t) - 1
    out = []
    for bundles in range(1 << t):
        if any(m & bundles == m for m in same_ends):
            continue
        ones = bundles
        while True:
            can_path = (full ^ bundles) | ones
            if not any(m & can_path == m for m in same_sides):
                out.append((bundles, ones))
            if ones == 0:
                break
            ones = (ones - 1) & bundles
    return out


def least_gap_and_rise(n_verts, edges, parts, step):
    """Over the parts, at a0 (1 on singles, 2 on free edges): the least
    tau(a0) - step * |F| and the least tau(a0 + e_f) - tau(a0), f free."""
    t = len(edges)
    full = (1 << t) - 1
    tree_masks = [
        sum(1 << e for e in tree) for tree in spanning_trees(n_verts, edges)]
    gap = rise = None
    for bundles, ones in parts:
        free = full ^ ones
        tau0 = 0
        rises = [0] * t
        for tm in tree_masks:
            # bundles inside the tree, paths outside it; singles weigh 1
            active = ((tm & bundles) | ((full ^ tm) & (full ^ bundles))) & free
            term = 1 << bin(active).count('1')
            tau0 += term
            for e in range(t):
                if active >> e & 1:
                    rises[e] += term // 2
        here = tau0 - step * bin(free).count('1')
        gap = here if gap is None else min(gap, here)
        for e in range(t):
            if free >> e & 1:
                rise = rises[e] if rise is None else min(rise, rises[e])
    return gap, rise


# --- High-precision constants -----------------------------------------------


def atan_inv(m):
    """arctan(1/m) by its Taylor series in the current decimal context."""
    term = D(1) / m
    total = term
    k = 1
    m2 = m * m
    while True:
        term = -term / m2
        add = term / (2 * k + 1)
        if add == 0:
            return total
        total += add
        k += 1


def machin_pi():
    return 16 * atan_inv(5) - 4 * atan_inv(239)


def bernoulli_even(count):
    """|B_2|, |B_4|, ... |B_{2 count}| by the Akiyama-Tanigawa algorithm."""
    work = [Fraction(0)] * (2 * count + 1)
    out = []
    for m in range(2 * count + 1):
        work[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            work[j - 1] = j * (work[j - 1] - work[j])
        if m >= 2 and m % 2 == 0:
            out.append(abs(work[0]))
    return out


def lobachevsky(theta, bern):
    """Lambda(theta) = theta(1 - log 2theta) + sum |B_2n|(2theta)^(2n+1)/..."""
    two = 2 * theta
    lam = theta * (1 - two.ln())
    fact = 1
    power = two
    for n, b in enumerate(bern, start=1):
        fact *= (2 * n) * (2 * n + 1)
        power *= two * two
        lam += D(b.numerator) / D(b.denominator) * power / (4 * n * fact)
    return lam


def catalan_ramanujan(pi):
    """G = (pi/8) log(2 + sqrt 3) + (3/8) sum 1/((2n+1)^2 C(2n, n))."""
    total = D(0)
    binom = 1
    n = 0
    tiny = D(10) ** (-(PREC + 5))
    while True:
        term = D(1) / (D(binom) * (2 * n + 1) ** 2)
        if term < tiny:
            break
        total += term
        n += 1
        binom = binom * (2 * n) * (2 * n - 1) // (n * n)
    return pi / 8 * (2 + D(3).sqrt()).ln() + D(3) / 8 * total


def bisect_root(f, lo, hi, steps=230):
    """Approximate root of a continuous f by `steps` bisections of [lo, hi].

    It needs f(lo) < 0 < f(hi).
    """
    if not (f(lo) < 0 < f(hi)):
        raise ValueError('no sign change on the bracket')
    for _ in range(steps):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# --- Adams's bigon-chain bound (conservative digits) ------------------------


def bcb_conservative(sizes, v3, v8):
    """Adams Thm 3.1 with weights rounded up and cuts rounded down."""
    weight = {1: v8, 2: 6 * v3, 3: D('7.855'), 4: D('9.2376')}
    cut = {1: D('15.4971'), 2: 11 * v3, 3: D('10.087'), 4: D('10.2872')}
    top = max(sizes)
    total = sum(weight.get(k, 10 * v3) for k in sizes)
    return total - cut.get(top, D('12.110'))


# --- Formatting helpers -----------------------------------------------------


def grouped(n):
    """Integer with TeX thousands separators, matching the pinned text."""
    text = f'{n:,}'
    return text.replace(',', '{,}')


def fixed(x, places):
    """Decimal rounded half-even to `places` decimals."""
    return x.quantize(D(1).scaleb(-places))


def floor_to(x, places):
    """Decimal rounded toward -infinity (floor) to `places` decimals."""
    return x.quantize(D(1).scaleb(-places), rounding=decimal.ROUND_FLOOR)


def ceil_to(x, places):
    """Decimal rounded outward toward +infinity to `places` decimals."""
    return x.quantize(D(1).scaleb(-places), rounding=decimal.ROUND_CEILING)


def main():
    e = Emitter()
    ctx = decimal.getcontext()
    ctx.prec = PREC

    # 1. Tutte counts ---------------------------------------------------------
    print('== Tutte rooted nonseparable planar map counts ==')
    tutte = {n: tutte_rooted(n) for n in range(2, 9)}
    for n, val in tutte.items():
        print(f'  R({n}) = {val}')
        e.emit(f'tutte_r{n}', val, tex=grouped(val),
               note=f'Tutte rooted nonseparable planar maps with {n} edges')
    e.check('tutte_integral_e2_to_40',
            all(tutte_rooted(n) > 0 for n in range(2, 41)),
            'E!(2E-1)! divides 2(3E-3)! for 2 <= E <= 40')

    # 2. Constants ------------------------------------------------------------
    print('== Constants (70-digit context) ==')
    pi = machin_pi()
    bern = bernoulli_even(60)
    cat_g = catalan_ramanujan(pi)
    cat_g_lob = 2 * lobachevsky(pi / 4, bern)
    v3 = 3 * lobachevsky(pi / 3, bern)
    v3_alt = 2 * lobachevsky(pi / 6, bern)
    v8 = 4 * cat_g
    tol = D(10) ** -60
    e.check('catalan_two_routes', abs(cat_g - cat_g_lob) < tol,
            'Ramanujan series G = 2 Lambda(pi/4)')
    e.check('v3_two_routes', abs(v3 - v3_alt) < tol,
            '3 Lambda(pi/3) = 2 Lambda(pi/6)')
    exp_g = (cat_g / pi).exp()
    exp_v3 = (v3 / pi).exp()
    print(f'  G      = {fixed(cat_g, 60)}')
    print(f'  v3     = {fixed(v3, 60)}')
    print(f'  v8     = {fixed(v8, 60)}')
    print(f'  exp(G/pi)  = {fixed(exp_g, 30)}')
    print(f'  exp(v3/pi) = {fixed(exp_v3, 30)}')
    e.emit('catalan_g', fixed(cat_g, 9), note='Catalan constant G (9 dp)')
    e.emit('v3', fixed(v3, 7), note='Regular ideal tetrahedron v_3 (7 dp)')
    e.emit('v8', fixed(v8, 5), note='Regular ideal octahedron v_8 = 4G')
    e.emit('w2', fixed(6 * v3, 5), note='Adams weight w(2) = 6 v_3')
    e.emit('w5', fixed(10 * v3, 5), note='Adams weight w(k >= 5) = 10 v_3')
    e.emit('alpha2', fixed(11 * v3, 5), note='Adams cut alpha(2) = 11 v_3')

    # Nerve thresholds B_t(D) for the 25 tabulated (t, D) pairs.
    print('== Nerve thresholds B_t(D) = floor(exp((6t-2-D)G/pi)) ==')
    d_ranges = {5: range(9, 13), 6: range(10, 15), 7: range(10, 17),
                8: range(10, 19)}
    thresholds = {}
    nerve_vol = {}
    min_gap = {}
    for t, d_range in d_ranges.items():
        gaps = []
        for dd in d_range:
            k = 6 * t - 2 - dd
            raw = (k * cat_g / pi).exp()
            b_val = int(raw)
            frac = raw - b_val
            gaps.append(min(frac, 1 - frac))
            thresholds[(t, dd)] = b_val
            nerve_vol[(t, dd)] = 2 * k * cat_g
            print(f'  t={t} D={dd:2d}: 2({6 * t - 2}-D)G <= '
                  f'{ceil_to(nerve_vol[(t, dd)], 6)}  exp = {fixed(raw, 4)}'
                  f'  B = {b_val}')
        min_gap[t] = min(gaps)
    e.check('nerve_table_outward_safe',
            all(ceil_to(nerve_vol[(t, dd)], 6) >= nerve_vol[(t, dd)]
                for t in (7, 8) for dd in d_ranges[t]),
            'every Table 1 nerve upper bound is rounded outward toward +infty')
    n_thresholds = len(thresholds)
    e.emit('n_thresholds', n_thresholds, note='Tabulated nerve thresholds')
    e.check('threshold_shift_identity',
            all(thresholds[(8, dd + 6)] == thresholds[(7, dd)]
                for dd in range(10, 13)),
            'B_8(D + 6) = B_7(D) on the shared range')
    for t in (5, 6):
        for dd in d_ranges[t]:
            val = thresholds[(t, dd)]
            e.emit(f'b{t}_{dd}', val, tex=grouped(val), auxiliary=True,
                   note=f'B_{t}({dd}) (stated inside Proposition 9 only)')
    for t in (7, 8):
        margin = floor_to(min_gap[t], 4)
        e.check(f'margin_t{t}', min_gap[t] > margin,
                f'min distance {fixed(min_gap[t], 6)} > {margin}')
        e.emit(f'margin_t{t}', margin,
               note=f'Lower bound on distance to nearest integer, t = {t}')
        print(f'  t={t}: min distance to an integer = '
              f'{fixed(min_gap[t], 6)} > {margin}')
    rows = []
    for dd in range(10, 19):
        if (7, dd) in thresholds:
            left = (f'{ceil_to(nerve_vol[(7, dd)], 6)} & '
                    f'{grouped(thresholds[(7, dd)])}')
        else:
            left = '--- & ---'
        right = (f'{ceil_to(nerve_vol[(8, dd)], 6)} & '
                 f'{grouped(thresholds[(8, dd)])}')
        rows.append(f'{dd} & {left} & {right} \\\\')
    e.emit_table('nerve_table', '\n'.join(rows))

    # 3. Worked bond examples ----------------------------------------------
    print('== Worked 7-bond and 8-bond examples ==')
    worked = {7: (5, 2, 2, 2, 2, 2, 2), 8: (3, 2, 2, 2, 2, 2, 2, 2)}
    for t, sizes in worked.items():
        edges, rot = bond_map(t)
        labels = 'p' * t
        terms = tree_terms(2, edges, labels, sizes)
        tau = sum(terms)
        e.check(f'bond{t}_closed_form',
                tau == sum(math.prod(sizes[j] for j in range(t) if j != i)
                           for i in range(t)),
                'tau = sum_i prod_{j != i} a_j for the all-path t-bond')
        dmax = nerve_dmax(edges, rot, labels)
        e.check(f'bond{t}_dmax', dmax == t + 4, 'D_max = t + 4 on the bond')
        log_rhs = 2 * pi * D(tau).ln()
        bcb = bcb_conservative(sizes, v3, v8)
        nerve = nerve_vol[(t, dmax)]
        b_thr = thresholds[(t, dmax)]
        e.check(f'bond{t}_bcb_decides', bcb < log_rhs < nerve,
                'BCB < 2 pi log tau < nerve bound')
        e.check(f'bond{t}_nerve_threshold_fails', tau <= b_thr,
                'nerve threshold alone does not decide')
        big, small = max(terms), min(terms)
        e.emit(f'bond{t}_c', sum(sizes), note=f'{t}-bond crossing number')
        e.emit(f'bond{t}_tau', tau, tex=grouped(tau),
               note=f'{t}-bond weighted spanning-tree determinant')
        e.emit(f'bond{t}_term_lone', small,
               note=f'{t}-bond tree term omitting the large edge')
        e.emit(f'bond{t}_term_other', big,
               note=f'{t}-bond tree term of each remaining tree')
        e.emit(f'bond{t}_logtau', fixed(log_rhs, 4),
               note=f'{t}-bond 2 pi log tau')
        e.emit(f'bond{t}_bcb', fixed(bcb, 4),
               note=f'{t}-bond conservative Adams BCB')
        e.emit(f'bond{t}_dmax', dmax, note=f'{t}-bond nerve D_max')
        e.emit(f'bond{t}_nerve', fixed(nerve, 4),
               note=f'{t}-bond nerve bound 2(6t - 2 - D_max)G')
        e.emit(f'b{t}_{dmax}', b_thr, tex=grouped(b_thr),
               note=f'Nerve threshold B_{t}({dmax})')
        print(f'  {t}-bond {sizes}: c = {sum(sizes)}, tau = {tau} '
              f'({tau % 2 and "odd" or "even"}), 2pi log tau = '
              f'{fixed(log_rhs, 6)}, BCB = {fixed(bcb, 6)}, '
              f'D_max = {dmax}, nerve = {fixed(nerve, 6)}, '
              f'B = {b_thr}')
    e.check('bond8_is_link', weighted_tau(
        2, bond_map(8)[0], 'p' * 8, worked[8]) % 2 == 0, 'even tau: link')
    # Exact integer class bound floor((p^p * P)^{1/p}) vs p * floor(P^{1/p})
    # on the worked 7-bond example.
    terms7 = tree_terms(2, bond_map(7)[0], 'p' * 7, worked[7])
    prod7 = math.prod(terms7)
    p7 = len(terms7)
    target7 = (p7 ** p7) * prod7
    lo7, hi7 = 0, p7 * max(terms7) + 1
    while lo7 + 1 < hi7:
        mid7 = (lo7 + hi7) // 2
        if mid7 ** p7 <= target7:
            lo7 = mid7
        else:
            hi7 = mid7
    rlo7, rhi7 = 0, max(terms7) + 1
    while rlo7 + 1 < rhi7:
        rmid7 = (rlo7 + rhi7) // 2
        if rmid7 ** p7 <= prod7:
            rlo7 = rmid7
        else:
            rhi7 = rmid7
    e.check('bond7_class_bound',
            lo7 ** p7 <= target7 < (lo7 + 1) ** p7
            and rlo7 ** p7 <= prod7 < (rlo7 + 1) ** p7
            and p7 * rlo7 < lo7,
            'floor((7^7 * P)^(1/7)) = 982 > 7 * floor(P^(1/7)) = 980')
    e.emit('bond7_class_bound', lo7,
           note='7-bond exact integer class bound floor((p^p P)^(1/p))')
    e.emit('bond7_part4_bound', p7 * rlo7,
           note='7-bond Lemma 4(4) integer bound p * floor(P^(1/p))')

    # 4. Residual witness maps --------------------------------------------
    print('== Residual witness map E7.21 ==')
    e7_edges = ((0, 4), (0, 1), (2, 1), (3, 2), (4, 3), (0, 2), (1, 3))
    e7_rot = (
        ((5, 0), (0, 0), (1, 0)),
        ((1, 1), (6, 0), (2, 1)),
        ((3, 1), (5, 1), (2, 0)),
        ((6, 1), (4, 1), (3, 0)),
        ((0, 1), (4, 0)),
    )
    e7_faces = trace_faces(e7_rot)
    e7_nv, e7_ne, e7_nf = len(e7_rot), len(e7_edges), len(e7_faces)
    e.check('e7_euler', e7_nv - e7_ne + e7_nf == 2, 'V - E + F = 2')
    e.check('e7_degrees',
            sorted(len(r) for r in e7_rot) == [2, 3, 3, 3, 3], 'degrees')
    e.check('e7_faces', sorted(len(f) for f in e7_faces) == [3, 3, 4, 4],
            'face sizes')
    e7_trees = len(spanning_trees(e7_nv, e7_edges))
    tau_plant = weighted_tau(e7_nv, e7_edges, 'ppppbpp',
                             (3, 3, 3, 3, 3, 4, 4))
    tau_tight = weighted_tau(e7_nv, e7_edges, 'ppppbpp',
                             (3, 3, 3, 4, 3, 3, 4))
    tau_link = weighted_tau(e7_nv, e7_edges, 'bbppppp',
                            (2, 1, 4, 4, 4, 4, 4))
    e.check('e7_parity', tau_plant % 2 == 1 and tau_tight % 2 == 1
            and tau_link % 2 == 0, 'two knots and one link')
    e7_dmax = nerve_dmax(e7_edges, e7_rot, 'ppppbpp')
    e7_log = 2 * pi * D(tau_tight).ln()
    e7_nerve = nerve_vol[(7, e7_dmax)]
    e7_bcb = bcb_conservative((3, 3, 3, 4, 3, 3, 4), v3, v8)
    e.check('e7_undecided', e7_log < e7_bcb and e7_log < e7_nerve
            and tau_tight <= thresholds[(7, e7_dmax)],
            'both bounds exceed 2 pi log tau on the tightest knot')
    for key, val in (('e7_v', e7_nv), ('e7_e', e7_ne), ('e7_f', e7_nf),
                     ('e7_trees', e7_trees), ('e7_dmax', e7_dmax)):
        e.emit(key, val, note='E7.21 topology')
    e.emit('e7_tau_plant', tau_plant, tex=grouped(tau_plant),
           note='E7.21 plant knot ppppbpp (3,3,3,3,3,4,4)')
    e.emit('e7_tau_tight', tau_tight, tex=grouped(tau_tight),
           note='E7.21 tightest knot ppppbpp (3,3,3,4,3,3,4)')
    e.emit('e7_tau_link', tau_link, tex=grouped(tau_link),
           note='E7.21 plant link bbppppp (2,1,4,4,4,4,4)')
    e.emit('e7_logtau', fixed(e7_log, 4), note='2 pi log 1845')
    e.emit('e7_nerve', fixed(e7_nerve, 4), note='E7.21 nerve bound 52G')
    e.emit('e7_bcb', fixed(e7_bcb, 4), note='E7.21 tightest-knot BCB')
    b7_e7 = thresholds[(7, e7_dmax)]
    e.emit(f'b7_{e7_dmax}', b7_e7, tex=grouped(b7_e7),
           note='Nerve threshold on E7.21')
    # Enumerate all graph automorphisms of E7.21 and compute exact
    # configuration and odd-determinant orbit counts from t7-decided.tsv.gz.
    e7_edge_idx = {frozenset(uv): i for i, uv in enumerate(e7_edges)}
    e7_auts = []
    for vperm in itertools.permutations(range(e7_nv)):
        eimg = []
        valid = True
        for u, v in e7_edges:
            key = frozenset((vperm[u], vperm[v]))
            if key not in e7_edge_idx:
                valid = False
                break
            eimg.append(e7_edge_idx[key])
        if valid:
            e7_auts.append(tuple(eimg))
    e.check('e7_aut_order', len(e7_auts) == 4,
            'E7.21 has exactly 4 graph automorphisms')
    t7_cert_path = Path(_SCRIPT_DIR) / 'certs' / 't7-decided.tsv.gz'
    t7_rows = []
    t7_footer = None
    with gzip.open(t7_cert_path, 'rt', encoding='utf-8') as fh:
        next(fh)  # header
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith('#complete\t'):
                t7_footer = int(line.split('\t', 1)[1])
                continue
            parts = line.split('\t')
            lab = parts[1]
            sizes = tuple(int(x) for x in parts[4].split(','))
            tau_val = int(parts[6])
            t7_rows.append((lab, sizes, tau_val))
    e.check('e7_cert_row_count',
            len(t7_rows) == 658 and t7_footer == 658
            and sum(1 for _, _, tv in t7_rows if tv % 2 == 1) == 300,
            't7-decided.tsv.gz has 658 rows (300 odd-tau knot rows)')
    e.check('e7_cert_tau_match',
            all(weighted_tau(e7_nv, e7_edges, lab, sz) == tv
                for lab, sz, tv in t7_rows),
            'every t7-decided row matches weighted_tau on E7.21')
    e7_orbits = set()
    e7_odd_orbits = set()
    for lab, sz, tv in t7_rows:
        canon = min(
            (''.join(lab[i] for i in eimg), tuple(sz[i] for i in eimg))
            for eimg in e7_auts
        )
        e7_orbits.add(canon)
        if tv % 2 == 1:
            e7_odd_orbits.add(canon)
    e.check('e7_orbit_counts',
            len(e7_orbits) == 186 and len(e7_odd_orbits) == 76,
            '658 E7.21 rows form 186 config orbits and 76 odd-det orbits')
    e.emit('e7_config_orbits', len(e7_orbits),
           note='E7.21 configuration orbits under its 4 graph automorphisms')
    e.emit('e7_knot_orbits', len(e7_odd_orbits),
           note='E7.21 odd-determinant configuration orbits')
    print(f'  V={e7_nv} E={e7_ne} F={e7_nf}, trees={e7_trees}, '
          f'D_max={e7_dmax}, tau = {tau_plant}, {tau_tight}, {tau_link}, '
          f'orbits = {len(e7_orbits)} ({len(e7_odd_orbits)} odd-det), '
          f'2pi log {tau_tight} = {fixed(e7_log, 6)}, '
          f'nerve = {fixed(e7_nerve, 6)}, BCB = {fixed(e7_bcb, 6)}')

    print('== Residual witness map E8.76 ==')
    e8_edges = ((0, 5), (0, 1), (2, 1), (3, 2), (4, 3), (5, 4), (0, 2),
                (1, 4))
    e8_rot = (
        ((6, 0), (0, 0), (1, 0)),
        ((1, 1), (7, 0), (2, 1)),
        ((3, 1), (6, 1), (2, 0)),
        ((4, 1), (3, 0)),
        ((7, 1), (5, 1), (4, 0)),
        ((0, 1), (5, 0)),
    )
    e8_faces = trace_faces(e8_rot)
    e8_nv, e8_ne, e8_nf = len(e8_rot), len(e8_edges), len(e8_faces)
    e.check('e8_euler', e8_nv - e8_ne + e8_nf == 2, 'V - E + F = 2')
    e.check('e8_degrees',
            sorted(len(r) for r in e8_rot) == [2, 2, 3, 3, 3, 3], 'degrees')
    e.check('e8_faces', sorted(len(f) for f in e8_faces) == [3, 4, 4, 5],
            'face sizes')
    e8_trees = len(spanning_trees(e8_nv, e8_edges))
    sigma = {0: 2, 1: 1, 2: 0, 3: 5, 4: 4, 5: 3}
    edge_img = reflection_edge_map(e8_edges, e8_rot, sigma)
    e.check('e8_sigma_reflection', edge_img is not None,
            'sigma reverses every vertex rotation')
    e.check('e8_sigma_involution',
            all(edge_img[edge_img[i]] == i for i in range(e8_ne)),
            'sigma acts on edges as an involution')
    lab_u = 'ppppbbpp'
    sizes_u = (4, 6, 4, 6, 2, 2, 3, 7)
    sizes_w = tuple(sizes_u[edge_img[i]] for i in range(e8_ne))
    lab_w = ''.join(lab_u[edge_img[i]] for i in range(e8_ne))
    e.check('e8_sigma_labels', lab_w == lab_u, 'sigma preserves ppppbbpp')
    tau_u = weighted_tau(e8_nv, e8_edges, lab_u, sizes_u)
    tau_w = weighted_tau(e8_nv, e8_edges, lab_w, sizes_w)
    e.check('e8_twin_tau', tau_u == tau_w and tau_u % 2 == 1,
            'tau(U) = tau(W), odd')
    e8_dmax = nerve_dmax(e8_edges, e8_rot, lab_u)
    e8_log = 2 * pi * D(tau_u).ln()
    e8_nerve = nerve_vol[(8, e8_dmax)]
    e8_bcb = bcb_conservative(sizes_u, v3, v8)
    e8_gap = e8_nerve - e8_log
    e.check('e8_undecided', e8_log < e8_bcb and 0 < e8_gap
            and tau_u <= thresholds[(8, e8_dmax)],
            'both bounds exceed 2 pi log tau on U')
    for key, val in (('e8_v', e8_nv), ('e8_e', e8_ne), ('e8_f', e8_nf),
                     ('e8_trees', e8_trees), ('e8_dmax', e8_dmax),
                     ('e8_c', sum(sizes_u))):
        e.emit(key, val, note='E8.76 topology and row U')
    e.emit('e8_tau', tau_u, tex=grouped(tau_u), note='tau(U) = tau(W)')
    e.emit('e8_logtau', fixed(e8_log, 4), note='2 pi log 8393')
    e.emit('e8_nerve', fixed(e8_nerve, 4), note='E8.76 nerve bound 62G')
    e.emit('e8_bcb', fixed(e8_bcb, 4), note='E8.76 row U conservative BCB')
    e.emit('e8_gap', floor_to(e8_gap, 4), note='nerve bound minus 2pi log')
    w_text = ','.join(str(x) for x in sizes_w)
    print(f'  V={e8_nv} E={e8_ne} F={e8_nf}, trees={e8_trees}, '
          f'D_max={e8_dmax}, sigma edge map={edge_img}')
    print(f'  U={sizes_u} -> W=({w_text}), tau(U) = tau(W) = {tau_u}, '
          f'2pi log tau = {fixed(e8_log, 6)}, nerve = {fixed(e8_nerve, 6)}, '
          f'gap = {fixed(e8_gap, 6)}, BCB = {fixed(e8_bcb, 6)}')

    # 5. Burton Theorem 5.1 and the thresholds of the estimate + LAT -------
    print('== Burton Theorem 5.1 and estimate + LAT thresholds ==')
    xi = (5 * v3 / pi).exp()
    gamma = bisect_root(lambda g: g ** 5 - (g + 1) ** 2, D(1), D(2))
    e.check('gamma_root', abs(gamma ** 5 - (gamma + 1) ** 2) < tol,
            'bisection residual below 1e-60')
    burton = {}
    ito = {}
    ito_raw = {}
    gamma_sqrt = gamma.sqrt()
    for t in (7, 8):
        raw = t + xi ** (t - 1) - 2 * gamma ** (t - 1)
        burton[t] = int(raw.to_integral_value(rounding=decimal.ROUND_CEILING))
        # det(L) > 2 gamma^(t-1) + 2(c-t) gamma^((t-3)/2), the form of Ito
        # (2023) Theorem 4.3, checked in step 5b for t = 7 and 8 only,
        # combined with Lackenby-Agol-Thurston vol <= 10 v_3 (t - 1).
        denom = 2 * (gamma ** 2 if t == 7 else gamma ** 2 * gamma_sqrt)
        raw_i = t + (xi ** (t - 1) - 2 * gamma ** (t - 1)) / denom
        ito_raw[t] = raw_i
        ito[t] = int(raw_i.to_integral_value(rounding=decimal.ROUND_CEILING))
        print(f'  t={t}: Burton {fixed(raw, 6)} -> c >= {burton[t]}; '
              f'estimate+LAT {fixed(raw_i, 6)} -> c >= {ito[t]}')
    e.check('ito_thresholds',
            D('3986.9740') < ito_raw[7] < D('3986.9756')
            and ito[7] == 3987
            and D('16787.4810') < ito_raw[8] < D('16787.4887')
            and ito[8] == 16788,
            'estimate + LAT thresholds are 3,987 (t=7) and 16,788 (t=8)')
    e.emit('xi', fixed(xi, 7), note='xi = exp(5 v_3 / pi)')
    e.emit('gamma', fixed(gamma, 7), note='positive root of g^5 = (g+1)^2')
    e.emit('burton_t7', burton[7], tex=grouped(burton[7]),
           note='Burton Theorem 5.1 crossing threshold at t = 7')
    e.emit('burton_t8', burton[8], tex=grouped(burton[8]),
           note='Burton Theorem 5.1 crossing threshold at t = 8')
    e.emit('ito_t7', ito[7], tex=grouped(ito[7]),
           note='t = 7 threshold: checked estimate + Lackenby-Agol-Thurston')
    e.emit('ito_t8', ito[8], tex=grouped(ito[8]),
           note='t = 8 threshold: checked estimate + Lackenby-Agol-Thurston')
    print(f'  xi = {fixed(xi, 10)}, gamma = {fixed(gamma, 10)}')

    # 5b. The determinant estimate at t = 7 and 8 ---------------------------
    # For every twist-reduced part and every size vector a (1 on singles,
    # at least 2 on free edges): tau(a) >= gap_t + step * (c - t), because
    # tau is multi-affine with nonnegative coefficients, so no increment in
    # a free size falls below its value at a0. With gap_t > 2 gamma^(t-1)
    # and step > 2 gamma^((t-3)/2) this is the estimate
    # det > 2 gamma^(t-1) + 2 (c - t) gamma^((t-3)/2) at t = 7 and 8.
    print('== Determinant estimate at t = 7 and 8 over all parts ==')
    class_maps = read_class_maps(Path(_SCRIPT_DIR) / 'certs' / 't8-vt8.out')
    step = 5
    est = {}
    for t in (7, 8):
        rooted = set()
        n_parts = 0
        gap = rise = None
        for name in sorted(class_maps):
            m_edges, m_rot = class_maps[name]
            if len(m_edges) != t:
                continue
            m_nv = len(m_rot)
            if m_nv - t + len(trace_faces(m_rot)) != 2:
                raise ValueError(f'{name} is not a plane map')
            rooted |= class_rooted_codes(m_edges, m_rot)
            parts = twist_reduced_parts(m_edges, m_rot)
            n_parts += len(parts)
            g, r = least_gap_and_rise(m_nv, m_edges, parts, step)
            gap = g if gap is None else min(gap, g)
            rise = r if rise is None else min(rise, r)
        est[t] = (len(rooted), n_parts, gap, rise)
        print(f'  t={t}: rooted maps in the classes {len(rooted)}, '
              f'parts {n_parts}, least tau(a0) - {step}|F| = {gap}, '
              f'least increment in a free size = {rise}')
    e.check('estimate_classes_complete',
            est[7][0] == tutte[7] and est[8][0] == tutte[8],
            'the class maps hold R(7) and R(8) distinct rooted maps')
    e.check('estimate_part_counts',
            est[7][1] == 5670 and est[8][1] == 56362,
            '5,670 (t=7) and 56,362 (t=8) twist-reduced parts')
    e.check('estimate_t7',
            est[7][2] == 35 and est[7][3] == 16 and step <= est[7][3]
            and est[7][2] > 2 * gamma ** 6 and step > 2 * gamma ** 2,
            'least gap 35 > 2 gamma^6, increments >= 16, 5 > 2 gamma^2')
    e.check('estimate_t8',
            est[8][2] == 45 and est[8][3] == 21 and step <= est[8][3]
            and est[8][2] > 2 * gamma ** 7
            and step > 2 * gamma ** 2 * gamma_sqrt,
            'least gap 45 > 2 gamma^7, increments >= 21, 5 > 2 gamma^(5/2)')
    # The figure-eight knot: triangle with one side doubled, t = 2, c = 4.
    fig8_det = len(spanning_trees(3, ((0, 1), (0, 1), (1, 2), (0, 2))))
    fig8_bound = 2 * gamma + 2 * (4 - 2) / gamma_sqrt
    e.check('figure_eight_below_printed_bound',
            fig8_det == 5 and fig8_det < fig8_bound,
            'at t = 2, c = 4 the printed general bound exceeds det = 5')
    e.emit('est_step', step, note='slope used in the estimate at t = 7, 8')
    e.emit('est_gap_t7', est[7][2],
           note='least tau(a0) - 5|F| over the 5,670 parts at t = 7')
    e.emit('est_gap_t8', est[8][2],
           note='least tau(a0) - 5|F| over the 56,362 parts at t = 8')
    e.emit('est_rise_t7', est[7][3],
           note='least increment of tau in a free size at a0, t = 7')
    e.emit('est_rise_t8', est[8][3],
           note='least increment of tau in a free size at a0, t = 8')
    e.emit('est_const_t8', ceil_to(2 * gamma ** 7, 2),
           note='2 gamma^7 rounded up')
    e.emit('est_slope_t8', ceil_to(2 * gamma ** 2 * gamma_sqrt, 2),
           note='2 gamma^(5/2) rounded up')
    e.emit('fig8_det', fig8_det, note='determinant of the figure-eight knot')
    e.emit('fig8_bound', fixed(fig8_bound, 4),
           note='2 gamma + 4 gamma^(-1/2) to four decimals')

    # 6. Negative-mutation controls -----------------------------------------
    print('== Negative-mutation controls ==')
    caught = []
    tau7 = weighted_tau(2, bond_map(7)[0], 'p' * 7, worked[7])
    bcb7 = bcb_conservative(worked[7], v3, v8)
    caught.append(('halve 2 pi to pi on the 7-bond',
                   not bcb7 < pi * D(tau7).ln()))
    caught.append(('relabel E7.21 bundle edge as a path',
                   weighted_tau(e7_nv, e7_edges, 'ppppppp',
                                (3, 3, 3, 3, 3, 4, 4)) != tau_plant))
    caught.append(('add one crossing to row U of E8.76',
                   weighted_tau(e8_nv, e8_edges, lab_u,
                                (5, 6, 4, 6, 2, 2, 3, 7)) != tau_u))
    caught.append(('swap only vertices 0 and 2 of E8.76',
                   reflection_edge_map(e8_edges, e8_rot,
                                       {0: 2, 1: 1, 2: 0, 3: 3, 4: 4, 5: 5})
                   is None))
    rounded = {
        key: int((((6 * key[0] - 2 - key[1]) * cat_g / pi).exp())
                 .to_integral_value(rounding=decimal.ROUND_HALF_EVEN))
        for key in thresholds
    }
    caught.append(('round instead of floor in B_t(D)',
                   any(rounded[k] != thresholds[k] for k in thresholds)))
    wrong_gamma = bisect_root(lambda g: g ** 5 - (g + 1), D(1), D(2))
    caught.append(('drop the square in gamma^5 = (gamma + 1)^2',
                   math.ceil(7 + xi ** 6 - 2 * wrong_gamma ** 6) != burton[7]))
    n_caught = sum(1 for _, ok in caught if ok)
    for label, ok in caught:
        print(f'  [{"caught" if ok else "MISSED"}] {label}')
    e.check('mutations_all_caught', n_caught == len(caught),
            f'{n_caught} of {len(caught)} planted faults caught')
    e.emit_ratio('mutations', n_caught, len(caught), sep='/',
                 note='Planted faults caught')
    print(f'  caught {n_caught}/{len(caught)}')

    e.save()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
