"""K4 at T_J = 6, the page's hand steps checked.

"The page" below means the working notes behind the paper. K4 is the one six-edge reduction
graph that is not series-parallel. Every check here is of a named
object:
- the number of K4's labellings up to its 24 symmetries, and up to
  those and duality (48), from the symmetries' cycles on the edges,
  and by brute force for two and three labels;
- the nerve's D for one labelling of each of the eleven bundle sets up
  to symmetry, against the page's values by hand;
- one row R at c = 17, all bundles, the triangle 0, 1, 2 at 4, 4, 4
  and the star at 3 at 3, 1, 1: tau by the spanning-tree formula, by
  the matrix-tree theorem on G, by the coloring matrix and on the dual
  configuration; G's twist count; the diagram's components; Dasbach
  and Tsvietkova's count n; the best nerve over the single crossings'
  choices; Adams's bigon-chain (BCB) bound; and the product A of
  Adams's face-centred bipyramid bound;
- the hand route's steps, by arithmetic on size multisets (no row, no
  graph): Adams's weights less pi log k, the multisets of six sizes
  from 1 to 6 with c >= 17 that tau >= 16 sqrt(prod a) leaves to
  neither the nerve bound at D = 10 nor BCB, and the one multiset
  (5, 5, 5, 5, 5, 7) that stands for every multiset with a size of 7
  or more;
- tau at every size 4 for one labelling of each class up to symmetry
  and duality (seven named rows at c = 24, and their duals), and the
  page's lower bounds on tau for the leftover multisets in each class.

No row below c = 17 is evaluated: voldet_twist_six.checked refuses one
before anything is computed. Standard library and this folder's
modules only. Exit 0 when every check holds, R comes out as the page
says (neither the nerve bound nor DT decides it, and both of Adams's
bounds do) and the hand route closes; 1 otherwise, each failure named
on stderr.

multisets() lists the 363 size multisets, size_lines() searches them,
brute_counts() lists every labelling, and report() runs all of it.
A list or a search of a family is long, so each of
the four begins with box_only(), which refuses on macOS. On macOS
the module serves named objects: a nerve, the row R, a class's count
by Burnside's lemma, a named multiset's bounds, class_lines().
"""
# Standard Library
import fractions
import itertools
import math
import os
import sys

# The modules lie beside this file; `python -I` leaves this folder off
# sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import twist_five_nerves as tfn  # noqa: E402
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402
import voldet_twist_six as vt6  # noqa: E402

F = fractions.Fraction
# K4: the triangle 0, 1, 2 counterclockwise, with the vertex 3 inside.
EDGES = ((0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3))
ROT = (((0, 0), (3, 0), (2, 1)), ((1, 0), (4, 0), (0, 1)),
       ((2, 0), (5, 0), (1, 1)), ((3, 1), (4, 1), (5, 1)))
K4 = vlt.H('K4', 4, EDGES, ROT)
OPP = (5, 3, 4, 1, 2, 0)  # each edge's opposite: its dual edge's place
SWAP = {'b': 'p', 'p': 'b'}
# One labelling per bundle set up to symmetry, with the page's D.
LABELLINGS = (
    ('E', 'bbbbbb', 12), ('none', 'pppppp', 12),
    ('K2', 'bppppp', 12), ('K4-e', 'bbbbbp', 12),
    ('2K2', 'bppppb', 10), ('C4', 'pbbbbp', 10),
    ('P3', 'bbpppp', 11), ('paw', 'bbbpbp', 11),
    ('K3', 'bbbppp', 10), ('K13', 'pppbbb', 10), ('P4', 'bbpppb', 10),
)
ROW = ('bbbbbb', (4, 4, 4, 3, 1, 1))
# Labels per edge of a class count: one for a single crossing, and a
# bundle and a path for each larger size class.
SIZE_CLASSES = {
    2: 'a bundle or a path',
    3: 'a single crossing, a bundle or a path',
    7: '1, or 2, 3 or 4+ as a bundle or a path (DT\'s classes)',
    9: '1, or 2, 3, 4 or 5+ as a bundle or a path (BCB\'s classes)',
}
HAND_COUNTS = {2: (11, 7), 3: (66, 38), 7: (5831, 2968), 9: (24651, 12435)}
# Adams, Theorem 3.1 (arXiv 1511.02372v1, page 2, read on a render):
# printed decimals, taken up (weights) or down (the subtracted a).
B8_UP = F(78550, 10**4)  # 7.8549...
B10_UP = F(92376, 10**4)  # 9.2375...
A_DOWN = {1: F(154971, 10**4), 3: F(10087, 10**3), 4: F(102872, 10**4),
          5: F(12110, 10**3)}  # 15.4972, 10.088, 10.2873, 12.111
B8_DOWN, B10_DOWN = F(78549, 10**4), F(92375, 10**4)
# The hand route. Sizes from 1 to 6 are listed; TAIL stands for every
# multiset with a size of 7 or more.
SIZES = range(1, 7)
TAIL = (5, 5, 5, 5, 5, 7)
LEFTOVER = (
    (1, 4, 4, 4, 4, 4), (2, 3, 4, 4, 4, 4), (2, 4, 4, 4, 4, 4),
    (3, 3, 3, 4, 4, 4), (3, 3, 4, 4, 4, 4), (3, 4, 4, 4, 4, 4),
    (4, 4, 4, 4, 4, 4),
)
CONVEX = (1, 4, 4, 4, 4, 4)  # tau >= 8 * 4^2 + 8 * 4^3 = 640
# One labelling per class up to symmetry and duality, with the page's
# tau at every size 4.
TAU4 = (
    ('E', 'bbbbbb', 1024), ('K2', 'bppppp', 2176),
    ('2K2', 'bppppb', 4624), ('P3', 'bbpppp', 3724),
    ('K3', 'bbbppp', 2401), ('K13', 'pppbbb', 5776),
    ('P4', 'bbpppb', 6001),
)


def box_only(name, platform=None):
    """Refuse a step that lists or searches a family on macOS. A test passes the platform
    rather than patch sys."""
    if (sys.platform if platform is None else platform) == 'darwin':
        raise RuntimeError('Linux only: %s' % name)


def edge_perm(sigma):
    """The permutation of K4's edges a vertex permutation induces."""
    index = {frozenset(e): i for i, e in enumerate(EDGES)}
    return tuple(index[frozenset((sigma[u], sigma[v]))] for u, v in EDGES)


def symmetries():
    """(perm, dual) for K4's 48 symmetries of labellings: S4 on the
    edges, and each composed with duality (an edge to its opposite,
    bundle and path swapped)."""
    out = []
    for sigma in itertools.permutations(range(4)):
        p = edge_perm(sigma)
        out += [(p, False), (tuple(p[OPP[e]] for e in range(6)), True)]
    return out


def cycles(perm):
    seen, out = set(), []
    for start in range(len(perm)):
        size, e = 0, start
        while e not in seen:
            seen.add(e)
            e, size = perm[e], size + 1
        if size:
            out.append(size)
    return out


def class_counts(k):
    """(orbits under S4, orbits under S4 and duality) of labellings with
    k labels, by Burnside's lemma. Duality swaps a bundle label and a
    path label and fixes the single crossing's, so a dual symmetry fixes
    a labelling only if each odd cycle carries a self-dual label."""
    fixed_self = k % 2
    plain = dual = 0
    for perm, is_dual in symmetries():
        n = 1
        for size in cycles(perm):
            n *= k if not is_dual or size % 2 == 0 else fixed_self
        dual += n
        plain += 0 if is_dual else n
    return plain // 24, dual // 48


def brute_counts(k):
    """class_counts by listing every labelling (k = 2 or 3 only)."""
    box_only('brute_counts')
    labels = ('b', 'p') if k == 2 else ('1', 'b', 'p')
    flip = {'1': '1', 'b': 'p', 'p': 'b'}
    plain, dual = set(), set()
    for x in itertools.product(labels, repeat=6):
        images = []
        for perm, is_dual in symmetries():
            y = [None] * 6
            for e in range(6):
                y[perm[e]] = flip[x[e]] if is_dual else x[e]
            images.append((tuple(y), is_dual))
        plain.add(min(y for y, d in images if not d))
        dual.add(min(y for y, _ in images))
    return len(plain), len(dual)


def dual_of(s, a):
    """The dual configuration on K4: each edge's label swapped, at its
    opposite edge."""
    s2, a2 = [None] * 6, [None] * 6
    for e in range(6):
        s2[OPP[e]], a2[OPP[e]] = SWAP[s[e]], a[e]
    return ''.join(s2), tuple(a2)


def nerve_d(s):
    """(D, sorted degrees) of K4's nerve with diagonals s."""
    return vt6.sphere_d(tfn.nerve(K4, s))


def dt_count(a):
    """Dasbach and Tsvietkova's n: 10 g4 + 8 t3 + 6 t2 + 4 t1 - a."""
    t1, t2, t3 = (sum(1 for k in a if k == i) for i in (1, 2, 3))
    g4 = sum(1 for k in a if k >= 4)
    return 10 * g4 + 8 * t3 + 6 * t2 + 4 * t1 - (
        10 if g4 else 7 if t3 else 6)


def bcb_upper(a, catalan):
    """Adams's Theorem 3.1 at sizes a, its upper end."""
    lo, hi = vt5.v3_bounds()
    # catalan is a 70-digit Decimal; 10^-30 covers its error.
    v_oct = 4 * (F(str(catalan)) + F(1, 10**30))
    weight = {1: v_oct, 2: 6 * hi, 3: B8_UP, 4: B10_UP}
    top = max(a)
    cut = 11 * lo if top == 2 else A_DOWN[min(top, 5)]
    return sum(weight.get(k, 10 * hi) for k in a) - cut


def face_degrees(g):
    """The diagram's faces of three or more edges: G's vertices of
    degree 3 or more and G's faces of length 3 or more, sorted."""
    out = [len(darts) for darts in g.rot if len(darts) >= 3]
    out += [len(face) for face in vlt.faces(g) if len(face) >= 3]
    return sorted(out)


def face_product(degrees):
    """A: the product of d/2 over every face but the two largest."""
    out = F(1)
    for d in degrees[:-2]:
        out *= F(d, 2)
    return out


def weight_bounds(k, catalan):
    """(lower, upper) of BCB's weight of a twist of k crossings."""
    lo, hi = vt5.v3_bounds()
    cat = F(str(catalan))
    bounds = {
        1: (4 * (cat - F(1, 10**30)), 4 * (cat + F(1, 10**30))),
        2: (6 * lo, 6 * hi),
        3: (B8_DOWN, B8_UP),
        4: (B10_DOWN, B10_UP),
    }
    return bounds.get(k, (10 * lo, 10 * hi))


def excess(k, catalan):
    """(lower, upper) of d(k): BCB's weight of a twist of k crossings,
    less pi log k, less (pi log 256)/6."""
    w_lo, w_hi = weight_bounds(k, catalan)
    l_lo, l_hi = vt5.rhs_bounds(k)
    c_lo, c_hi = vt5.rhs_bounds(256)
    return w_lo - l_hi / 2 - c_hi / 12, w_hi - l_lo / 2 - c_lo / 12


def cut_down(top):
    """BCB's subtracted constant a, taken down, for a largest twist of
    top crossings."""
    return 11 * vt5.v3_bounds()[0] if top == 2 else A_DOWN[min(top, 5)]


def amgm_cell(m):
    """The lower end of 2 pi log(16 sqrt(prod m)) = pi log(256 prod m)."""
    return vt5.rhs_bounds(256 * math.prod(m))[0] / 2


def hand_route(m, catalan, b10):
    """(nerve, BCB) for sizes m with tau >= 16 sqrt(prod m): whether
    that bound passes the nerve bound's B at D = 10, and BCB."""
    return (256 * math.prod(m) > b10 * b10,
            bcb_upper(m, catalan) < amgm_cell(m))


def dt_route(m):
    """The variant with Dasbach and Tsvietkova's bound in BCB's place."""
    return float(vt5.bound_cell(dt_count(m))) < amgm_cell(m)


def multisets():
    """The multisets of six sizes from 1 to 6 with c >= 17."""
    box_only('multisets')
    return [m for m in itertools.combinations_with_replacement(SIZES, 6)
            if sum(m) >= vt6.CMIN]


def least_tau(m, tau4, uniform):
    """The page's least tau for a row with sizes m in a class whose tau
    at every size 4 is tau4: 16 sqrt(prod m) for E and none (uniform),
    prod(m / 4) tau4 for the others, and at CONVEX 640 in every class."""
    if uniform:
        n = 256 * math.prod(m)
        r = math.isqrt(n)
        out = r if r * r == n else r + 1
    else:
        q = F(math.prod(m), 4**6) * tau4
        out = q.numerator // q.denominator + (q.denominator != 1)
    return max(out, 640) if m == CONVEX else out


def row_report(s, a, catalan, pi, ctx):
    """(lines, decided) for one row at c >= 17; decided maps each bound
    to whether it decides the row."""
    vt6.checked(a)
    g, pd, comps, tau, checks = vlt.checks_of(K4, s, a)
    s2, a2 = dual_of(s, a)
    dual_tau = vlt.kirchhoff(vlt.substitute(K4, s2, a2))
    n = dt_count(a)
    ones = tuple(e for e in range(6) if a[e] == 1)
    d, deg, diag = vt6.best_nerve(K4, s, ones)
    b = vt6.threshold(vt6.T, d, catalan, pi, ctx)[0]
    bcb = bcb_upper(a, catalan)
    rhs_lo = vt5.rhs_bounds(tau)[0]
    degrees = face_degrees(g)
    product = face_product(degrees)
    decided = {
        'nerve': tau > b,
        'DT': vt6.dt_decides(n, tau),
        'BCB': bcb < rhs_lo,
        'faces': product <= tau,
    }
    lines = [
        'row %s %s: c = %d, tau %d; checks %s' % (
            s, a, sum(a), tau, ' '.join(
                k for k, ok in sorted(checks.items()) if ok)),
        '  failed checks: %s' % (
            ' '.join(k for k, ok in sorted(checks.items()) if not ok) or
            'none'),
        '  dual %s %s: tau %d; twist regions %d; components %d' % (
            s2, a2, dual_tau, vlt.twist_regions(g), comps),
        '  2 pi log tau >= %s' % vt5.rhs_cell(tau),
        '  nerve: best diagonals %s, degrees %s, D = %d, B = %d: %s' % (
            diag, ''.join(map(str, deg)), d, b, decided['nerve']),
        '  DT: n = %d, n v3 <= %s: %s' % (
            n, vt5.bound_cell(n), decided['DT']),
        '  BCB: upper end %s: %s' % (vt5.up(bcb), decided['BCB']),
        '  faces %s: A = %s = %s: %s' % (
            degrees, product, vt5.up(product), decided['faces']),
    ]
    good = (all(checks.values()) and dual_tau == tau and comps == 1 and
            vlt.twist_regions(g) == 6)
    return lines, decided, good


def size_lines(catalan, b10, failures):
    """The hand route's arithmetic on size multisets: no row, no tau."""
    box_only('size_lines')
    lines = []
    five = excess(5, catalan)
    for k in range(1, 8):
        lo, hi = excess(k, catalan)
        lines.append('d(%d) in [%.5f, %.5f]' % (k, lo, hi))
        if k != 5 and not hi < five[0]:
            failures.append('d(%d) is not below d(5)' % k)
    lines.append('cuts, taken down, for a largest twist of 1 to 5+: %s' %
                 ', '.join('%.5f' % cut_down(k) for k in range(1, 6)))
    sets = multisets()
    routes = [hand_route(m, catalan, b10) for m in sets]
    left = [m for m, r in zip(sets, routes) if not any(r)]
    lines.append(
        'multisets of six sizes from 1 to 6 with c >= 17: %d; with tau >= '
        '16 sqrt(prod a), the nerve bound alone %d, BCB alone %d, both %d, '
        'neither %d' %
        (len(sets), sum(1 for r in routes if r[0] and not r[1]),
         sum(1 for r in routes if r[1] and not r[0]),
         sum(1 for r in routes if all(r)), len(left)))
    lines.append('  left: %s' % ' '.join(''.join(map(str, m)) for m in left))
    if tuple(left) != LEFTOVER:
        failures.append('the leftover multisets are not the page\'s')
    tail = hand_route(TAIL, catalan, b10)[1]
    lines.append('%s, for every multiset with a size of 7 or more: BCB '
                 '%s' % (''.join(map(str, TAIL)), tail))
    if not tail:
        failures.append('the tail multiset is not decided by BCB')
    dt_left = [m for m in sets if not hand_route(m, catalan, b10)[0] and
               not dt_route(m)]
    lines.append('variant, DT in place of BCB: the route leaves R\'s '
                 'sizes: %s' % (tuple(sorted(ROW[1])) in dt_left))
    if not dt_left or tuple(sorted(ROW[1])) not in dt_left:
        failures.append('the DT variant does not leave R\'s sizes')
    return lines


def class_lines(catalan, pi, ctx, failures):
    """tau at every size 4 by class, and the leftover multisets."""
    lines, classes = [], []
    for name, s, hand in TAU4:
        a = vt6.checked((4, ) * 6)
        tau = vlt.tau(K4, s, a)
        s2, a2 = dual_of(s, a)
        d = nerve_d(s)[0]
        b = vt6.threshold(vt6.T, d, catalan, pi, ctx)[0]
        lines.append('class %s %s at every size 4: tau %d, dual %d; D = %d, '
                     'B = %d' % (name, s, tau, vlt.tau(K4, s2, a2), d, b))
        if tau != hand or vlt.tau(K4, s2, a2) != tau:
            failures.append('class %s: tau %d, page %d' % (name, tau, hand))
        classes.append((name, tau, b))
    closed = True
    for m in LEFTOVER:
        cells = []
        for name, tau4, b in classes:
            least = least_tau(m, tau4, name == 'E')
            bcb, rhs = bcb_upper(m, catalan), vt5.rhs_bounds(least)[0]
            by = ('nerve' if least > b else 'BCB %.4f < %.4f' %
                  (vt5.up(bcb), rhs) if bcb < rhs else 'neither')
            cells.append('%s %d %s' % (name, least, by))
            if by == 'neither':
                closed = False
                failures.append('%s in class %s: neither' % (m, name))
        lines.append('left %s: %s' % (''.join(map(str, m)),
                                      '; '.join(cells)))
    return lines, closed


def report():
    """(lines, failures)."""
    box_only('report')
    ctx = tfn.init_context()
    pi = tfn.pi_of(ctx)
    catalan = tfn.catalan_ramanujan(ctx)
    failures, lines = [], []
    for k in sorted(SIZE_CLASSES):
        counts = class_counts(k)
        lines.append('labels %d, %s: up to S4 %d, with duality %d' %
                     (k, SIZE_CLASSES[k], counts[0], counts[1]))
        if k in (2, 3) and brute_counts(k) != counts:
            failures.append('labels %d: brute force differs' % k)
        if counts != HAND_COUNTS[k]:
            failures.append('labels %d: not the page\'s counts' % k)
    for name, s, hand in LABELLINGS:
        d, deg = nerve_d(s)
        d2 = nerve_d(dual_of(s, (1, ) * 6)[0])[0]
        lines.append('nerve %s %s: D = %d, degrees %s, dual D = %d' %
                     (name, s, d, ''.join(map(str, deg)), d2))
        if d != hand or d2 != d:
            failures.append('nerve %s: D %d, dual %d, page %d' %
                            (name, d, d2, hand))
    row, decided, good = row_report(*ROW, catalan, pi, ctx)
    lines += row
    if not good:
        failures.append('row R: a check fails')
    want = {'nerve': False, 'DT': False, 'BCB': True, 'faces': True}
    if decided != want:
        failures.append('row R: decided %s, page %s' % (decided, want))
    lines.append('R: the nerve bound and DT leave it, Adams\'s two bounds '
                 'decide it: %s' % (decided == want))
    b10 = vt6.threshold(vt6.T, 10, catalan, pi, ctx)[0]
    lines += size_lines(catalan, b10, failures)
    more, closed = class_lines(catalan, pi, ctx, failures)
    lines += more
    lines.append('every K4 row at c >= 17: the nerve bound or BCB decides '
                 'it: %s' % (closed and not failures))
    return lines, failures


def main():
    lines, failures = report()
    print('\n'.join(lines))
    for failure in failures:
        print('FAIL: ' + failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
