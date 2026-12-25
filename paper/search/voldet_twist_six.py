"""The nerve bound and Dasbach and Tsvietkova's
bound at T_J = 6, on the 6-bond.

"The page" below means the working notes behind the paper. With t twist regions the nerve N of a
prime, twist-reduced diagram's fully augmented link is the radial graph
of H with one diagonal for each edge (twist_five_nerves.nerve, which
does not use t = 5): a triangulated sphere with t + 2 vertices and 3t
edges. Step 3's count by Lemma 3.2 of Alexandrov, Bogachev, Egorov and
Vesnin gives vol(S^3 - K) < 2(6t - 2 - D)G, so det > B =
floor(exp((6t - 2 - D)G/pi)) decides Vol-Det. Dasbach and Tsvietkova's
count n is constant on a class of rows, each twist region's size read
as 1, 2, 3 or at least 4 (4 in a class stands for at least 4). tau is
multi-affine in the counts with natural coefficients, so a class's
least tau at c >= 17 lies on the slice c0 = max(17, the class's least
c), at a vertex of it, where one twist of 4 or more takes every
crossing beyond the class's least.

For each part of the 6-bond's two families (pppppp, and bppppp with its
bundle at one crossing or at two or more; two bundles at its 2-cut are
a split family) and each class of the part, the script prints c0, the
least tau there by the spanning-tree formula and again by the
matrix-tree theorem on G, n, and the bound that decides the class. At
each evaluated row it checks G's twist count (6) and that the dual
configuration on the 6-cycle has the same tau, and for each part that
the dual nerve has the same D. tau and n are symmetric in the paths, so
one ordering of each class stands for all of its orderings.

No row below c = 17 is evaluated: checked() refuses one before anything
is computed. Every H here has six edges, so none is one of the six H of
the T_J = 5 pages. Standard library and this folder's modules only.
Exit 0 when every check holds and every class is decided; 1 otherwise,
each failure named on stderr.

report(), part_lines(), nerve_reach() and classes() list every class of
a part or sweep c, and each begins with
box_only(), which refuses on macOS or without the marker KV_BOX=1
that a long run sets. Without it the module serves hand cases only: a
threshold, a nerve, tau at a named row of c >= 17, a class's slice, one
decision.
"""
# Standard Library
import decimal
import itertools
import os
import sys

# The modules lie beside this file; `python -I` leaves this folder off
# sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import twist_five_nerves as tfn  # noqa: E402
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402

T = 6  # twist regions
CMIN = 17  # CKP's computation covers c <= 16
BOND = vlt.init_bond(T)
CYCLE = vlt.init_cycle(T)
FAMILIES = ('pppppp', 'bppppp')
SIZES = (2, 3, 4)  # a twist of 2 or more: 2, 3, or 4 for at least 4
T5_TABLE = {9: 254, 10: 190, 11: 142, 12: 106}
D_RANGE = range(10, 15)  # Step 3 at t = 6: 10 <= D <= 14 (the page)
C_SCAN = 40  # the nerve-alone scan stops here
SWAP = {'b': 'p', 'p': 'b'}

# ------------------------------------------------------------ constants


def threshold(t, d, catalan, pi, ctx):
    """(B, x): x = exp((6t - 2 - D)G/pi) and B = floor(x); at t = 5 the
    count is twist_five_nerves.threshold's 28 - D."""
    with decimal.localcontext(ctx):
        x = ((6 * t - 2 - d) * catalan / pi).exp()
        return int(x), x


def gap(x):
    """x's distance to the nearest integer."""
    return min(x - int(x), int(x) + 1 - x)

# ---------------------------------------------------------------- rows


def checked(a):
    """a, refused before anything is computed when c < 17."""
    if sum(a) < CMIN:
        raise ValueError('c = %d: below %d' % (sum(a), CMIN))
    return a


def box_only(name, platform=None, box=None):
    """Refuse a step that lists a part's classes or sweeps c without the marker:
    on macOS, or without KV_BOX=1.
    twist_five_tau.mac_guard's form; a test passes both rather than
    patch sys."""
    platform = sys.platform if platform is None else platform
    box = os.environ.get('KV_BOX') == '1' if box is None else box
    if platform == 'darwin' or not box:
        raise RuntimeError('Linux only: %s on macOS or without KV_BOX=1 ' % name)


def taus(h, s, a):
    """(tau by H's spanning trees, tau by Kirchhoff on G, G's twist
    count), at c >= 17 only."""
    checked(a)
    g = vlt.substitute(h, s, a)
    return vlt.tau(h, s, a), vlt.kirchhoff(g), vlt.twist_regions(g)


def dual_of(s):
    """The labelling of the dual configuration: a bundle of G is a path
    of G* and a path a bundle, with the same count."""
    return ''.join(SWAP[x] for x in s)


def dual_tau(s, a):
    """tau of the dual configuration on the 6-cycle, by Kirchhoff."""
    checked(a)
    return vlt.kirchhoff(vlt.substitute(CYCLE, dual_of(s), a))

# --------------------------------------------------------------- nerves


def sphere_d(built):
    """(D, sorted degrees) of a triangulated sphere with t + 2 vertices;
    ValueError otherwise."""
    edges, triangles = built
    if len(edges) != 3 * T or len(triangles) != 2 * T:
        raise ValueError('not %d vertices' % (T + 2))
    if not tfn.is_sphere(edges, triangles):
        raise ValueError('not a triangulated sphere')
    deg = tuple(sorted(tfn.degrees(edges).values()))
    return tfn.largest_sum(edges), deg


def best_nerve(h, s, ones):
    """(D, degrees, diag) of the simplicial choice with the largest D,
    the labelling's own choice first among equals, as
    twist_five_nerves.best_nerve does at t = 5; None when none is."""
    out = None
    for diag, built in tfn.choices(h, s, ones):
        if built is not None:
            d, deg = sphere_d(built)
            if out is None or d > out[0]:
                out = d, deg, diag
    return out


def dual_d(diag):
    """D of the dual nerve: the 6-cycle with each diagonal swapped."""
    return sphere_d(tfn.nerve(CYCLE, dual_of(diag)))[0]

# -------------------------------------------------------------- classes


def classes(s, ones):
    """One size tuple for each class of the part: 1 at its single
    crossings; 2, 3 or 4 at its bundle; the paths' classes in sorted
    order."""
    box_only('classes')
    paths = [e for e, kind in enumerate(s) if kind == 'p']
    bundles = [
        e for e, kind in enumerate(s) if kind == 'b' and e not in ones
    ]
    for bs in itertools.product(SIZES, repeat=len(bundles)):
        for ps in itertools.combinations_with_replacement(SIZES, len(paths)):
            out = [1] * len(s)
            for e, x in zip(bundles + paths, bs + ps):
                out[e] = x
            yield tuple(out)


def slice_rows(cls):
    """(c0, rows): c0 = max(17, the class's least c), and the vertices of
    that slice, each giving every crossing beyond the class's least to
    one twist of 4 or more; rows is empty when no row of the class has
    c >= 17."""
    least = sum(cls)
    free = [e for e, x in enumerate(cls) if x == 4]
    if not free:
        return least, [cls] if least >= CMIN else []
    c0 = max(CMIN, least)
    rows = []
    for e in free:
        a = list(cls)
        a[e] += c0 - least
        rows.append(tuple(a))
    return c0, rows


def dt_decides(n, least, factor=1):
    """The plan's exact contract: n v3's upper end below 2 pi log
    least's lower end, divided by factor (2 in the halved variant)."""
    return float(vt5.bound_cell(n)) < float(vt5.rhs_cell(least)) / factor


def cell_of(cls):
    return ','.join('4+' if x == 4 else str(x) for x in cls)

# --------------------------------------------------------------- report


def constant_lines(catalan, pi, ctx, failures):
    """The control at t = 5, its variant, and the thresholds at t = 6."""
    lines = ['G = %s' % str(catalan)[:14]]
    control = all(
        threshold(5, d, catalan, pi, ctx)[0] == b
        for d, b in T5_TABLE.items())
    variant = all(
        threshold(T, d, catalan, pi, ctx)[0] == b
        for d, b in T5_TABLE.items())
    lines.append('control: the count 6t - 2 - D at t = 5 gives the T_J = 5 '
                 'table: %s' % control)
    lines.append('variant: the count at t = 6 gives that table: %s' %
                 variant)
    if not control:
        failures.append('the t = 5 control fails')
    if variant:
        failures.append('the t = 6 variant does not fail')
    for d in D_RANGE:
        b, x = threshold(T, d, catalan, pi, ctx)
        lines.append('t = 6, D = %d: 2(34 - D)G = %s, B = %d, gap %.2f' %
                     (d, str(2 * (34 - d) * catalan)[:9], b, gap(x)))
        if gap(x) < 0.1:
            failures.append('D = %d: exp within 0.1 of an integer' % d)
    lines.append('at D = 10, 2(34 - D)G = %s; 10 v3 (t - 1) = 50 v3 <= %s' %
                 (str(48 * catalan)[:9], vt5.bound_cell(50)))
    return lines


def part_lines(s, ones, b, failures, tally):
    """Each class of the part and the bound that decides it."""
    box_only('part_lines')
    lines = []
    for cls in classes(s, ones):
        c0, rows = slice_rows(cls)
        if not rows:
            tally['empty'] += 1
            continue
        least = None
        for a in rows:
            formula, matrix, twists = taus(BOND, s, a)
            tally['rows'] += 1
            if formula != matrix:
                failures.append('%s %s: formula %d, Kirchhoff %d' %
                                (s, a, formula, matrix))
            if twists != T:
                failures.append('%s %s: %d twist regions' % (s, a, twists))
            if dual_tau(s, a) != matrix:
                failures.append('%s %s: the dual differs' % (s, a))
            if vlt.tau(BOND, dual_of(s), a) == matrix:
                tally['swapped equal'] += 1
            least = matrix if least is None else min(least, matrix)
        n = vt5.tetrahedra(cls)
        by_nerve, by_dt = least > b, dt_decides(n, least)
        tally['classes'] += 1
        tally['nerve'] += by_nerve
        tally['dt'] += by_dt
        tally['decided'] += by_nerve or by_dt
        tally['halved'] += dt_decides(n, least, factor=2)
        if not (by_nerve or by_dt):
            failures.append('%s ones %s class %s: undecided' %
                            (s, ones, cell_of(cls)))
        lines.append('  class %s: c0 %d, least tau %d, n %d, nerve %s, '
                     'DT %s' % (cell_of(cls), c0, least, n, by_nerve, by_dt))
    return lines


def nerve_reach(s, ones, low, b):
    """The least c >= 17 from which the part's least tau exceeds B."""
    box_only('nerve_reach')
    for c in range(CMIN, C_SCAN + 1):
        least = min(taus(BOND, s, a)[1]
                    for a in tfn.vertices_of(ones, low, total=c))
        if least > b:
            return c
    return None


def report():
    """(lines, failures, tally)."""
    box_only('report')
    ctx = tfn.init_context()
    pi = tfn.pi_of(ctx)
    catalan = tfn.catalan_ramanujan(ctx)
    failures = []
    tally = dict.fromkeys(('empty', 'rows', 'swapped equal', 'classes',
                           'nerve', 'dt', 'decided', 'halved'), 0)
    lines = constant_lines(catalan, pi, ctx, failures)
    for s in FAMILIES:
        for ones, low in tfn.parts(BOND, s):
            if not tfn.twist_reduced(BOND, s, ones):
                failures.append('%s ones %s: not twist-reduced' % (s, ones))
                continue
            d, deg, diag = best_nerve(BOND, s, ones)
            if dual_d(diag) != d:
                failures.append('%s ones %s: the dual nerve differs' %
                                (s, ones))
            b = threshold(T, d, catalan, pi, ctx)[0]
            reach = nerve_reach(s, ones, low, b)
            lines.append('part %s %s, ones %s, minimums %s: nerve %s '
                         '(degrees %s), D = %d, B = %d; the nerve bound '
                         'alone decides from c = %s' %
                         (BOND.name, s, ones, low, diag, ''.join(
                             map(str, deg)), d, b, reach))
            lines += part_lines(s, ones, b, failures, tally)
    lines.append('rows evaluated %d; classes with no row at c >= 17: %d' %
                 (tally['rows'], tally['empty']))
    lines.append('variant: bundle and path swapped in the formula equals '
                 'Kirchhoff on %d of %d rows' %
                 (tally['swapped equal'], tally['rows']))
    lines.append("variant: Vol-Det's constant halved, DT decides %d of %d "
                 'classes' % (tally['halved'], tally['classes']))
    if tally['swapped equal'] == tally['rows']:
        failures.append('the swapped formula does not fail')
    if tally['halved'] == tally['classes']:
        failures.append('the halved constant does not fail')
    lines.append('classes decided %d of %d: by the nerve bound %d, by DT '
                 '%d' % (tally['decided'], tally['classes'], tally['nerve'],
                         tally['dt']))
    lines.append("every class of the 6-bond's parts at c >= 17 decided: %s" %
                 (tally['decided'] == tally['classes'] and not failures))
    return lines, failures, tally


def main():
    lines, failures, _ = report()
    print('\n'.join(lines))
    for failure in failures:
        print('FAIL: ' + failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
