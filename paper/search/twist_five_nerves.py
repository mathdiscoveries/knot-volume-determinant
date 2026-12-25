"""The nerve bound on the T_J = 5 listing.

"The page" below means the working notes behind the paper. For each of the plan's six H in the
listing's own embeddings (voldet_twist_five.init_hs) and each merge-free
labelling s (voldet_twist_five.type_strings), the nerve N of the fully
augmented link is the radial graph of H (a vertex for each vertex and
each face of H, an edge for each corner) with one diagonal in the
quadrilateral of each edge e of H: e itself, joining its ends ('b'), or
its dual, joining the faces beside it ('p'). The labelling gives each
twist region its diagonal; a single crossing (a bundle of one) may take
either. N is a 7-vertex triangulated sphere unless two diagonals
coincide; the 16 labellings where they do are the plan's split
families. The bound is vol < 2(28 - D)G, with D the largest degree sum
of an edge of N and G Catalan's constant, and it decides det > B =
floor(exp((28 - D)G/pi)).

Each family is cut into parts by the set of its bundles at a single
crossing: those at 1, every other bundle at 2 or more, paths as
voldet_low_twist.minimums has them. In a part the nerve is fixed, the
best of its choices; tau is multi-affine in the free a_e with natural
coefficients, so on each slice of the part its least value is at a
vertex and does not fall as c grows (the page's Step 5, the linear
route), and its least value at c >= 17 is at one of the part's
vertices, where one free edge takes every crossing beyond the part's
minimums and c = 17. The script prints, for each part, its
nerve, D, B, the tau of each vertex (by the spanning-tree formula and
again by the matrix-tree theorem on G, with G's twist count), and
whether the least exceeds B. Beside it, the largest Dasbach-Tsvietkova
count n on the part (its single crossings at 1, every other twist at 4
or more) and whether the plan's contract, bound cell below rhs cell,
holds at that n and the least tau, and so on every row of the part.
A part whose vertices have fewer than five twist regions is not in the
listing: two single crossings at a vertex of degree 2 merge. A part
with two twist regions whose crossings are parallel in G or in its
dual (a single crossing counts as a bundle and as a path) is not
twist-reduced: its knots have T_J <= 4.

These are named objects: 88 labellings, their nerves and the vertices
of their parts. Standard library only. Exit 0 when every check holds
and no part or family is open; 1 otherwise, each failure named on
stderr (an open part or family included).
"""
# Standard Library
import collections
import decimal
import itertools
import os
import sys

# The two job modules lie beside this file; `python -I` leaves this
# folder off sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402

CMIN = vt5.CMIN  # 17: CKP's computation covers c <= 16
TWISTS = vt5.T  # 5
DIGITS = 60
# The five triangulations of the sphere with 7 vertices, by sorted
# degree sequence.
NERVES = {
    (4, 4, 4, 4, 4, 5, 5): 'N1',
    (3, 4, 4, 4, 5, 5, 5): 'N2',
    (3, 3, 4, 4, 5, 5, 6): 'N3',
    (3, 3, 4, 4, 4, 6, 6): 'N4',
    (3, 3, 3, 5, 5, 5, 6): 'N5',
}
EXPECTED = {'merge-free': 88, 'twist-reduced': 72, 'split': 16}

# ------------------------------------------------------------ constants


def init_context():
    return decimal.Context(prec=DIGITS + 10)


def pi_of(ctx):
    """pi by the decimal module's documented recipe."""
    with decimal.localcontext(ctx):
        lasts, t, s, n, na, d, da = 0, decimal.Decimal(3), 3, 1, 0, 0, 24
        while s != lasts:
            lasts = s
            n, na = n + na, na + 8
            d, da = d + da, da + 32
            t = (t * n) / d
            s += t
        return +s


def catalan_ramanujan(ctx):
    """G = (pi/8) log(2 + sqrt 3) + (3/8) sum 1/((2n+1)^2 C(2n, n))."""
    with decimal.localcontext(ctx):
        total, n, binom = decimal.Decimal(0), 0, 1
        tiny = decimal.Decimal(10)**-(DIGITS + 5)
        while True:
            term = decimal.Decimal(1) / (binom * (2 * n + 1)**2)
            if term < tiny:
                break
            total += term
            n += 1
            binom = binom * 2 * (2 * n - 1) // n
        root = decimal.Decimal(3).sqrt()
        return pi_of(ctx) / 8 * (2 + root).ln() + 3 * total / 8


def catalan_alternating(terms=4000, rounds=60):
    """G = sum (-1)^k/(2k+1)^2 with its partial sums averaged ROUNDS
    times, an independent check of the first digits."""
    with decimal.localcontext(decimal.Context(prec=40)):
        sums, s = [], decimal.Decimal(0)
        for k in range(terms + rounds):
            s += decimal.Decimal((-1)**k) / (2 * k + 1)**2
            if k >= terms:
                sums.append(s)
        for _ in range(rounds - 1):
            sums = [(x + y) / 2 for x, y in zip(sums, sums[1:])]
        return sums[0]


def threshold(d, catalan, pi, ctx):
    """(B, x): x = exp((28 - D)G/pi) and B = floor(x). det > B gives
    2 pi log det > 2(28 - D)G when x is not an integer."""
    with decimal.localcontext(ctx):
        x = ((28 - d) * catalan / pi).exp()
        return int(x), x

# --------------------------------------------------------------- nerves


def quads(h):
    """For each edge e of H: its ends and the faces of its darts (e, 0)
    and (e, 1), the two faces beside it, as nerve vertices."""
    where = {d: j for j, face in enumerate(vlt.faces(h)) for d in face}
    return [(('v', u), ('v', v), ('f', where[(e, 0)]), ('f', where[(e, 1)]))
            for e, (u, v) in enumerate(h.edges)]


def corners(h):
    """The radial graph's edges: a vertex of H and a face on it."""
    out = set()
    for j, face in enumerate(vlt.faces(h)):
        for e, end in face:
            out.add(frozenset({('v', h.edges[e][end]), ('f', j)}))
    return out


def nerve(h, diag):
    """(edges, triangles) of N with edge e's diagonal by diag[e], 'b' for
    its ends and 'p' for the faces beside it; None when two coincide."""
    edges, triangles, diagonals = corners(h), [], set()
    for kind, (u, v, f, g) in zip(diag, quads(h)):
        x, y, z, w = (u, v, f, g) if kind == 'b' else (f, g, u, v)
        diagonal = frozenset({x, y})
        if diagonal in diagonals:
            return None
        diagonals.add(diagonal)
        triangles += [(x, y, z), (x, y, w)]
    return edges | diagonals, triangles


def is_sphere(edges, triangles):
    """Every edge in exactly two triangles, each vertex's link a single
    cycle, and Euler characteristic 2."""
    sides = collections.Counter()
    for tri in triangles:
        for x, y in ((0, 1), (1, 2), (0, 2)):
            sides[frozenset({tri[x], tri[y]})] += 1
    if set(sides) != edges or set(sides.values()) != {2}:
        return False
    vertices = {x for edge in edges for x in edge}
    for x in vertices:
        link = collections.defaultdict(set)
        for tri in triangles:
            if x in tri:
                y, z = (w for w in tri if w != x)
                link[y].add(z)
                link[z].add(y)
        if any(len(near) != 2 for near in link.values()):
            return False
        start = next(iter(link))
        seen, todo = {start}, [start]
        while todo:
            for w in link[todo.pop()] - seen:
                seen.add(w)
                todo.append(w)
        if seen != set(link):
            return False
    return len(vertices) - len(edges) + len(triangles) == 2


def degrees(edges):
    out = collections.Counter()
    for edge in edges:
        for x in edge:
            out[x] += 1
    return out


def largest_sum(edges):
    """D: the largest degree sum of an edge's two ends."""
    deg = degrees(edges)
    return max(sum(deg[x] for x in edge) for edge in edges)


def kind_of(edges, triangles):
    """(name, sorted degrees, D) of a 7-vertex triangulated sphere."""
    if len(edges) != 15 or len(triangles) != 10:
        raise ValueError('not 7 vertices')
    if not is_sphere(edges, triangles):
        raise ValueError('not a triangulated sphere')
    deg = tuple(sorted(degrees(edges).values()))
    return NERVES[deg], deg, largest_sum(edges)

# ---------------------------------------------------------------- parts


def parts(h, s):
    """(ones, low) for each part of the family: ones, the bundles held
    at a single crossing; low, the part's minimums."""
    base = vlt.minimums(h, s)
    free = [e for e, kind in enumerate(s) if kind == 'b' and base[e] == 1]
    for k in range(len(free) + 1):
        for ones in itertools.combinations(free, k):
            low = tuple(1 if e in ones else max(2, m) if e in free else m
                        for e, m in enumerate(base))
            yield ones, low


def vertices_of(ones, low, total=CMIN):
    """The part's vertices: one free edge takes total - sum(low) more."""
    for k in range(len(low)):
        if k not in ones:
            a = list(low)
            a[k] += total - sum(low)
            yield tuple(a)


def choices(h, s, ones):
    """(diag, built) for each choice of diagonals: each single crossing
    in ones takes its ends or the faces beside it; built is None when
    two diagonals coincide. The labelling's own choice comes first."""
    for k in range(len(ones) + 1):
        for switched in itertools.combinations(ones, k):
            diag = ''.join('p' if e in switched else x
                           for e, x in enumerate(s))
            yield diag, nerve(h, diag)


def best_nerve(h, s, ones):
    """(D, diag, name) of the simplicial choice with the largest D, the
    fewest switches first among equals; None when there is none."""
    out = None
    for diag, built in choices(h, s, ones):
        if built is not None:
            name, _, d = kind_of(*built)
            if out is None or d > out[0]:
                out = d, diag, name
    return out


def twist_reduced(h, s, ones):
    """No two twist regions with parallel crossings: two bundles with
    the same ends, or two paths beside the same two faces, a single
    crossing being both. So every choice of diagonals is simplicial."""
    return all(built is not None for _, built in choices(h, s, ones))


def tau_row(h, s, a):
    """(tau by the formula, tau by Kirchhoff, G's twist count)."""
    g = vlt.substitute(h, s, a)
    return vlt.tau(h, s, a), vlt.kirchhoff(g), vlt.twist_regions(g)


def dt_largest(ones):
    """The largest Dasbach-Tsvietkova count n in the part: its single
    crossings are its only twists of one crossing, and n is largest
    when every other twist has 4 or more."""
    return vt5.tetrahedra(tuple(1 if e in ones else 4 for e in range(TWISTS)))


def dt_decides(n, least):
    """The plan's contract on every row of the part: a row with n' <= n
    and tau >= least has bound cell <= bound_cell(n) and rhs cell >=
    rhs_cell(least), so bound below rhs here holds on each row."""
    return vt5.bound_holds(vt5.bound_cell(n), vt5.rhs_cell(least))

# --------------------------------------------------------------- report


def cell_of(a):
    return ','.join(map(str, a))


def report():
    """(lines, failures, counts)."""
    ctx = init_context()
    pi = pi_of(ctx)
    catalan = catalan_ramanujan(ctx)
    gap = abs(catalan - catalan_alternating())
    lines, failures = [], []
    counts = collections.Counter()
    lines.append('G = %s (Ramanujan); the averaged alternating series '
                 'agrees to %.1e' % (str(catalan)[:42], gap))
    if gap > decimal.Decimal('1e-15'):
        failures.append('Catalan: the two series differ by %s' % gap)
    limits = {}
    for d in (9, 10, 11, 12):
        limits[d], x = threshold(d, catalan, pi, ctx)
        lines.append('D = %d: 2(28 - D)G = %s, exp((28 - D)G/pi) = %s, '
                     'B = %d' % (d, str(2 * (28 - d) * catalan)[:10],
                                 str(x)[:10], limits[d]))
        if x == limits[d]:
            failures.append('D = %d: exp is an integer' % d)
    kinds = collections.defaultdict(set)
    per = collections.Counter()
    lines.append('')
    lines.append('h\ts\tones\tdiag\tnerve\tD\tB\tvertex:tau(twists)\t'
                 'least\tleast > B\tlargest n\tDT decides')
    undecided = []
    for h in vt5.init_hs():
        for s in vt5.type_strings(h):
            counts['merge-free'] += 1
            built = nerve(h, s)
            if built is None:
                counts['split'] += 1
                lines.append('%s\t%s\tsplit: two diagonals coincide' %
                             (h.name, s))
                continue
            counts['twist-reduced'] += 1
            per[h.name, 'labellings'] += 1
            name, deg, d = kind_of(*built)
            kinds[name].add((deg, d))
            whole = True
            for ones, low in parts(h, s):
                label = ','.join('a%d=1' % e for e in ones) or '-'
                if len(ones) == len(low):
                    counts['empty parts'] += 1
                    lines.append('%s\t%s\t%s\tempty: c = %d' %
                                 (h.name, s, label, len(ones)))
                    continue
                cells, least, twists = [], None, set()
                for a in vertices_of(ones, low):
                    counts['vertices evaluated'] += 1
                    t1, t2, k = tau_row(h, s, a)
                    if t1 != t2:
                        failures.append('%s %s %s: tau %d by the formula,'
                                        ' %d by Kirchhoff' %
                                        (h.name, s, cell_of(a), t1, t2))
                    cells.append('%s:%d(%d)' % (cell_of(a), t1, k))
                    least = t1 if least is None else min(least, t1)
                    twists.add(k)
                if len(twists) != 1:
                    failures.append('%s %s %s: twist counts %s' %
                                    (h.name, s, label, sorted(twists)))
                if twists != {TWISTS}:
                    counts['merging parts'] += 1
                    lines.append('%s\t%s\t%s\tmerges: %s' %
                                 (h.name, s, label, ' '.join(cells)))
                    continue
                if not twist_reduced(h, s, ones):
                    counts['parts not twist-reduced'] += 1
                    lines.append('%s\t%s\t%s\tnot twist-reduced: %s' %
                                 (h.name, s, label, ' '.join(cells)))
                    continue
                counts['parts'] += 1
                d, diag, name = best_nerve(h, s, ones)
                n = dt_largest(ones)
                by_nerve = least > limits[d]
                by_dt = dt_decides(n, least)
                per[h.name, 'parts'] += 1
                per[h.name, name] += 1
                if by_nerve:
                    counts['parts the nerve bound decides'] += 1
                    per[h.name, 'by the nerve bound'] += 1
                elif by_dt:
                    counts['parts it leaves that DT decides'] += 1
                    per[h.name, 'by DT'] += 1
                else:
                    counts['open parts'] += 1
                    undecided.append((h.name, s, label, name, limits[d],
                                      least, n))
                whole = whole and (by_nerve or by_dt)
                lines.append('%s\t%s\t%s\t%s\t%s\t%d\t%d\t%s\t%d\t%s\t%d\t%s'
                             % (h.name, s, label, diag, name, d, limits[d],
                                ' '.join(cells), least,
                                'yes' if by_nerve else 'no', n,
                                'yes' if by_dt else 'no'))
            counts['whole families' if whole else 'open families'] += 1
    lines.append('')
    for name in sorted(NERVES.values()):
        found = sorted(kinds[name])
        lines.append('%s: %s' % (name, '; '.join(
            'degrees %s, D = %d' % (''.join(map(str, deg)), d)
            for deg, d in found) or 'not a labelling\'s own nerve'))
        if len({d for _, d in found}) > 1:
            failures.append('%s: D differs between instances' % name)
    lines.append('')
    keys = ('labellings', 'parts', 'by the nerve bound', 'by DT') + tuple(
        sorted(NERVES.values()))
    lines.append('h\t' + '\t'.join(keys))
    for h in vt5.init_hs():
        lines.append('\t'.join([h.name] + [str(per[h.name, k])
                                           for k in keys]))
    lines.append('')
    for key in ('merge-free', 'twist-reduced', 'split', 'empty parts',
                'merging parts', 'parts not twist-reduced', 'parts',
                'parts the nerve bound decides',
                'parts it leaves that DT decides', 'open parts',
                'whole families', 'open families', 'vertices evaluated'):
        lines.append('%s: %d' % (key, counts[key]))
    for row in undecided:
        lines.append('open: %s %s %s, %s with B = %d, least tau %d, '
                     'largest n %d' % row)
    for key, value in EXPECTED.items():
        if counts[key] != value:
            failures.append('%s: %d, expected %d' %
                            (key, counts[key], value))
    for key in ('open parts', 'open families'):  # a gate (90-N1)
        if counts[key]:
            failures.append('%s: %d, expected 0' % (key, counts[key]))
    return lines, failures, counts


def main():
    lines, failures, _ = report()
    print('\n'.join(lines))
    for line in failures:
        print('FAILED: %s' % line, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
