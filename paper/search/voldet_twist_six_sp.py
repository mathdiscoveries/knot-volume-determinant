"""The other maps at T_J = 6, the hand route.

"The page" below means the working notes behind the paper. Up to plane duality the six-edge
reduction maps other than the 6-bond, the 6-cycle and K4 form seven
classes. One map of each stands for its class, since a configuration
on the dual map is the same diagram. All seven are series-parallel.
The 6-bond and K4 run through the same steps as controls.

Every step is H-level counting or arithmetic on size multisets:
- each map's twist-reduced parts (labelling, single crossings), as
  twist_five_nerves defines them, and each part's best nerve D;
- the critical multisets of each part: free sizes from 2 to 5 at
  c >= 17, and those at c = 17 with a size above 5 (the page's
  lowering step reduces every other row of c >= 17 to one of these);
- tau's lower bounds, over every placement of a multiset: (A) the
  arithmetic-geometric mean over H's N spanning trees, and (B) that
  mean within each class of trees whose terms hold the same number of
  sizes, each class at its own least placement;
- whether a bound passes the nerve bound's B(D) or Adams's bigon-chain
  bound (BCB) at the multiset.
No tau is evaluated and no graph G is built, except in the control:
tau over every placement of one named multiset of each map at c >=
17, against bound (B). Nothing below c = 17 is evaluated. Standard
library and this folder's modules only. Exit 0 when every check holds
and every cell is decided; 1 otherwise, each failure named on stderr.

parts_of() lists every twist-reduced part of a map, critical() every
critical multiset, placements() every placement of a multiset;
map_lines() decides every cell of a map, control_line() takes tau over
every placement, and report() runs all of it. A list or a
search of a family is long, so each of the six begins with
box_only(), which refuses on macOS; placements() is a generator and
refuses at its first step. A job calls parts_of() as it is, through
twist_six_roster.part_rows(). On macOS the module serves named
objects: a map's shape and trees, one part's tree classes, a bound at
one named multiset.
"""
# Standard Library
import collections
import fractions
import functools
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
import voldet_twist_six as vt6  # noqa: E402
import voldet_twist_six_k4 as k4  # noqa: E402

F = fractions.Fraction
T = vt6.T
CMIN = vt6.CMIN
TOP = 5  # BCB's weights and cut are constant from a twist of 5 up
# Each map: its faces by length, N, its trees on each edge, its
# twist-reduced parts and their D, as the page states them.
EXPECTED = {
    'triangle (4, 1, 1)': ({2: 3, 3: 2}, 9, (2, 2, 2, 2, 5, 5), 45,
                           {10: 1, 11: 4, 13: 16, 14: 24}),
    'triangle (3, 2, 1)': ({2: 3, 3: 2}, 11, (3, 3, 3, 4, 4, 5), 105,
                           {10: 1, 11: 4, 12: 36, 13: 64}),
    'triangle (2, 2, 2)': ({2: 3, 3: 2}, 12, (4, ) * 6, 125,
                           {10: 1, 11: 36, 12: 88}),
    'C4 (3, 1, 1, 1)': ({2: 2, 4: 2}, 10, (3, 3, 3, 7, 7, 7), 49,
                        {10: 1, 12: 48}),
    'C4 (2, 2, 1, 1)': ({2: 2, 4: 2}, 12, (5, 5, 5, 5, 8, 8), 125,
                        {10: 1, 11: 16, 12: 16, 13: 56, 14: 36}),
    'C4 (2, 1, 2, 1)': ({2: 2, 4: 2}, 12, (5, 5, 8, 5, 5, 8), 125,
                        {10: 3, 11: 22, 12: 16, 13: 48, 14: 36}),
    'the diamond, a rim edge doubled': (
        {2: 1, 3: 2, 4: 1}, 13, (5, 5, 8, 7, 6, 8), 225,
        {10: 2, 11: 19, 12: 69, 13: 119, 14: 16}),
}


def box_only(name, platform=None):
    """Refuse a step that lists or searches a family on macOS. A test passes the platform
    rather than patch sys."""
    if (sys.platform if platform is None else platform) == 'darwin':
        raise RuntimeError('Linux only: %s' % name)


def multiply(name, n, edges, rot, mult):
    """The plane multigraph with edge i of a plane graph taken mult[i]
    times, its copies side by side so that neighbours bound bigons: in
    order at the tail and reversed at the head, as
    voldet_low_twist.substitute lays a bundle."""
    out_edges, copies = [], []
    for (u, v), k in zip(edges, mult):
        copies.append(list(range(len(out_edges), len(out_edges) + k)))
        out_edges += [(u, v)] * k
    out_rot = []
    for darts in rot:
        row = []
        for e, end in darts:
            ids = copies[e] if end == 0 else copies[e][::-1]
            row += [(x, end) for x in ids]
        out_rot.append(tuple(row))
    return vlt.H(name, n, tuple(out_edges), tuple(out_rot))


def init_diamond():
    """K4 less the edge (2, 0): the rim 0-1-2-3 and the chord 1-3."""
    keep = [e for e in range(6) if e != 2]
    index = {e: i for i, e in enumerate(keep)}
    edges = tuple(k4.EDGES[e] for e in keep)
    rot = tuple(
        tuple((index[e], end) for e, end in darts if e != 2)
        for darts in k4.ROT)
    return edges, rot


def init_maps():
    """(map, its dual) for one map of each class up to duality."""
    tri, square = vlt.init_cycle(3), vlt.init_cycle(4)
    out = []
    for mult, dual in (((4, 1, 1), 'the 3-bond subdivided (1, 1, 4)'),
                       ((3, 2, 1), 'the 3-bond subdivided (1, 2, 3)'),
                       ((2, 2, 2), 'K2,3')):
        name = 'triangle (%d, %d, %d)' % mult
        out.append((multiply(name, 3, tri.edges, tri.rot, mult), dual))
    for mult, dual in (((3, 1, 1, 1), 'itself'),
                       ((2, 2, 1, 1), 'the diamond, its chord doubled, '
                        'with a bigon'),
                       ((2, 1, 2, 1), 'the diamond, its chord doubled, '
                        'with four triangles')):
        name = 'C4 (%d, %d, %d, %d)' % mult
        out.append((multiply(name, 4, square.edges, square.rot, mult), dual))
    out.append((multiply('the diamond, a rim edge doubled', 4,
                         *init_diamond(), (2, 1, 1, 1, 1)),
                'its mirror image'))
    return out


def face_counts(h):
    return dict(sorted(collections.Counter(
        len(face) for face in vlt.faces(h)).items()))


def dual_shape(h):
    """(vertices, degrees, edge multiplicities, face lengths) of the
    dual map: a vertex for each face of H, an edge joining the faces
    beside each edge of H, and a face for each vertex of H."""
    pairs = collections.Counter(
        frozenset((f, g)) for _, _, f, g in tfn.quads(h))
    degrees = sorted(len(face) for face in vlt.faces(h))
    return (len(degrees), tuple(degrees), tuple(sorted(pairs.values())),
            tuple(sorted(len(darts) for darts in h.rot)))


# ---------------------------------------------------------------- parts


def parts_of(h):
    """(s, ones) for each twist-reduced part of the map."""
    box_only('parts_of')
    out = []
    for s in map(''.join, itertools.product('bp', repeat=T)):
        if vlt.forced_merge(h, s):
            continue
        for ones, low in tfn.parts(h, s):
            if tfn.twist_reduced(h, s, ones):
                if any(low[e] != 2 for e in range(T) if e not in ones):
                    raise ValueError('%s %s: a free minimum is not 2' %
                                     (h.name, s))
                out.append((s, ones))
    return out


@functools.lru_cache(maxsize=None)
def tree_counts(h):
    """(N, n): H's spanning trees, and for each edge the trees on it."""
    trees = vlt.spanning_trees(h)
    return len(trees), tuple(
        sum(1 for tree in trees if e in tree) for e in range(T))


def held(tree, s, ones):
    """The free edges whose sizes are in the tree's term: a bundle on
    the tree, a path off it."""
    return frozenset(e for e in range(T)
                     if e not in ones and (e in tree) == (s[e] == 'b'))


def classes_of(h, s, ones, by_degree=True):
    """(p, ms) for each class of trees: p trees, and for each free edge
    the number of their terms that hold its size, ascending. The
    classes group trees by the number of sizes in their terms, or put
    every tree in one class (bound A)."""
    groups = collections.defaultdict(list)
    for tree in vlt.spanning_trees(h):
        terms = held(tree, s, ones)
        groups[len(terms) if by_degree else 0].append(terms)
    return tuple(
        (len(group), tuple(sorted(
            sum(1 for terms in group if e in terms)
            for e in range(T) if e not in ones)))
        for _, group in sorted(groups.items()))


def iroot(x, p):
    """The greatest integer r with r^p <= x."""
    lo, hi = 0, 1
    while hi**p <= x:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid**p <= x else (lo, mid)
    return lo


def least_tau(classes, sizes):
    """An integer lower bound on tau over every placement of the free
    sizes (descending) on the part's free edges. Within a class of p
    trees the sum of the terms is at least p times their geometric
    mean, p prod a_e^(m_e/p); by the rearrangement inequality the
    product is least with the largest size on the smallest exponent.
    Each class is taken at its own least placement and floored."""
    out = 0
    for p, ms in classes:
        x = p**p
        for m, k in zip(ms, sizes):
            x *= k**m
        out += iroot(x, p)
    return out


# ------------------------------------------------------------ multisets


@functools.lru_cache(maxsize=None)
def critical(n_ones):
    """The free sizes (descending) of the critical rows of a part with
    n_ones single crossings: each size from 2 to TOP with c >= 17, and
    those with c = 17 and a size above TOP."""
    box_only('critical')
    k = T - n_ones
    out = [tuple(reversed(m))
           for m in itertools.combinations_with_replacement(
               range(2, TOP + 1), k) if n_ones + sum(m) >= CMIN]
    total = CMIN - n_ones
    out += [tuple(reversed(m))
            for m in itertools.combinations_with_replacement(
                range(2, total + 1), k)
            if sum(m) == total and max(m) > TOP]
    return out


@functools.lru_cache(maxsize=None)
def log_lo(k):
    """The lower end of 2 pi log k."""
    return F(0) if k == 1 else vt5.rhs_bounds(k)[0]


@functools.lru_cache(maxsize=None)
def bcb(full, catalan):
    return k4.bcb_upper(full, catalan)


@functools.lru_cache(maxsize=None)
def dt_upper(full):
    """Dasbach and Tsvietkova's bound n v3, its upper end."""
    return k4.dt_count(full) * vt5.v3_bounds()[1]


def decide(lo, full, b, catalan, use_dt=False):
    """'nerve', 'BCB' (or 'DT'), or None, for tau >= lo at sizes full."""
    if lo > b:
        return 'nerve'
    upper = dt_upper(full) if use_dt else bcb(full, catalan)
    if upper < log_lo(lo):
        return 'DT' if use_dt else 'BCB'
    return None


# --------------------------------------------------------------- report


def map_lines(h, catalan, b_of, failures, worst):
    """The route on one map: counts, decisions and variants."""
    box_only('map_lines')
    n_trees, n = tree_counts(h)
    parts = parts_of(h)
    d_tally, tally = collections.Counter(), collections.Counter()
    for s, ones in parts:
        d = vt6.best_nerve(h, s, ones)[0]
        d_tally[d] += 1
        b = b_of[d]
        bound_a = classes_of(h, s, ones, by_degree=False)
        bound_b = classes_of(h, s, ones)
        for free in critical(len(ones)):
            full = tuple(sorted(free + (1, ) * len(ones)))
            lo_a = least_tau(bound_a, free)
            lo_b = max(lo_a, least_tau(bound_b, free))
            tally['cells'] += 1
            by_a = decide(lo_a, full, b, catalan)
            by_b = decide(lo_b, full, b, catalan)
            tally['A ' + str(by_a)] += 1
            tally['B ' + str(by_b)] += 1
            tally['DT ' + str(decide(lo_b, full, b, catalan, True))] += 1
            if by_b is None:
                failures.append('%s %s ones %s: %s undecided' %
                                (h.name, s, ones, free))
            elif by_b == 'BCB':
                margin = log_lo(lo_b) - bcb(full, catalan)
                key = h.name
                if key not in worst or margin < worst[key][0]:
                    worst[key] = (margin, s, ones, free, lo_b)
    lines = [
        '%s: faces %s, N = %d, trees on each edge %s' % (
            h.name, face_counts(h), n_trees, n),
        '  dual: %d vertices of degrees %s, edge multiplicities %s, faces '
        '%s' % dual_shape(h),
        '  twist-reduced parts %d; their D: %s' % (
            len(parts), dict(sorted(d_tally.items()))),
        '  critical cells %d; bound A alone: nerve %d, BCB %d, neither %d'
        % (tally['cells'], tally['A nerve'], tally['A BCB'],
           tally['A None']),
        '  bounds A and B: nerve %d, BCB %d, neither %d' % (
            tally['B nerve'], tally['B BCB'], tally['B None']),
        '  variant, DT in place of BCB: neither %d' % tally['DT None'],
    ]
    return lines, parts, d_tally, tally


def placements(h, s, ones, free):
    """Every distinct placement of the free sizes, as size vectors."""
    box_only('placements')
    slots = [e for e in range(T) if e not in ones]
    for order in sorted(set(itertools.permutations(free))):
        a = [1] * T
        for e, k in zip(slots, order):
            a[e] = k
        yield tuple(a)


def control_line(h, cell, failures):
    """tau over every placement of the map's tightest BCB cell."""
    box_only('control_line')
    margin, s, ones, free, lo = cell
    taus = [vlt.tau(h, s, vt6.checked(a)) for a in placements(h, s, ones,
                                                               free)]
    if min(taus) < lo:
        failures.append('%s %s: tau %d below bound B %d' %
                        (h.name, s, min(taus), lo))
    return ('  tightest BCB cell %s ones %s sizes %s (c = %d): margin '
            '%.4f; bound B %d, least tau over its %d placements %d' %
            (s, ones, ''.join(map(str, free)), len(ones) + sum(free),
             margin, lo, len(taus), min(taus)))


def report():
    """(lines, failures)."""
    box_only('report')
    ctx = tfn.init_context()
    pi, catalan = tfn.pi_of(ctx), tfn.catalan_ramanujan(ctx)
    b_of = {d: vt6.threshold(T, d, catalan, pi, ctx)[0]
            for d in vt6.D_RANGE}
    lines, failures, worst = [], [], {}
    lines.append('critical multisets by single crossings: %s' % ', '.join(
        '%d: %d' % (k, len(critical(k))) for k in range(T)))
    totals = collections.Counter()
    for h, dual in init_maps():
        more, parts, d_tally, tally = map_lines(h, catalan, b_of, failures,
                                                worst)
        lines.append('class of %s and %s' % (h.name, dual))
        lines += more
        totals.update(tally)
        totals['parts'] += len(parts)
        want = EXPECTED[h.name]
        got = (face_counts(h), tree_counts(h)[0], tree_counts(h)[1],
               len(parts), dict(sorted(d_tally.items())))
        if got != want:
            failures.append('%s: %s, page %s' % (h.name, got, want))
        if h.name in worst:
            lines.append(control_line(h, worst[h.name], failures))
    lines.append(
        'seven maps: parts %d, cells %d; bound A alone leaves %d; bounds A '
        'and B leave %d; DT in place of BCB leaves %d' %
        (totals['parts'], totals['cells'], totals['A None'],
         totals['B None'], totals['DT None']))
    lines.append(
        'seven maps, bounds A and B: the nerve bound decides %d cells, BCB '
        '%d; bound A alone: nerve %d, BCB %d' %
        (totals['B nerve'], totals['B BCB'], totals['A nerve'],
         totals['A BCB']))
    if not totals['A None'] or not totals['DT None']:
        failures.append('a variant does not fail')
    for h in (vt6.BOND, k4.K4):
        more = map_lines(h, catalan, b_of, failures, worst)[0]
        lines.append('control %s' % h.name)
        lines += more
    lines.append('every row at c >= 17 of the seven maps and their duals: '
                 'the nerve bound or BCB decides it: %s' %
                 (not totals['B None'] and not failures))
    return lines, failures


def main():
    lines, failures = report()
    print('\n'.join(lines))
    for failure in failures:
        print('FAIL: ' + failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
