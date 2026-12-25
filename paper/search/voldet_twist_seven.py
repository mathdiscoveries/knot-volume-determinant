"""T_J = 7 at c >= 17, by the T_J = 6 route on
every plane map with seven edges.

usage: python3 -I -B voldet_twist_seven.py [-t 7] [-c 6] [-l 200]
           [-o ROWS.tsv]

"The page" below means the working notes behind the paper. The steps are those of
voldet_twist_six_sp.py, written for any number t of twist regions:
- the maps: every loopless 2-connected plane map with t edges, grown
  from the 2-bond one edge at a time (an edge subdivided, or a new edge
  across a face) and told apart by twist_six_maps' canonical code. At
  each number of edges the list is held to Tutte's count of rooted
  maps and to the two OEIS counts, so a missing map fails the run;
- one map of each class up to duality and mirror image, and on it the
  twist-reduced parts (labelling, single crossings) with each part's
  best nerve D, as twist_five_nerves defines them;
- each part's critical multisets: free sizes from 2 to 5 at c >= 17,
  and those at c = 17 with a size above 5;
- tau's two lower bounds over every placement of a multiset (A, the
  mean over all spanning trees; B, the mean within classes of trees),
  against the nerve bound's B(D) and Adams's bigon-chain bound (BCB);
- new here: a cell that neither bound decides is taken row by row.
  Each placement of its sizes gets its exact tau, and so does each row
  above it (a size of 5 or more raised by one), until the nerve bound
  or BCB decides. tau rises with every size and BCB does not change
  above 5, so a decided row decides every row above it, and the rows
  left are finitely many. They are printed, and written with -o.
The control runs the same code at t - 1 edges: at six edges it must
give the T_J = 6 pages' 9 classes, their hand counts of parts and
54,813 cells, every one decided by the two bounds.

Nothing below c = 17 is evaluated. Standard library and this folder's
modules only. Exit 0 when every check holds, whether or not a cell is
left; 1 otherwise, each failure named on stderr. The last line says
whether every row at c >= 17 is decided.

A list or a search of a family is long and refuses macOS. init_levels(),
parts_of(), critical(), placements(), settle(), class_lines() and
report() each begin with box_only(), which refuses on macOS. On macOS the module serves named objects: one map
grown by one named step, one part's nerve, a bound at one named
multiset, tau at one named row.
"""
# Standard Library
import argparse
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
import twist_six_maps as tsm  # noqa: E402
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402
import voldet_twist_six as vt6  # noqa: E402
import voldet_twist_six_k4 as k4  # noqa: E402

F = fractions.Fraction
T = 7
CMIN = vt6.CMIN  # 17: CKP's computation covers c <= 16
TOP = 5  # BCB's weights and cut are constant from a twist of 5 up
MOST = 20000  # rows taken for one cell before the cell is cut
BUDGET = 5000000  # rows taken in one run before every later cell is cut
# The T_J = 6 pages' numbers, for the control at six edges: the parts
# of the nine classes (hand products in the notes) and the
# cells of voldet_twist_six_sp.out (33,424 + 789 + 20,600).
CONTROL = {6: {'parts': (13, 45, 49, 105, 125, 125, 125, 225, 729),
               'cells': 54813, 'cells to rows': 0, 'rows left': 0}}
COLUMNS = ('map', 'labelling', 'singles', 'a', 'c', 'tau', 'D', 'B')


def box_only(name, platform=None):
    """Refuse a step that lists or searches a family on macOS. A test passes the platform
    rather than patch sys."""
    if (sys.platform if platform is None else platform) == 'darwin':
        raise RuntimeError('Linux only: %s' % name)


# ----------------------------------------------------------------- maps


def subdivide(h, e):
    """h with edge e cut in two by a new vertex."""
    u, v = h.edges[e]
    w, new = h.n, len(h.edges)
    edges = list(h.edges)
    edges[e] = (u, w)
    edges.append((w, v))
    rot = [tuple((new, 1) if d == (e, 1) else d for d in darts)
           for darts in h.rot]
    rot.append(((e, 1), (new, 0)))
    return vlt.H(h.name, h.n + 1, tuple(edges), tuple(rot))


def add_edge(h, u, i, v, j):
    """h with a new edge from u to v, its tail before place i of u's
    rotation and its head before place j of v's."""
    if u == v:
        raise ValueError('a loop')
    new = len(h.edges)
    rot = list(h.rot)
    rot[u] = rot[u][:i] + ((new, 0), ) + rot[u][i:]
    rot[v] = rot[v][:j] + ((new, 1), ) + rot[v][j:]
    return vlt.H(h.name, h.n, h.edges + ((u, v), ), tuple(rot))


def planar(h):
    """Euler's formula for a connected map: V - E + F = 2."""
    return h.n - len(h.edges) + len(vlt.faces(h)) == 2


def grown(h):
    """Every plane map with one edge more than h that subdividing an
    edge or adding an edge across a face gives. A new edge joins two
    corners of one face exactly when the result is planar."""
    for e in range(len(h.edges)):
        yield subdivide(h, e)
    for u, v in itertools.combinations(range(h.n), 2):
        for i in range(len(h.rot[u])):
            for j in range(len(h.rot[v])):
                g = add_edge(h, u, i, v, j)
                if planar(g):
                    yield g


def key_of(h):
    """(the sensed map's canonical code, |Aut+|)."""
    return tsm.canonical(tsm.init_map(h))


def init_levels(top, grow=grown):
    """{E: the sensed maps with E edges}, for E from 2 to top, each
    level grown from the one before and sorted by canonical code."""
    box_only('init_levels')
    out = {2: [vlt.init_bond(2)]}
    for edges in range(3, top + 1):
        seen = {}
        for h in out[edges - 1]:
            for g in grow(h):
                seen.setdefault(key_of(g)[0], g)
        out[edges] = [
            seen[key]._replace(name='E%d.%02d' % (edges, i + 1))
            for i, key in enumerate(sorted(seen))]
    return out


def level_check(maps, edges):
    """(classes, summary, failures) of one level: each map valid, the
    rootings Tutte's count, the sensed and unsensed counts OEIS's, and
    the list closed under duality and mirror image. classes lists, for
    each class up to duality and mirror image, its maps' indices."""
    failures = []
    ms = [tsm.init_map(h) for h in maps]
    for h, m in zip(maps, ms):
        failures += ['%s: %s' % (h.name, p)
                     for p in tsm.rot_problems(h) + tsm.map_problems(m, edges)]
    keys = [tsm.canonical(m) for m in ms]
    index = {key: i for i, (key, _) in enumerate(keys)}
    if len(index) != len(maps):
        failures.append('E = %d: a map listed twice' % edges)
    rootings = sum(2 * edges // aut for _, aut in keys)
    if any(2 * edges % aut for _, aut in keys):
        failures.append('E = %d: 2E not a multiple of |Aut+|' % edges)
    groups, unsensed = collections.defaultdict(list), set()
    for i, m in enumerate(ms):
        dual = tsm.dual(m)
        near = [tsm.canonical(x)[0]
                for x in (m, dual, tsm.mirror(m), tsm.mirror(dual))]
        if any(key not in index for key in near):
            failures.append('E = %d: %s has a dual or a mirror image off '
                            'the list' % (edges, maps[i].name))
            continue
        groups[min(near)].append(i)
        unsensed.add(min(near[0], near[2]))
    summary = {'sensed': len(maps), 'unsensed': len(unsensed),
               'classes': len(groups), 'rootings': rootings}
    want = {'sensed': tsm.SENSED.get(edges), 'unsensed':
            tsm.UNSENSED.get(edges), 'rootings': tsm.tutte(edges)}
    for name, n in want.items():
        if n is not None and summary[name] != n:
            failures.append('E = %d: %s %d, not %d' %
                            (edges, name, summary[name], n))
    return [groups[key] for key in sorted(groups)], summary, failures


def shape(h):
    """(vertex degrees, face lengths), each sorted."""
    return (tuple(sorted(len(darts) for darts in h.rot)),
            tuple(sorted(len(face) for face in vlt.faces(h))))


# ---------------------------------------------------------------- parts


def parts_of(h):
    """(s, ones) for each twist-reduced part of the map."""
    box_only('parts_of')
    t, out = len(h.edges), []
    for s in map(''.join, itertools.product('bp', repeat=t)):
        if vlt.forced_merge(h, s):
            continue
        for ones, low in tfn.parts(h, s):
            if tfn.twist_reduced(h, s, ones):
                if any(low[e] != 2 for e in range(t) if e not in ones):
                    raise ValueError('%s %s: a free minimum is not 2' %
                                     (h.name, s))
                out.append((s, ones))
    return out


def sphere_d(built, t):
    """D of a triangulated sphere with t + 2 vertices: the largest
    degree sum of an edge's two ends. ValueError otherwise."""
    edges, triangles = built
    if len(edges) != 3 * t or len(triangles) != 2 * t:
        raise ValueError('not %d vertices' % (t + 2))
    if not tfn.is_sphere(edges, triangles):
        raise ValueError('not a triangulated sphere')
    return tfn.largest_sum(edges)


def best_nerve(h, s, ones):
    """The largest D over the part's simplicial choices of diagonals,
    as voldet_twist_six.best_nerve takes it; None when none is."""
    ds = [sphere_d(built, len(h.edges))
          for _, built in tfn.choices(h, s, ones) if built is not None]
    return max(ds) if ds else None


def d_range(t):
    """The values D can take at t: an edge's two ends have degree 3 or
    more each, and a vertex of a triangulation with t + 2 vertices has
    degree at most t + 1. The nerve bound 2(6t - 2 - D)G holds at any
    of them."""
    return range(6, 2 * t + 3)


# ---------------------------------------------------------------- trees


def held(tree, s, ones):
    """The free edges whose sizes are in the tree's term: a bundle on
    the tree, a path off it."""
    return frozenset(e for e in range(len(s))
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
            for e in range(len(s)) if e not in ones)))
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


@functools.lru_cache(maxsize=None)
def least_tau(classes, sizes):
    """An integer lower bound on tau over every placement of the free
    sizes (descending) on the part's free edges, as
    voldet_twist_six_sp.least_tau: each class of p trees gives at least
    p prod a_e^(m_e/p), least with the largest size on the smallest
    exponent, floored."""
    out = 0
    for p, ms in classes:
        x = p**p
        for m, k in zip(ms, sizes):
            x *= k**m
        out += iroot(x, p)
    return out


# ------------------------------------------------------------ multisets


@functools.lru_cache(maxsize=None)
def critical(t, n_ones):
    """The free sizes (descending) of the critical rows of a part with
    n_ones single crossings: each size from 2 to TOP with c >= 17, and
    those with c = 17 and a size above TOP."""
    box_only('critical')
    k = t - n_ones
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
    """Adams's bigon-chain bound at the sizes, its upper end."""
    return k4.bcb_upper(full, catalan)


@functools.lru_cache(maxsize=None)
def bcb_floor(capped, catalan):
    """The least k found with BCB's upper end below the lower end of
    2 pi log k, at sizes capped (each size above TOP written as TOP,
    which leaves BCB unchanged). Every tau >= k then has 2 pi log tau
    above BCB. Found by doubling and bisection."""
    upper = bcb(capped, catalan)
    hi = 2
    while not upper < log_lo(hi):
        hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if upper < log_lo(mid) else (mid, hi)
    return hi


def decide(lo, full, b, catalan):
    """'nerve', 'BCB' or None, for tau >= lo at sizes full: the nerve
    bound when lo is above B(D), BCB when lo is at or above BCB's floor
    at these sizes."""
    if lo > b:
        return 'nerve'
    capped = tuple(sorted(min(k, TOP) for k in full))
    if lo >= bcb_floor(capped, catalan):
        return 'BCB'
    return None


def checked(a):
    """a, refused before anything is computed when c < 17."""
    if sum(a) < CMIN:
        raise ValueError('c = %d: below %d' % (sum(a), CMIN))
    return a


def placements(s, ones, free):
    """Every distinct placement of the free sizes, as size vectors."""
    box_only('placements')
    slots = [e for e in range(len(s)) if e not in ones]
    for order in sorted(set(itertools.permutations(free))):
        a = [1] * len(s)
        for e, k in zip(slots, order):
            a[e] = k
        yield tuple(a)


def terms_of(h, s, ones):
    """For each spanning tree, the free edges whose sizes its term
    holds."""
    return tuple(tuple(sorted(held(tree, s, ones)))
                 for tree in vlt.spanning_trees(h))


def tau_of(terms, a):
    """tau at sizes a, as voldet_low_twist.tau: the sum of the trees'
    terms."""
    out = 0
    for term in terms:
        x = 1
        for e in term:
            x *= a[e]
        out += x
    return out


def settle(terms, s, ones, free, b, catalan, seen, most=MOST):
    """(rows taken, rows left, cut) for one cell: every placement of
    the free sizes, and above each undecided row the rows with one size
    of TOP or more raised by one. A row is left when neither the nerve
    bound nor BCB decides it at its exact tau; left rows are (a, tau).
    seen holds the part's rows already taken. The cell is cut, with
    rows above it not taken, when it takes more than MOST rows."""
    box_only('settle')
    todo, taken, left = list(placements(s, ones, free)), 0, []
    while todo:
        if taken >= most:
            return taken, left, True
        a = todo.pop()
        if a in seen:
            continue
        seen.add(a)
        taken += 1
        tau = tau_of(terms, checked(a))
        if decide(tau, tuple(sorted(a)), b, catalan) is None:
            left.append((a, tau))
            todo += [a[:e] + (a[e] + 1, ) + a[e + 1:]
                     for e in range(len(a)) if a[e] >= TOP]
    return taken, left, False


# --------------------------------------------------------------- report


def class_lines(h, catalan, b_of, failures, left, budget=None):
    """The route on one map: (lines, parts, tally). budget holds the
    rows the run may still take, in a one-item list."""
    box_only('class_lines')
    t = len(h.edges)
    parts = parts_of(h)
    d_tally, tally = collections.Counter(), collections.Counter()
    tight, budget = None, [BUDGET] if budget is None else budget
    for s, ones in parts:
        d = best_nerve(h, s, ones)
        d_tally[d] += 1
        if d not in b_of:
            failures.append('%s %s ones %s: D = %s is off the range' %
                            (h.name, s, ones, d))
            continue
        b = b_of[d]
        bound_a = classes_of(h, s, ones, by_degree=False)
        bound_b = classes_of(h, s, ones)
        terms, seen = terms_of(h, s, ones), set()
        for free in critical(t, len(ones)):
            full = tuple(sorted(free + (1, ) * len(ones)))
            lo = max(least_tau(bound_a, free), least_tau(bound_b, free))
            tally['cells'] += 1
            by = decide(lo, full, b, catalan)
            if by is None:
                taken, more, cut = settle(terms, s, ones, free, b, catalan,
                                          seen, min(MOST, max(budget[0], 0)))
                budget[0] -= taken
                tally['cells to rows'] += 1
                tally['cells cut'] += cut
                tally['rows'] += taken
                tally['rows left'] += len(more)
                left += [(h.name, s, ones, a, tau, d, b) for a, tau in more]
                continue
            tally[by] += 1
            if by == 'BCB':
                floor = bcb_floor(tuple(sorted(min(k, TOP) for k in full)),
                                  catalan)
                if tight is None or F(lo, floor) < tight[0]:
                    tight = F(lo, floor), s, ones, free, lo, floor
    lines = [
        '%s: vertex degrees %s, faces %s, spanning trees %d' % (
            (h.name, ) + shape(h) + (len(vlt.spanning_trees(h)), )),
        '  edges %s' % ' '.join('%d-%d' % edge for edge in h.edges),
        '  rotation %s' % ' | '.join(
            ' '.join('%d%s' % (e, '+-'[end]) for e, end in darts)
            for darts in h.rot),
        '  twist-reduced parts %d; their D: %s' % (
            len(parts), dict(sorted(d_tally.items()))),
        '  critical cells %d; the two bounds decide: nerve %d, BCB %d; '
        'taken row by row %d: rows %d, left %d, cells cut %d' % (
            tally['cells'], tally['nerve'], tally['BCB'],
            tally['cells to rows'], tally['rows'], tally['rows left'],
            tally['cells cut']),
    ]
    if tight:
        lines.append(
            '  tightest BCB cell %s ones %s sizes %s (c = %d): tau >= %d '
            'against BCB\'s floor %d' % (
                tight[1], tight[2], ''.join(map(str, tight[3])),
                len(tight[2]) + sum(tight[3]), tight[4], tight[5]))
    return lines, parts, tally


class Lines(list):
    """A list of lines that also hands each new line to emit, so that
    a run cut short has printed what it finished."""

    def __init__(self, emit=None):
        super().__init__()
        self.emit = emit

    def append(self, line):
        super().append(line)
        if self.emit:
            self.emit(line)

    def __iadd__(self, more):
        for line in more:
            self.append(line)
        return self


def run_level(maps, edges, catalan, pi, ctx, failures, cells=True,
              emit=None):
    """(lines, totals, left) for the maps with this many edges."""
    groups, summary, more = level_check(maps, edges)
    failures += more
    lines = Lines(emit)
    lines.append(
        'E = %d: sensed maps %d, up to mirror image %d, classes up to '
        'duality and mirror image %d, rootings %d (Tutte: %d)' % (
            edges, summary['sensed'], summary['unsensed'],
            summary['classes'], summary['rootings'], tsm.tutte(edges)))
    totals, left, budget = collections.Counter(), [], [BUDGET]
    if not cells:
        return lines, totals, left
    b_of = {d: vt6.threshold(edges, d, catalan, pi, ctx)[0]
            for d in d_range(edges)}
    lines.append('t = %d: B(D) for D = %d to %d: %s' % (
        edges, min(b_of), max(b_of),
        ', '.join(str(b_of[d]) for d in sorted(b_of))))
    counts = []
    for group in groups:
        h = maps[group[0]]
        more, parts, tally = class_lines(h, catalan, b_of, failures, left,
                                         budget)
        lines.append('class of %s (%d sensed maps: %s)' % (
            h.name, len(group), ', '.join(maps[i].name for i in group)))
        lines += more
        totals.update(tally)
        totals['parts'] += len(parts)
        counts.append(len(parts))
        others = {len(parts_of(maps[i])) for i in group[1:]}
        if others - {len(parts)}:
            failures.append('%s: a dual or a mirror image has another '
                            'number of parts' % h.name)
    lines.append(
        't = %d: classes %d, parts %d, cells %d; the two bounds decide %d '
        '(nerve %d, BCB %d); taken row by row %d: rows %d, left %d, cells '
        'cut %d' % (
            edges, len(groups), totals['parts'], totals['cells'],
            totals['nerve'] + totals['BCB'], totals['nerve'], totals['BCB'],
            totals['cells to rows'], totals['rows'], totals['rows left'],
            totals['cells cut']))
    want = CONTROL.get(edges)
    if want:
        got = {'parts': tuple(sorted(counts)), 'cells': totals['cells'],
               'cells to rows': totals['cells to rows'],
               'rows left': totals['rows left']}
        if got != want:
            failures.append('the control at t = %d: %s, not %s' %
                            (edges, got, want))
        lines.append('control at t = %d agrees with the T_J = %d pages: %s'
                     % (edges, edges, got == want))
    return lines, totals, left


def left_line(row):
    name, s, ones, a, tau, d, b = row
    return ('left: %s %s ones %s sizes %s (c = %d): tau %d, D = %d, '
            'B(D) = %d' % (name, s, ones, ','.join(map(str, a)), sum(a),
                           tau, d, b))


def write_rows(path, left):
    """The rows left, one a line, tab-separated under COLUMNS."""
    with open(path, 'w') as f:
        f.write('\t'.join(COLUMNS) + '\n')
        for name, s, ones, a, tau, d, b in left:
            f.write('%s\t%s\t%s\t%s\t%d\t%d\t%d\t%d\n' % (
                name, s, ','.join(map(str, ones)) or '-',
                ','.join(map(str, a)), sum(a), tau, d, b))


def report(t=T, control=T - 1, limit=200, outfile=None, emit=None):
    """(lines, failures). emit, if given, takes each line as it is
    made."""
    box_only('report')
    ctx = tfn.init_context()
    pi, catalan = tfn.pi_of(ctx), tfn.catalan_ramanujan(ctx)
    lines, failures = Lines(emit), []
    levels = init_levels(t)
    for edges in range(3, t + 1):
        more, totals, left = run_level(
            levels[edges], edges, catalan, pi, ctx, failures,
            cells=edges in (control, t), emit=emit)
        list.extend(lines, more)
    cut = totals['cells cut']
    lines.append('critical multisets at t = %d by single crossings: %s' % (
        t, ', '.join('%d: %d' % (k, len(critical(t, k)))
                     for k in range(t))))
    lines += [left_line(row) for row in left[:limit]]
    if len(left) > limit:
        lines.append('left: %d more rows not printed' % (len(left) - limit))
    if outfile:
        write_rows(outfile, left)
    by_c = collections.Counter(sum(row[3]) for row in left)
    lines.append('rows left by c: %s' % (', '.join(
        '%d: %d' % kv for kv in sorted(by_c.items())) or 'none'))
    lines.append('T_J = %d, rows at c >= 17 that neither the nerve bound '
                 'nor BCB decides: %d; cells cut, with rows above them not '
                 'taken: %d' % (t, len(left), cut))
    lines.append('T_J = %d, every row at c >= 17: the nerve bound or BCB '
                 'decides it: %s' % (t, not left and not cut
                                     and not failures))
    return lines, failures


def main():
    p = argparse.ArgumentParser(
        description='T_J = t at c >= 17 by the T_J = 6 route on every '
        'plane map with t edges (Linux only).')
    p.add_argument('-t', '--twists', type=int, default=T,
                   help='the number of twist regions (default 7)')
    p.add_argument('-c', '--control', type=int, default=T - 1,
                   help='the number of edges the control runs at '
                   '(default 6)')
    p.add_argument('-l', '--limit', type=int, default=200,
                   help='the most undecided rows printed (default 200)')
    p.add_argument('-o', '--outfile',
                   help='write every undecided row here, one a line')
    args = p.parse_args()
    _, failures = report(args.twists, args.control, args.limit,
                         args.outfile, emit=lambda line: print(line,
                                                               flush=True))
    for failure in failures:
        print('FAIL: ' + failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
