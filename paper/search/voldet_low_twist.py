"""the T_J = 1 job: Vol-Det on alternating knots of twist number at most 4.

"The plan" below means the working notes behind the paper. A prime, twist-reduced alternating
diagram D with t twist regions has a checkerboard graph G that is a
plane multigraph H with t edges, each edge e replaced by a bundle of
a[e] parallel edges (s[e] = 'b') or a path of a[e] edges (s[e] = 'p')
(the plan's step 5). Its twist regions are maximal, so no two classes
share a bigon: the configuration is merge-free. For t = 2, 3 and 4 the
job lists every merge-free (H, s, a) with c = sum(a) >= 17 and tau(G)
<= B_t = floor(xi^(t - 1)), xi = exp(5 v3 / pi), builds each diagram
from G, checks it, certifies its volume inside SageMath and decides
vol < 2 pi log tau. A single crossing (a[e] = 1) is listed once, as a
bundle. Without the merge-free rule the list would hold every split of
a bond or a cycle, about 10^7 configurations (an all-bundle 4-bond has
tau = sum(a)).

Each row carries the tangles of its pretzel diagram (0 when it is not
one). Burton checked every alternating pretzel link of at most 13
tangles, so the counts give the other knots separately, as new. The enumeration prints its counts by t beside
PREDICTED, zero at t = 2 and 3, and exits 1 on a miss.

The listing and the decided file each end with a footer, FOOTER and
their row count, so a stage cut before its end is seen. decide refuses
a listing without its footer, and counts claims the statement only when
the decided rows are the whole listing, each configuration once, and
never for a dry pass.

Subcommands:
  case       one configuration's diagram and checks; on macOS only
             outside the pool and the workload (c >= 17, tau > 127)
  enumerate  the workload: every configuration, with counts (Linux only)
  decide     certified volumes and decisions of a whole listing (box
             only)
  counts     a decided file's decisions counted by t and bound to the
             listing (Linux only)

usage: voldet_low_twist.py [-h] {case,enumerate,decide,counts} ...
"""
# Standard Library
import argparse
import collections
import functools
import itertools
import math
import multiprocessing
import sys
import time

V3 = 1.0149416064096536  # the regular ideal tetrahedron's volume
XI = math.exp(5 * V3 / math.pi)  # 2 pi log xi = 10 v3 (plan, step 3)
BOUNDS = {t: math.floor(XI**(t - 1)) for t in (2, 3, 4)}  # 5, 25, 127
CMIN = 17  # CKP's computation covers c <= 16; the pool and F16 lie there
MAC_TAU = max(BOUNDS.values())  # a macOS case needs tau above this
# Randomized triangulations tried after the first. An earlier run tried 8
# and left one knot configuration uncertified (the plan's "Next").
TRIES = 64
GEOMETRIC = 'all tetrahedra positively oriented'  # SnapPy's solution type
# Merge-free configurations with c >= CMIN, from the definition alone:
# tau >= c at t = 2 and tau >= 2c - 3 at t = 3 (the plan's predictions).
PREDICTED = {2: 0, 3: 0}
BURTON_TANGLES = 13  # Burton's pretzel computation (1704.02344, p. 18)
COLUMNS = ('t', 'h', 's', 'a', 'c', 'tau', 'components', 'twists', 'kind',
           'pretzel', 'checks', 'tries', 'vol_lo', 'vol_hi', 'rhs',
           'decision')

H = collections.namedtuple('H', 'name n edges rot')
H.__doc__ = """A plane multigraph: n vertices, edges as (tail, head) and,
for each vertex, its darts (edge, end) counterclockwise; end 0 is the
edge's tail and end 1 its head."""

# The arms of the crossing on edge e, drawn from its tail (west) to its
# head (east): UL and LL at the tail, above and below e; UR and LR at
# the head. Counterclockwise from north-east they run UR, UL, LL, LR.
CCW = ('UR', 'UL', 'LL', 'LR')
OPP = {'UL': 'LR', 'LR': 'UL', 'LL': 'UR', 'UR': 'LL'}

# ---------------------------------------------------------- the graphs


def init_bond(k):
    """k parallel edges between two vertices."""
    rot = (tuple((e, 0) for e in range(k)),
           tuple((e, 1) for e in reversed(range(k))))
    return H('%d-bond' % k, 2, ((0, 1), ) * k, rot)


def init_cycle(k):
    """A cycle of k >= 3 edges."""
    edges = tuple((v, (v + 1) % k) for v in range(k))
    rot = tuple(((v, 0), ((v - 1) % k, 1)) for v in range(k))
    return H('%d-cycle' % k, k, edges, rot)


def init_doubled():
    """The triangle with one edge doubled. e0 and e1 run from 0 to 1 and
    bound a bigon face; e2 runs from 1 to 2 and e3 from 2 to 0."""
    edges = ((0, 1), (0, 1), (1, 2), (2, 0))
    rot = (((0, 0), (1, 0), (3, 1)), ((1, 1), (0, 1), (2, 0)),
           ((2, 1), (3, 0)))
    return H('doubled-triangle', 3, edges, rot)


def init_hs(t):
    """The plan's step 5: the loopless 2-connected plane multigraphs with
    t edges, one embedding each."""
    return {
        2: (init_bond(2), ),
        3: (init_bond(3), init_cycle(3)),
        4: (init_bond(4), init_cycle(4), init_doubled()),
    }[t]


def init_h(name):
    for t in BOUNDS:
        for h in init_hs(t):
            if h.name == name:
                return h
    raise ValueError('no graph %r' % name)


def faces(g):
    """The face boundaries of a plane multigraph, as lists of darts."""
    where = {}
    for v, darts in enumerate(g.rot):
        for i, d in enumerate(darts):
            where[d] = v, i
    seen, out = set(), []
    for start in sorted(where):
        face, d = [], start
        while d not in seen:
            seen.add(d)
            face.append(d)
            w, i = where[(d[0], 1 - d[1])]
            d = g.rot[w][(i + 1) % len(g.rot[w])]
        if face:
            out.append(face)
    return out


def substitute(h, s, a):
    """G: each edge e of H becomes a bundle of a[e] parallel edges, in
    order at the tail and reversed at the head so that neighbours bound
    bigons (s[e] = 'b'), or a path of a[e] edges (s[e] = 'p')."""
    edges, n = [], h.n
    first, last, inner = {}, {}, {}
    for e, ((u, v), kind, k) in enumerate(zip(h.edges, s, a)):
        ids = list(range(len(edges), len(edges) + k))
        if kind == 'b':
            edges += [(u, v)] * k
            first[e] = [(x, 0) for x in ids]
            last[e] = [(x, 1) for x in reversed(ids)]
        elif kind == 'p':
            chain = [u] + list(range(n, n + k - 1)) + [v]
            n += k - 1
            edges += list(zip(chain, chain[1:]))
            first[e], last[e] = [(ids[0], 0)], [(ids[-1], 1)]
            for j, w in enumerate(chain[1:-1]):
                inner[w] = ((ids[j], 1), (ids[j + 1], 0))
        else:
            raise ValueError('s holds b or p, not %r' % kind)
    rot = [()] * n
    for v, darts in enumerate(h.rot):
        rot[v] = tuple(x for e, end in darts
                       for x in (first[e] if end == 0 else last[e]))
    for w, darts in inner.items():
        rot[w] = darts
    return H(h.name, n, tuple(edges), tuple(rot))


def is_torus(g):
    """G a bond or a cycle: the standard (2, n) torus diagram."""
    return g.n == 2 or all(len(darts) == 2 for darts in g.rot)


def nonseparable(g):
    """G loopless and 2-connected, with at least two edges: its diagram
    is reduced and prime, so sum(a) is the knot's crossing number (the
    plan's step 8)."""
    if len(g.edges) < 2 or any(u == v for u, v in g.edges):
        return False
    near = collections.defaultdict(set)
    for u, v in g.edges:
        near[u].add(v)
        near[v].add(u)

    def connected(keep):
        start = min(keep)
        seen, todo = {start}, [start]
        while todo:
            for y in near[todo.pop()] & keep - seen:
                seen.add(y)
                todo.append(y)
        return seen == keep

    every = set(range(g.n))
    return connected(every) and all(
        connected(every - {x}) for x in every if g.n > 2)


def pretzel_tangles(h, s, a):
    """The tangles of the configuration's pretzel diagram, 0 when it is
    not one. On a bond each path is one tangle and a bundle of a[e]
    parallel edges is a[e] one-crossing tangles; on a cycle each bundle
    is one tangle and a path of a[e] edges is a[e] one-crossing tangles.
    Burton counts each tangle as a twist region: his Figure 5.1 is P(1,
    2, 4, 3, 4)."""
    if h.n == 2:
        return sum(1 if kind == 'p' else k for kind, k in zip(s, a))
    if all(len(darts) == 2 for darts in h.rot):
        return sum(1 if kind == 'b' else k for kind, k in zip(s, a))
    return 0


def twist_regions(g):
    """The diagram's twist regions, counted on G: two crossings (edges)
    that bound a 2-gon face or meet at a vertex of degree 2 share a
    bigon, and crossings joined by bigons form one region."""
    parent = list(range(len(g.edges)))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for face in faces(g):
        if len(face) == 2:
            parent[find(face[0][0])] = find(face[1][0])
    for darts in g.rot:
        if len(darts) == 2:
            parent[find(darts[0][0])] = find(darts[1][0])
    return len({find(e) for e in range(len(g.edges))})


def forced_merge(h, s):
    """Classes that share a bigon whatever a is: two bundles on a 2-gon
    face of H, or two paths at a vertex of degree 2. A path has a[e] >= 2
    (a single crossing is listed as a bundle)."""
    for face in faces(h):
        if len(face) == 2 and all(s[e] == 'b' for e, _ in face):
            return True
    return any(
        len(darts) == 2 and all(s[e] == 'p' for e, _ in darts)
        for darts in h.rot)


def minimums(h, s):
    """The least a[e] of a merge-free configuration: 2 for a path, and 2
    for a bundle at a vertex of degree 2 whose other edge is a path (one
    crossing there would make the vertex a bigon)."""
    low = [2 if kind == 'p' else 1 for kind in s]
    for darts in h.rot:
        if len(darts) == 2:
            (e, _), (f, _) = darts
            for x, y in ((e, f), (f, e)):
                if s[x] == 'b' and s[y] == 'p':
                    low[x] = 2
    return tuple(low)


# --------------------------------------------------------------- counts


def bareiss(m):
    """The exact determinant of a square integer matrix (fraction-free
    elimination; every division is exact)."""
    a = [list(row) for row in m]
    n = len(a)
    sign, prev = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k]), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1] if n else 1


@functools.lru_cache(maxsize=None)
def spanning_trees(h):
    """H's spanning trees, as frozensets of edge indices."""
    out = []
    for subset in itertools.combinations(range(len(h.edges)), h.n - 1):
        parent = list(range(h.n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        for e in subset:
            u, v = (find(x) for x in h.edges[e])
            if u == v:
                break
            parent[u] = v
        else:
            out.append(frozenset(subset))
    return tuple(out)


def tau(h, s, a):
    """tau(G) summed over H's spanning trees: a bundle contributes a[e]
    when its edge is in the tree, a path a[e] when it is out (the plan's
    step 6). Nonnegative coefficients: tau rises in each a[e]."""
    out = 0
    for tree in spanning_trees(h):
        term = 1
        for e, (kind, k) in enumerate(zip(s, a)):
            if (e in tree) == (kind == 'b'):
                term *= k
        out += term
    return out


def kirchhoff(g, det=bareiss):
    """tau(G) by the matrix-tree theorem."""
    lap = [[0] * g.n for _ in range(g.n)]
    for u, v in g.edges:
        lap[u][u] += 1
        lap[v][v] += 1
        lap[u][v] -= 1
        lap[v][u] -= 1
    return det([row[1:] for row in lap[1:]])


# -------------------------------------------------------------- diagram


def corners(g):
    """The diagram's edges, one per corner of G: the corner after dart
    (e, end) and before the next dart (f, fend) joins e's over arm there
    (UL at a tail, LR at a head) to f's under arm (LL at a tail, UR at
    a head). Returned as a map from each arm to the arm it meets."""
    link = {}
    for darts in g.rot:
        for i, (e, end) in enumerate(darts):
            f, fend = darts[(i + 1) % len(darts)]
            x = (e, 'UL' if end == 0 else 'LR')
            y = (f, 'LL' if fend == 0 else 'UR')
            link[x], link[y] = y, x
    return link


def pd_code(g):
    """The alternating diagram of G as a KnotTheory PD code, and its
    number of components.

    Labels run consecutively along each component. Each crossing lists
    its incoming under label first, then the others counterclockwise.
    The over strand is UL-LR at every crossing, and every corner joins
    an over arm to an under arm, so the diagram alternates.
    """
    link = corners(g)
    label, incoming = {}, set()
    unseen, n, comps = set(link), 0, 0
    while unseen:
        start = arm = min(unseen)  # leave a crossing by this arm
        comps += 1
        while True:
            n += 1
            nxt = link[arm]
            label[arm] = label[nxt] = n
            incoming.add(nxt)
            unseen -= {arm, nxt}
            arm = (nxt[0], OPP[nxt[1]])
            if arm == start:
                break
    pd = []
    for e in range(len(g.edges)):
        i = CCW.index('LL' if (e, 'LL') in incoming else 'UR')
        pd.append(tuple(label[(e, CCW[(i + j) % 4])] for j in range(4)))
    return pd, comps


def alternates(pd):
    """Every diagram edge joins an under passage to an over passage. A
    PD entry is (under in, over, under out, over), KnotTheory's X[i, j,
    k, l]."""
    roles = collections.defaultdict(list)
    for under_in, over_a, under_out, over_b in pd:
        for x in (under_in, under_out):
            roles[x].append('u')
        for x in (over_a, over_b):
            roles[x].append('o')
    return all(sorted(r) == ['o', 'u'] for r in roles.values())


def pd_components(pd):
    """Components read from the PD alone, joining each crossing's under
    labels and its over labels."""
    parent = {x: x for c in pd for x in c}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for under_in, over_a, under_out, over_b in pd:
        parent[find(under_in)] = find(under_out)
        parent[find(over_a)] = find(over_b)
    return len({find(x) for x in parent})


def coloring_det(pd, det=bareiss):
    """det(K) from the PD alone: the coloring matrix (a crossing's row
    is 2 over - under in - under out, over the diagram's arcs) with one
    row and one column struck."""
    parent = {x: x for c in pd for x in c}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for under_in, over_a, under_out, over_b in pd:
        parent[find(over_a)] = find(over_b)
    col = {a: n for n, a in enumerate(sorted({find(x) for x in parent}))}
    assert len(col) == len(pd), 'arcs and crossings differ'
    rows = []
    for under_in, over_a, under_out, over_b in pd:
        row = [0] * len(col)
        row[col[find(over_a)]] += 2
        row[col[find(under_in)]] -= 1
        row[col[find(under_out)]] -= 1
        rows.append(row)
    return abs(det([row[1:] for row in rows[1:]]))


def checks_of(h, s, a, det=bareiss):
    """A configuration's exact checks, each True when it holds."""
    g = substitute(h, s, a)
    pd, comps = pd_code(g)
    want = tau(h, s, a)
    darts = [(e, end) for e in range(len(g.edges)) for end in (0, 1)]
    return g, pd, comps, want, {
        'darts': sorted(d for r in g.rot for d in r) == darts and all(
            g.edges[e][end] == x for x, r in enumerate(g.rot)
            for e, end in r),
        'planar': g.n - len(g.edges) + len(faces(g)) == 2,
        'nonseparable': nonseparable(g),
        'kirchhoff': kirchhoff(g, det) == want,
        'crossings': len(pd) == sum(a),
        'labels': sorted(x for c in pd for x in c) == sorted(
            list(range(1, 2 * len(pd) + 1)) * 2),
        'alternating': alternates(pd),
        'components': pd_components(pd) == comps,
        'coloring': coloring_det(pd, det) == want,
    }


def mac_guard(h, s, a):
    """On macOS a case must lie outside the pool and the workload: at
    least CMIN crossings, checked before anything else is computed, and
    tau above every t's bound."""
    if sys.platform != 'darwin':
        return
    if sum(a) < CMIN:
        raise RuntimeError('macOS case inside the pool: c = %d' % sum(a))
    if tau(h, s, a) <= MAC_TAU:
        raise RuntimeError('macOS case inside the workload: tau <= %d' %
                           MAC_TAU)


# ---------------------------------------------------------- the workload


def fills(h, s, bound, low):
    """Every a >= low with tau(h, s, a) <= bound, in lexicographic order.
    tau rises in each a[e] and is at least a[e] (the plan's step 6), so a
    prefix whose tau with the rest at their least exceeds the bound ends
    its branch, and no a[e] exceeds the bound."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: fills')
    t = len(h.edges)

    def grow(prefix):
        k = len(prefix)
        if k == t:
            yield tuple(prefix)
            return
        rest = list(low[k + 1:])
        x = low[k]
        while x <= bound and tau(h, s, prefix + [x] + rest) <= bound:
            yield from grow(prefix + [x])
            x += 1

    yield from grow([])


def candidates(t, bound, cmin):
    """Every merge-free (H, s, a) with t edges, tau <= bound and c >=
    cmin: the s that force a merge are skipped, a starts at its least,
    and each leaf is kept when G has exactly t twist regions."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: candidates')
    for h in init_hs(t):
        for s in itertools.product('bp', repeat=t):
            s = ''.join(s)
            if forced_merge(h, s):
                continue
            for a in fills(h, s, bound, minimums(h, s)):
                if sum(a) >= cmin and twist_regions(substitute(h, s,
                                                               a)) == t:
                    yield t, h.name, s, a


def configs(cmin=CMIN):
    """The workload: every merge-free (t, H, s, a) with t = 2, 3 and 4,
    tau <= B_t and c = sum(a) >= cmin."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: configs')
    for t in sorted(BOUNDS):
        yield from candidates(t, BOUNDS[t], cmin)


def certify(link, bits):
    """Certified hyperbolicity and volume interval of a link's exterior,
    retried on randomized triangulations (as kvflabels.verify_one): the
    first and up to TRIES more. One whose solution type is not GEOMETRIC
    cannot verify, so it is passed over; each other is verified at bits,
    then at 4 * bits. Returns the interval, the index of the
    triangulation and the precision. When none certifies, the error
    names the last failure and the solution types met."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: certify')
    err, seen = None, collections.Counter()
    for tries in range(TRIES + 1):
        m = link.exterior()
        if tries:
            m.randomize()
        kind = m.solution_type()
        seen[kind] += 1
        if kind != GEOMETRIC:
            err = kind
            continue
        for b in (bits, 4 * bits):
            try:
                if m.verify_hyperbolicity(bits_prec=b)[0]:
                    return m.volume(verified=True, bits_prec=b), tries, b
                err = 'hyperbolicity not verified at %d bits' % b
            except Exception as e:  # a failed certificate: try another
                err = '%r at %d bits' % (e, b)
    raise RuntimeError('not certified: %s; solution types: %s' %
                       (err, ', '.join('%s %d' % kv
                                       for kv in sorted(seen.items()))))


def exact_row(t, name, s, a, det=bareiss):
    """A configuration's row before any volume: its exact checks, the
    merge-free check among them, and its kind, with the decision of a
    link or a torus knot. A torus diagram's G is a bond or a cycle, one
    twist region, so a torus row fails merge_free: the workload has
    none. Returns the row, the PD code and the checks; decide_one adds
    a prime knot's SnapPy checks, volume and decision on the box."""
    h = init_h(name)
    mac_guard(h, s, a)
    g, pd, comps, want, checks = checks_of(h, s, a, det)
    twists = twist_regions(g)
    checks['merge_free'] = twists == t == len(h.edges)
    row = dict(t=t, h=name, s=s, a=','.join(map(str, a)), c=sum(a),
               tau=want, components=comps, twists=twists,
               pretzel=pretzel_tangles(h, s, a), tries='', vol_lo='',
               vol_hi='', rhs=repr(2 * math.pi * math.log(want)),
               decision='')
    if comps > 1:
        row['kind'], row['decision'] = 'link', 'not a knot'
    elif is_torus(g):
        row['kind'], row['decision'] = 'torus', 'not hyperbolic'
    else:
        row['kind'] = 'prime'
    return row, pd, checks


def checks_cell(checks):
    """A row's checks cell: 'ok', or the failed checks by name."""
    bad = sorted(k for k, ok in checks.items() if not ok)
    return 'ok' if not bad else 'FAILED ' + ','.join(bad)


def decide_one(t, name, s, a, bits):
    """One configuration's row: its checks, its certified volume and the
    decision of vol < 2 pi log tau, made in interval arithmetic."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: decide_one')
    # Third Party
    import snappy
    from sage.all import ZZ, RealField, matrix

    def sage_det(m):
        return int(matrix(ZZ, m).det()) if m else 1

    row, pd, checks = exact_row(t, name, s, a, sage_det)
    want = row['tau']
    if row['kind'] == 'prime':
        link = snappy.Link(pd)
        checks['snappy_crossings'] = len(link.crossings) == sum(a)
        checks['snappy_alternating'] = bool(link.is_alternating())
        checks['snappy_det'] = int(link.determinant()) == want
        try:
            vol, tries, b = certify(link, bits)
        except RuntimeError as e:
            row['decision'] = 'undecided: %s' % e
        else:
            # The triangulation's index, and its precision when not bits.
            row['tries'] = (tries if b == bits else
                            '%d at %d bits' % (tries, b))
            r = vol.parent()
            rhs = 2 * r.pi() * r(want).log()
            down, up = RealField(53, rnd='RNDD'), RealField(53, rnd='RNDU')
            row['vol_lo'] = repr(float(down(vol.lower())))
            row['vol_hi'] = repr(float(up(vol.upper())))
            if vol.upper() < rhs.lower():
                row['decision'] = 'holds'
            elif vol.lower() >= rhs.upper():
                row['decision'] = 'fails'
            else:
                row['decision'] = 'undecided: interval meets 2 pi log tau'
    row['checks'] = checks_cell(checks)
    return row


def blank_row(t, name, s, a, kind, checks, decision):
    row = dict.fromkeys(COLUMNS, '')
    row.update(t=t, h=name, s=s, a=','.join(map(str, a)), c=sum(a),
               kind=kind, pretzel=pretzel_tangles(init_h(name), s, a),
               checks=checks, decision=decision)
    return row


def burton(row):
    """A row Burton's pretzel computation already decides."""
    return 0 < int(row['pretzel'] or 0) <= BURTON_TANGLES


def error_row(t, name, s, a, e):
    """The row of a configuration whose decision raised: its checks fail,
    so the statement is not proved while it stands."""
    return blank_row(t, name, s, a, 'error', 'FAILED error',
                     'error: %r' % e)


def decide_chunk(job):
    """Rows of one chunk; an error in one configuration is its own row,
    so no chunk is lost to it. A refusal is never a row: it is raised."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: decide_chunk')
    rows, bits = job
    out = []
    for t, name, s, a in rows:
        try:
            out.append(decide_one(t, name, s, a, bits))
        except Exception as e:  # recorded, never dropped
            if isinstance(e, RuntimeError) and str(e).startswith('Linux only'):
                raise
            out.append(error_row(t, name, s, a, e))
    return out


# ------------------------------------------------------------------ io

# The last line of a whole listing or decided file: FOOTER, a tab and
# its number of rows. A stage cut before its end leaves no footer.
FOOTER = '#complete'


def read_lines(path):
    """A file's lines; none when the file is missing (a stage that never
    wrote it)."""
    try:
        with open(path) as f:
            return f.readlines()
    except FileNotFoundError:
        return []


def footer(line):
    """The row count of a footer line, else None."""
    head, _, n = line.rstrip('\n').partition('\t')
    return int(n) if head == FOOTER and n.isdigit() else None


def parse_listing(lines):
    """enumerate's configurations (t, h, s, a) and its footer's count;
    the count is None when the footer is missing or a line is malformed
    or follows it."""
    out, total = [], None
    for line in lines:
        if not line.strip() or line.startswith('t\th\t'):
            continue
        if total is not None:
            return out, None
        total = footer(line)
        if total is not None:
            continue
        try:
            t, name, s, a = line.rstrip('\n').split('\t')
            out.append((int(t), name, s, tuple(int(x)
                                               for x in a.split(','))))
        except ValueError:
            return out, None
    return out, total


def key_of(row):
    """A decided row's configuration (t, h, s, a)."""
    return (int(row['t']), row['h'], row['s'],
            tuple(int(x) for x in row['a'].split(',')))


def parse_decided(lines):
    """decide's rows and its footer's count; the count is None when the
    footer is missing or a row is malformed or follows it."""
    out, total = [], None
    for line in lines:
        if not line.strip() or line.startswith('t\th\t'):
            continue
        if total is not None:
            return out, None
        total = footer(line)
        if total is not None:
            continue
        cells = line.rstrip('\n').split('\t')
        if len(cells) != len(COLUMNS):
            return out, None
        row = dict(zip(COLUMNS, cells))
        try:
            key_of(row)
        except ValueError:
            return out, None
        out.append(row)
    return out, total


def inventory(listed, ltotal, rows, dtotal, first=0):
    """Why the decided rows do not cover the enumeration, as notes; none
    when the listing ended with its footer and lists no configuration
    twice, the decided file ended with its footer, and its rows are the
    listing's configurations (its first `first`, a dry pass), each
    once. """
    notes = []
    if ltotal is None or ltotal != len(listed):
        notes.append('enumeration incomplete')
    if dtotal is None or dtotal != len(rows):
        notes.append('decided file incomplete')
    if len(set(listed)) != len(listed):
        notes.append('enumeration lists a configuration twice')
    want = collections.Counter(listed[:first] if first else listed)
    got = collections.Counter(key_of(r) for r in rows)
    missing = sum((want - got).values())
    extra = sum((got - want).values())
    if missing:
        notes.append('%d listed configurations not decided' % missing)
    if extra:
        notes.append('%d decided rows beyond the listing' % extra)
    return notes


def proved(listed, ltotal, rows, dtotal, first=0):
    """The statement's claim: a whole run, not a dry subset; no
    inventory note; every row's checks ok, so no error and no row not
    run; and every knot row holds."""
    return (not first and not inventory(listed, ltotal, rows, dtotal)
            and all(r['checks'] == 'ok' for r in rows)
            and all(r['decision'] == 'holds' for r in rows
                    if r['kind'] == 'prime'))


def tally(rows):
    """Counts by t: kinds, decisions, failed checks. Over the job's rows
    this is a statistic the job prints, so it takes the refusal."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: tally')
    out = collections.defaultdict(collections.Counter)
    for r in rows:
        t = int(r['t'])
        out[t]['rows'] += 1
        out[t]['kind ' + r['kind']] += 1
        out[t]['decision ' + r['decision'].split(':')[0]] += 1
        if r['kind'] == 'prime':
            out[t]['knots ' + ('burton' if burton(r) else 'new')] += 1
        if r['checks'] not in ('ok', 'not run'):
            out[t]['checks failed'] += 1
    return out


def cell(x):
    """A TSV cell: no tab or line break inside it."""
    return ' '.join(str(x).split())


# ----------------------------------------------------------------- cli


def run_case(args):
    h = init_h(args.graph)
    a = tuple(int(x) for x in args.counts.split(','))
    if len(args.types) != len(h.edges) or len(a) != len(h.edges):
        raise SystemExit('one type and one count per edge of %s' % h.name)
    mac_guard(h, args.types, a)
    g, pd, comps, want, checks = checks_of(h, args.types, a)
    print('graph %s types %s counts %s: c %d, tau %d, components %d, '
          'twist regions %d, torus %s, pretzel tangles %d' %
          (h.name, args.types, ','.join(map(str, a)), sum(a), want, comps,
           twist_regions(g), is_torus(g), pretzel_tangles(h, args.types, a)))
    for k, ok in checks.items():
        print('check %s %s' % (k, 'ok' if ok else 'FAILED'))
    if args.pd:
        print('pd %s' % pd)
    return 0 if all(checks.values()) else 1


def run_enumerate(args):
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_enumerate')
    count, pretzels = collections.Counter(), collections.Counter()
    with open(args.outfile, 'w') as f:
        f.write('t\th\ts\ta\n')
        for t, name, s, a in configs(args.cmin):
            f.write('%d\t%s\t%s\t%s\n' % (t, name, s, ','.join(map(str, a))))
            count[t, name] += 1
            n = pretzel_tangles(init_h(name), s, a)
            pretzels[t, 'burton' if 0 < n <= BURTON_TANGLES else 'new'] += 1
        f.write('%s\t%d\n' % (FOOTER, sum(count.values())))  # the end
    missed = []
    for t in sorted(BOUNDS):
        n = sum(v for k, v in count.items() if k[0] == t)
        note = ''
        if t in PREDICTED and args.cmin == CMIN:
            ok = n == PREDICTED[t]
            note = ' (predicted %d: %s)' % (PREDICTED[t],
                                           'met' if ok else 'MISSED')
            missed += [] if ok else [t]
        print('t %d bound %d configurations %d%s; Burton pretzels %d, '
              'new %d' % (t, BOUNDS[t], n, note, pretzels[t, 'burton'],
                          pretzels[t, 'new']))
        for name in sorted(k[1] for k in count if k[0] == t):
            print('  %s %d' % (name, count[t, name]))
    print('configurations %d' % sum(count.values()))
    return 1 if missed else 0


def run_decide(args):
    """Chunks over a pool of spawned workers; none is waited for past the
    wall budget, and every configuration not reached is listed. Only a
    whole listing is decided: one without its footer is refused."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_decide')
    todo, total = parse_listing(read_lines(args.infile))
    if total is None or total != len(todo):
        print('enumeration incomplete: nothing decided')
        return 1
    if args.first:
        todo = todo[:args.first]
    jobs = [(todo[i:i + args.chunk], args.bits)
            for i in range(0, len(todo), args.chunk)]
    t0 = time.time()
    deadline = t0 + 60 * args.minutes
    rows, missed = [], []
    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(args.workers) as pool:
        pending = [pool.apply_async(decide_chunk, (j, )) for j in jobs]
        for job, res in zip(jobs, pending):
            left = deadline - time.time()
            try:
                if left <= 0 and not res.ready():
                    raise multiprocessing.TimeoutError
                rows += res.get(timeout=max(left, 0.01))
            except multiprocessing.TimeoutError:
                missed += job[0]
            except Exception as e:  # a lost chunk: its rows are errors
                rows += [error_row(*x, e) for x in job[0]]
        pool.terminate()
    out = rows + [blank_row(*x, 'not run', 'not run', 'not run')
                  for x in missed]
    with open(args.outfile, 'w') as f:
        f.write('\t'.join(COLUMNS) + '\n')
        for r in out:
            f.write('\t'.join(cell(r[k]) for k in COLUMNS) + '\n')
        f.write('%s\t%d\n' % (FOOTER, len(out)))
    print('decided %d; not run %d; %.1f s' %
          (len(rows), len(missed), time.time() - t0))
    return 0 if not missed else 1


def run_counts(args):
    """The decisions counted by t and bound to the listing they decide.
    The line 'every knot configuration decided "holds": True' is printed
    only for a whole run whose inventory has no note and whose every
    knot holds, with no failed check and no row not run; a dry pass
    (-f) never prints it. Exit 1 when the inventory has a note."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_counts')
    listed, ltotal = parse_listing(read_lines(args.listing))
    rows, dtotal = parse_decided(read_lines(args.infile))
    for t, count in sorted(tally(rows).items()):
        print('t %d: %s' % (t, ', '.join('%s %d' % kv
                                          for kv in sorted(count.items()))))
    prime = [r for r in rows if r['kind'] == 'prime']
    holds = [r for r in prime if r['decision'] == 'holds']
    bad = [r for r in rows if r['checks'] not in ('ok', 'not run')]
    missed = [r for r in rows if r['decision'] == 'not run']
    print('knot configurations %d; holds %d; checks failed %d; not run %d'
          % (len(prime), len(holds), len(bad), len(missed)))
    new = [r for r in prime if not burton(r)]
    print('new knot configurations (not Burton pretzels) %d; holds %d' %
          (len(new), sum(r['decision'] == 'holds' for r in new)))
    for t, n in sorted(PREDICTED.items()):
        got = sum(int(r['t']) == t for r in prime)
        print('knot configurations at t %d: %d (predicted %d: %s)' %
              (t, got, n, 'met' if got == n else 'MISSED'))
    notes = inventory(listed, ltotal, rows, dtotal, args.first)
    first = min(args.first, len(listed))
    whole = ('the first %d listed configurations decided once' % first
             if args.first else 'every listed configuration decided once')
    print('inventory: listed %d, footer %s; decided %d, footer %s; %s' %
          (len(listed), ltotal, len(rows), dtotal,
           '; '.join(notes) or whole))
    if args.first:
        print('dry subset: the first %d of %d listed configurations; the '
              'statement is not claimed' % (first, len(listed)))
    elif proved(listed, ltotal, rows, dtotal):
        print('every knot configuration decided "holds": True')
    else:
        print('the statement is not proved')
    return 1 if notes else 0


def init_parser():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='verb', required=True)
    c = sub.add_parser('case', help='one configuration and its checks')
    c.add_argument('-g', '--graph', required=True,
                   help='2-bond, 3-bond, 3-cycle, 4-bond, 4-cycle or '
                   'doubled-triangle')
    c.add_argument('-t', '--types', required=True,
                   help='b (bundle) or p (path) for each edge, as bppb')
    c.add_argument('-a', '--counts', required=True,
                   help='a[e] for each edge, as 7,7,7')
    c.add_argument('-p', '--pd', action='store_true',
                   help='print the PD code')
    e = sub.add_parser('enumerate', help='the workload (Linux only)')
    e.add_argument('-c', '--cmin', type=int, default=CMIN,
                   help='least crossing number (default %d)' % CMIN)
    e.add_argument('-o', '--outfile', required=True)
    d = sub.add_parser('decide', help='certified decisions (Linux only)')
    d.add_argument('-i', '--infile', required=True,
                   help="enumerate's output")
    d.add_argument('-b', '--bits', type=int, default=53)
    d.add_argument('-c', '--chunk', type=int, default=20)
    d.add_argument('-w', '--workers', type=int, default=1)
    d.add_argument('-m', '--minutes', type=float, default=45,
                   help='no chunk is waited for past this wall budget')
    d.add_argument('-f', '--first', type=int, default=0,
                   help='only the first N configurations (the dry pass)')
    d.add_argument('-o', '--outfile', required=True)
    n = sub.add_parser('counts', help="a decided file's counts by t")
    n.add_argument('-i', '--infile', required=True,
                   help="decide's output")
    n.add_argument('-l', '--listing', required=True,
                   help="enumerate's output, the inventory to cover")
    n.add_argument('-f', '--first', type=int, default=0,
                   help='the dry pass: only the first N were decided')
    return ap


def main(argv=None):
    args = init_parser().parse_args(argv)
    return {
        'case': run_case,
        'enumerate': run_enumerate,
        'decide': run_decide,
        'counts': run_counts,
    }[args.verb](args)


if __name__ == '__main__':
    sys.exit(main())
