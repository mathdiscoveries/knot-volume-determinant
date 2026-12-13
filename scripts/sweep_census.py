"""sweep_census.py: measure the T_J = t elimination sweep for the Lean
kernel checker and cross-check it against the paper's tallies.

usage: python3 -I -B sweep_census.py [-t 7] [-i INPUT_DIR] [-o OUT.json]
           [-k DEPTH]

For every sensed loopless 2-connected plane map with t edges (grown as
voldet_twist_seven grows them), list:
- the rooted maps up to isomorphism (Tutte's count) and the depth of
  the heap-position code that tells the chosen roots apart;
- every merge-free labelling and every twist-reduced part, with the
  part's best nerve degree sum D and a witness (diagonal choice, edge);
- the tree-class signatures (bound A and bound B) and the critical
  cells, decided by the nerve bound, by BCB, or expanded row by row.
The tallies on one map per class up to duality and mirror image are
compared with the paper's (t = 7: 5,670 parts and 351,593 cells).
Standard library and the combinatorial sweep modules only.
"""
# Standard Library
import argparse
import collections
import itertools
import json
import os
import sys

TOP = 5
CMIN = 17


def load_sweep_modules(input_dir):
    sys.path.insert(0, input_dir)
    mods = {}
    for name in ('twist_five_nerves', 'twist_six_maps', 'voldet_low_twist',
                 'voldet_twist_six', 'voldet_twist_seven'):
        mods[name] = __import__(name)
    return mods


def init_levels(top, vt7, vlt):
    out = {2: [vlt.init_bond(2)]}
    for edges in range(3, top + 1):
        seen = {}
        for h in out[edges - 1]:
            for g in vt7.grown(h):
                seen.setdefault(vt7.key_of(g)[0], g)
        out[edges] = [
            seen[key]._replace(name='E%d.%02d' % (edges, i + 1))
            for i, key in enumerate(sorted(seen))]
    return out


def heap_code(sigma, root, size):
    """Positions P_0 = root, P_{2i+1} = sigma P_i, P_{2i+2} = alpha P_i;
    the code lists, for each position, the first index holding its
    dart. Invariant under rooted isomorphism."""
    pos = [root]
    for i in range(1, size):
        parent = pos[(i - 1) // 2]
        pos.append(sigma[parent] if i % 2 == 1 else parent ^ 1)
    return tuple(pos.index(d) for d in pos)


def orbit_min(perm, d):
    out, x = d, perm[d]
    while x != d:
        out = min(out, x)
        x = perm[x]
    return out


def map_data(m):
    """vertex of each dart, face of each dart, as orbit minima."""
    sigma, _ = m
    n = len(sigma)
    phi = [sigma[d ^ 1] for d in range(n)]
    vert = [orbit_min(sigma, d) for d in range(n)]
    face = [orbit_min(phi, d) for d in range(n)]
    return vert, face, phi


def forced_merge(m, s):
    sigma, _ = m
    vert, face, phi = map_data(m)
    n = len(sigma)
    for d in range(n):
        if face[d] == d and phi[phi[d]] == d and phi[d] != d:
            if s[d >> 1] == 'b' and s[phi[d] >> 1] == 'b':
                return True
        if vert[d] == d and sigma[sigma[d]] == d and sigma[d] != d:
            if s[d >> 1] == 'p' and s[sigma[d] >> 1] == 'p':
                return True
    return False


def minimums(m, s):
    sigma, _ = m
    n = len(sigma)
    low = [2 if x == 'p' else 1 for x in s]
    for d in range(n):
        if sigma[d] != d and sigma[sigma[d]] == d:
            e, f = d >> 1, sigma[d] >> 1
            if s[e] == 'b' and s[f] == 'p':
                low[e] = 2
    return low


def twist_reduced_pairwise(m, s, ones):
    """No two edges that may both be bundles with the same ends, and no
    two that may both be paths beside the same two faces."""
    vert, face, _ = map_data(m)
    t = len(s)
    ends = [frozenset((vert[2 * e], vert[2 * e + 1])) for e in range(t)]
    sides = [frozenset((face[2 * e], face[2 * e + 1])) for e in range(t)]
    canb = [s[e] == 'b' or e in ones for e in range(t)]
    canp = [s[e] == 'p' or e in ones for e in range(t)]
    for e, f in itertools.combinations(range(t), 2):
        if canb[e] and canb[f] and ends[e] == ends[f]:
            return False
        if canp[e] and canp[f] and sides[e] == sides[f]:
            return False
    return True


def nerve_best(m, s, ones):
    """(D, diag, edge) maximizing the degree sum of an edge of the nerve
    over choices of diagonals; degrees count corners and diagonals."""
    sigma, _ = m
    vert, face, _ = map_data(m)
    t, n = len(s), len(sigma)
    best = None
    ones = sorted(ones)
    for k in range(len(ones) + 1):
        for switched in itertools.combinations(ones, k):
            diag = ['p' if e in switched else s[e] for e in range(t)]
            deg = collections.Counter()
            for d in range(n):
                deg[('v', vert[d])] += 1
                deg[('f', face[d])] += 1
            edges = []
            for d in range(n):
                edges.append((('v', vert[d]), ('f', face[d]), 'c', d))
            for e in range(t):
                if diag[e] == 'b':
                    x, y = ('v', vert[2 * e]), ('v', vert[2 * e + 1])
                else:
                    x, y = ('f', face[2 * e]), ('f', face[2 * e + 1])
                deg[x] += 1
                deg[y] += 1
                edges.append((x, y, 'd', e))
            for x, y, kind, idx in edges:
                val = deg[x] + deg[y]
                if best is None or val > best[0]:
                    best = (val, ''.join(diag), (kind, idx))
    return best


def spanning_trees(m, t):
    vert, _, _ = map_data(m)
    vs = sorted(set(vert))
    nv = len(vs)
    out = []
    for subset in itertools.combinations(range(t), nv - 1):
        parent = {v: v for v in vs}

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        ok = True
        for e in subset:
            u, v = find(vert[2 * e]), find(vert[2 * e + 1])
            if u == v:
                ok = False
                break
            parent[u] = v
        if ok:
            out.append(frozenset(subset))
    return out


def held(tree, s, ones):
    return frozenset(e for e in range(len(s))
                     if e not in ones and (e in tree) == (s[e] == 'b'))


def classes(trees, s, ones, by_degree=True):
    groups = collections.defaultdict(list)
    for tree in trees:
        terms = held(tree, s, ones)
        groups[len(terms) if by_degree else 0].append(terms)
    return tuple(
        (len(group), tuple(sorted(
            sum(1 for terms in group if e in terms)
            for e in range(len(s)) if e not in ones)))
        for _, group in sorted(groups.items()))


def critical(t, n_ones):
    k = t - n_ones
    out = [tuple(reversed(mm))
           for mm in itertools.combinations_with_replacement(
               range(2, TOP + 1), k) if n_ones + sum(mm) >= CMIN]
    total = CMIN - n_ones
    out += [tuple(reversed(mm))
            for mm in itertools.combinations_with_replacement(
                range(2, total + 1), k)
            if sum(mm) == total and max(mm) > TOP]
    return out


def tau_of(trees, s, ones, a):
    out = 0
    for tree in trees:
        x = 1
        for e in held(tree, s, ()):
            x *= a[e]
        out += x
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('-t', '--twists', type=int, default=7)
    p.add_argument('-i', '--input-dir', required=True,
                   help='directory containing the sweep modules')
    p.add_argument('-o', '--outfile', help='write the data here as JSON')
    p.add_argument('-k', '--depth', type=int, default=0,
                   help='heap-code depth to test (0: search 1..12)')
    p.add_argument('-c', '--cells', action='store_true',
                   help='also run the cells (slow)')
    args = p.parse_args()
    mods = load_sweep_modules(args.input_dir)
    tfn, tsm = mods['twist_five_nerves'], mods['twist_six_maps']
    vlt, vt6 = mods['voldet_low_twist'], mods['voldet_twist_six']
    vt7 = mods['voldet_twist_seven']
    t = args.twists
    levels = init_levels(t, vt7, vlt)
    maps = levels[t]
    ms = [tsm.init_map(h) for h in maps]
    print('E = %d: sensed maps %d (Tutte %d)' % (t, len(ms), tsm.tutte(t)))
    groups, summary, failures = vt7.level_check(maps, t)
    reps = [g[0] for g in groups]
    print('classes %d: %s; summary %s; failures %s' % (
        len(groups), [maps[i].name for i in reps], summary, failures))
    # rooted classes
    byc = {}
    for j, m in enumerate(ms):
        for r in range(2 * t):
            byc.setdefault(tsm.code(m, r), (j, r))
    rooted = sorted(byc.values())
    print('rooted classes %d' % len(rooted))
    depths = [args.depth] if args.depth else range(1, 13)
    chosen = None
    for k in depths:
        size = 2 ** k - 1
        codes = [heap_code(ms[j][0], r, size) for j, r in rooted]
        if len(set(codes)) == len(codes):
            print('heap code depth %d (size %d) separates all' % (k, size))
            chosen = k
            break
        print('heap code depth %d: %d distinct' % (k, len(set(codes))))
    # parts
    out_maps = []
    sigs = collections.Counter()
    part_total = rep_parts = 0
    cell_tally = collections.Counter()
    rep_tally = collections.Counter()
    ctx = tfn.init_context()
    pi, catalan = tfn.pi_of(ctx), tfn.catalan_ramanujan(ctx)
    b_of = {d: vt6.threshold(t, d, catalan, pi, ctx)[0]
            for d in range(6, 2 * t + 3)}
    residual = []
    for j, (h, m) in enumerate(zip(maps, ms)):
        trees = spanning_trees(m, t)
        assert sorted(trees) == sorted(vlt.spanning_trees(h)), h.name
        parts = []
        for s in map(''.join, itertools.product('bp', repeat=t)):
            fm = forced_merge(m, s)
            assert fm == bool(vlt.forced_merge(h, s)), (h.name, s)
            if fm:
                continue
            assert minimums(m, s) == list(vlt.minimums(h, s)), (h.name, s)
            for ones, low in tfn.parts(h, s):
                tr = twist_reduced_pairwise(m, s, set(ones))
                assert tr == tfn.twist_reduced(h, s, ones), (h.name, s, ones)
                if not tr:
                    continue
                best = nerve_best(m, s, set(ones))
                ref = vt7.best_nerve(h, s, ones)
                assert best[0] == ref, (h.name, s, ones, best, ref)
                ca = classes(trees, s, ones, by_degree=False)
                cb = classes(trees, s, ones)
                sig = (ca, cb, best[0], len(ones))
                sigs[sig] += 1
                parts.append({'s': s, 'ones': list(ones), 'D': best[0],
                              'diag': best[1], 'edge': list(best[2])})
        part_total += len(parts)
        if j in reps:
            rep_parts += len(parts)
        if args.cells:
            for part in parts:
                s, ones = part['s'], tuple(part['ones'])
                ca = classes(trees, s, ones, by_degree=False)
                cb = classes(trees, s, ones)
                b = b_of[part['D']]
                for free in critical(t, len(ones)):
                    full = tuple(sorted(free + (1, ) * len(ones)))
                    lo = max(vt7.least_tau(ca, free), vt7.least_tau(cb, free))
                    by = vt7.decide(lo, full, b, catalan) or 'rows'
                    cell_tally[by] += 1
                    if j in reps:
                        rep_tally[by] += 1
        out_maps.append({'name': h.name, 'sigma': list(m[0]),
                         'trees': [sorted(x) for x in trees],
                         'parts': parts})
    print('parts: all sensed maps %d, class reps %d' % (part_total, rep_parts))
    print('distinct signatures (A, B, D, ones) %d' % len(sigs))
    sig2 = collections.Counter((ca, cb, n) for (ca, cb, d, n) in sigs)
    print('distinct signatures ignoring D %d' % len(sig2))
    ncell = sum(len(critical(t, n)) for (ca, cb, d, n) in sigs)
    print('cells over distinct signatures %d' % ncell)
    print('critical multisets by ones: %s' % [len(critical(t, n))
                                              for n in range(t)])
    if args.cells:
        print('cells, all maps: %s' % dict(cell_tally))
        print('cells, class reps: %s; total %d' % (
            dict(rep_tally), sum(rep_tally.values())))
    if args.outfile:
        with open(args.outfile, 'w') as f:
            json.dump({'t': t, 'maps': out_maps, 'rooted': rooted,
                       'depth': chosen, 'reps': reps,
                       'B': {str(d): b for d, b in b_of.items()}}, f)
    return 0


if __name__ == '__main__':
    sys.exit(main())
