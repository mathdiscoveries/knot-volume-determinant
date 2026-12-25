"""twist_six_maps.py: the plane maps at t = 6 checked against Tutte's
count of rooted nonseparable planar maps.

usage: python3 -I -B twist_six_maps.py

The roster (twist_six_roster.py) stands one map for each class of
plane maps with six edges up to duality and mirror image: the 6-bond,
K4 and the seven maps of voldet_twist_six_sp.py. This script closes
those nine maps under duality and mirror image and checks that every
map it reaches is planar, loopless and 2-connected with six edges. It
tells maps apart up to orientation-preserving homeomorphism (sensed
maps) by a canonical code.

A sensed map M with E edges has 2E/|Aut+(M)| rootings, as its
orientation-preserving automorphisms act freely on its 2E darts. So
over the distinct sensed maps reached, the rootings sum to the number
of rooted nonseparable planar maps with E edges, 2(3E - 3)!/(E!(2E -
1)!) (OEIS A000139, after Tutte 1963 and Brown 1963), exactly when no
map is missing. The numbers of sensed maps and of maps up to mirror
image are compared with OEIS A006402 and A006403, and the classes up
to duality and mirror image with the named maps, one each. Controls:
the same from the bonds and triangles at E = 3, 4 and 5.

A map is a rotation system on darts: dart 2e + end is edge e at its
tail (end 0) or head (end 1); alpha turns a dart around, and sigma
steps to the next dart counterclockwise at its vertex. The faces are
the cycles of sigma after alpha, each with the face on its right, so
the dual map has the inverse of that permutation as its sigma. The
mirror image has the inverse of sigma.

Exits 1 with each failure named on stderr. It reads the maps only: no
tau, no part and no configuration.
"""
# Standard Library
import argparse
import math
import os
import sys

# The modules lie beside this file; `python -I` leaves this folder off
# sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import twist_six_roster as roster  # noqa: E402
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_six_sp as sp  # noqa: E402

# OEIS A006402 (sensed) and A006403 (unsensed) 2-connected planar maps
# by edges, read at the OEIS on 2026-11-16.
SENSED = {3: 2, 4: 3, 5: 6, 6: 16, 7: 42}
UNSENSED = {3: 2, 4: 3, 5: 6, 6: 15, 7: 36}


def tutte(edges):
    """Rooted nonseparable planar maps with edges >= 2 edges."""
    top = 2 * math.factorial(3 * edges - 3)
    bottom = math.factorial(edges) * math.factorial(2 * edges - 1)
    assert top % bottom == 0
    return top // bottom


def init_map(h):
    """(sigma, alpha) of a plane multigraph H."""
    size = 2 * len(h.edges)
    sigma = [None] * size
    for darts in h.rot:
        ids = [2 * e + end for e, end in darts]
        for i, d in enumerate(ids):
            sigma[d] = ids[(i + 1) % len(ids)]
    return tuple(sigma), tuple(d ^ 1 for d in range(size))


def rot_problems(h):
    """H's rotation lists each dart once, at its own end's vertex."""
    seen = [(e, end) for darts in h.rot for e, end in darts]
    out = []
    if sorted(seen) != [(e, end) for e in range(len(h.edges))
                        for end in (0, 1)]:
        out.append('the rotation does not list each dart once')
    for v, darts in enumerate(h.rot):
        if any(h.edges[e][end] != v for e, end in darts):
            out.append('a dart at a vertex not its end')
            break
    return out


def inverse(perm):
    out = [None] * len(perm)
    for d, x in enumerate(perm):
        out[x] = d
    return tuple(out)


def after(p, q):
    """The permutation p after q."""
    return tuple(p[x] for x in q)


def faces(m):
    sigma, alpha = m
    return after(sigma, alpha)


def dual(m):
    return inverse(faces(m)), m[1]


def mirror(m):
    return inverse(m[0]), m[1]


def cycles(perm):
    seen, out = set(), []
    for start in range(len(perm)):
        if start in seen:
            continue
        cycle, d = [], start
        while d not in seen:
            seen.add(d)
            cycle.append(d)
            d = perm[d]
        out.append(cycle)
    return out


def code(m, root):
    """The map relabelled from root, darts numbered as first reached by
    sigma and alpha; None if a dart is not reached."""
    sigma, alpha = m
    label, order = {root: 0}, [root]
    for x in order:
        for y in (sigma[x], alpha[x]):
            if y not in label:
                label[y] = len(order)
                order.append(y)
    if len(order) < len(sigma):
        return None
    return tuple((label[sigma[x]], label[alpha[x]]) for x in order)


def canonical(m):
    """(the least code over every root, |Aut+|): two connected maps are
    the same sensed map exactly when their least codes agree, and the
    roots giving the least code are one orbit of Aut+."""
    codes = [code(m, root) for root in range(len(m[0]))]
    best = min(codes)
    return best, codes.count(best)


def map_problems(m, edges):
    """Why m is not a connected planar loopless 2-connected map with
    the given number of edges; [] if it is."""
    sigma, alpha = m
    size = len(sigma)
    if sorted(sigma) != list(range(size)):
        return ['sigma is not a permutation']
    if any(alpha[d] == d or alpha[alpha[d]] != d for d in range(size)):
        return ['alpha is not a fixed-point-free involution']
    out = []
    if size != 2 * edges:
        out.append('%d edges, not %d' % (size // 2, edges))
    if code(m, 0) is None:
        return out + ['not connected']
    vertex = {}
    for i, cycle in enumerate(cycles(sigma)):
        for d in cycle:
            vertex[d] = i
    n, f = len(set(vertex.values())), len(cycles(faces(m)))
    if n - size // 2 + f != 2:
        out.append('V - E + F = %d, not 2' % (n - size // 2 + f))
    if any(vertex[d] == vertex[alpha[d]] for d in range(size)):
        out.append('a loop')
    near = {v: set() for v in range(n)}
    for d in range(size):
        near[vertex[d]].add(vertex[alpha[d]])
    for cut in range(n if n > 2 else 0):
        rest = [v for v in range(n) if v != cut]
        reach, todo = {rest[0]}, [rest[0]]
        while todo:
            for w in near[todo.pop()] - {cut} - reach:
                reach.add(w)
                todo.append(w)
        if len(reach) < len(rest):
            out.append('a cut vertex')
            break
    return out


def closure(named):
    """Each sensed map reached from the named (name, map) pairs by
    duality and mirror image, once, in the order reached: a list of
    (name, map, |Aut+|) and the index of each least code."""
    out, index = [], {}
    queue = list(named)
    while queue:
        name, m = queue.pop(0)
        key, aut = canonical(m)
        if key in index:
            continue
        index[key] = len(out)
        out.append((name, m, aut))
        queue.append(('the mirror image of ' + name, mirror(m)))
        queue.append(('the dual of ' + name, dual(m)))
    return out, index


def relations(maps, index):
    """For each map, the indices of its dual and of its mirror
    image."""
    return [(index[canonical(dual(m))[0]], index[canonical(mirror(m))[0]])
            for _, m, _ in maps]


def classes(rel):
    """The classes of maps up to duality and mirror image, as sets of
    indices."""
    root = list(range(len(rel)))

    def find(i):
        while root[i] != i:
            i = root[i]
        return i

    for i, pair in enumerate(rel):
        for j in pair:
            root[find(i)] = find(j)
    out = {}
    for i in range(len(rel)):
        out.setdefault(find(i), set()).add(i)
    return list(out.values())


def check(named, edges):
    """(maps, relations, summary, failures) for the named maps."""
    maps, index = closure(named)
    rel = relations(maps, index)
    failures = []
    for name, m, _ in maps:
        failures += ['%s: %s' % (name, p) for p in map_problems(m, edges)]
    rootings = sum(2 * edges // aut for _, _, aut in maps)
    failures += ['%s has 2E not a multiple of |Aut+|' % name
                 for name, _, aut in maps if 2 * edges % aut]
    unsensed = len({frozenset((i, rel[i][1])) for i in range(len(maps))})
    groups = classes(rel)
    firsts = sorted(min(g) for g in groups)
    summary = {
        'sensed': len(maps),
        'unsensed': unsensed,
        'classes': len(groups),
        'rootings': rootings,
        'tutte': tutte(edges),
    }
    if rootings != tutte(edges):
        failures.append('rootings %d, not Tutte\'s %d' %
                        (rootings, tutte(edges)))
    if len(maps) != SENSED[edges]:
        failures.append('%d sensed maps, not %d' % (len(maps),
                                                    SENSED[edges]))
    if unsensed != UNSENSED[edges]:
        failures.append('%d maps up to mirror image, not %d' %
                        (unsensed, UNSENSED[edges]))
    if firsts != list(range(len(named))):
        failures.append('the named maps are not one per class')
    return maps, rel, summary, failures


def init_controls():
    """{edges: named maps} at E = 3, 4 and 5: the bond and the
    triangles with each edge taken at least once."""
    tri = vlt.init_cycle(3)
    out = {}
    for edges, mults in ((3, ()), (4, ((2, 1, 1), )), (5, ((3, 1, 1),
                                                           (2, 2, 1)))):
        bond = vlt.init_bond(edges)
        named = [(bond.name, init_map(bond))]
        for mult in mults:
            h = sp.multiply('triangle (%d, %d, %d)' % mult, 3, tri.edges,
                            tri.rot, mult)
            named.append((h.name, init_map(h)))
        out[edges] = named
    return out


def init_named():
    """The roster's nine maps at t = 6."""
    return [(h.name, init_map(h)) for h in roster.init_maps()]


def report():
    """(lines, failures)."""
    lines = ['Tutte\'s count of rooted nonseparable planar maps, '
             '2(3E - 3)!/(E!(2E - 1)!), at E = 2 to 7: ' +
             ', '.join(str(tutte(e)) for e in range(2, 8))]
    failures = []
    for h in roster.init_maps():
        failures += ['%s: %s' % (h.name, p) for p in rot_problems(h)]
    maps, rel, summary, more = check(init_named(), roster.T)
    failures += more
    lines += ['', 'E = 6, closed from the roster\'s nine maps:',
              'map | V | F | Aut+ | rootings | dual | mirror image']
    for i, (name, m, aut) in enumerate(maps):
        d, r = rel[i]
        lines.append('%s | %d | %d | %d | %d | %s | %s' % (
            name, len(cycles(m[0])), len(cycles(faces(m))), aut,
            2 * roster.T // aut, 'itself' if d == i else maps[d][0],
            'itself' if r == i else maps[r][0]))
    lines += summary_lines(summary, roster.T)
    for edges, named in sorted(init_controls().items()):
        _, _, summary, more = check(named, edges)
        failures += ['E = %d: %s' % (edges, f) for f in more]
        lines += ['', 'control, E = %d, closed from %s:' % (
            edges, ', '.join(name for name, _ in named))]
        lines += summary_lines(summary, edges)
    lines += ['', 'all checks hold: %s' % (not failures)]
    return lines, failures


def summary_lines(summary, edges):
    return [
        'sensed maps: %d (OEIS A006402: %d)' % (summary['sensed'],
                                              SENSED[edges]),
        'up to mirror image: %d (OEIS A006403: %d)' %
        (summary['unsensed'], UNSENSED[edges]),
        'classes up to duality and mirror image: %d' % summary['classes'],
        'rootings: %d (Tutte: %d)' % (summary['rootings'],
                                      summary['tutte']),
    ]


def main():
    parser = argparse.ArgumentParser(
        description=__doc__.split('\n\n')[0].split(': ', 1)[1])
    parser.parse_args()
    lines, failures = report()
    print('\n'.join(lines))
    for failure in failures:
        print('FAIL: ' + failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
