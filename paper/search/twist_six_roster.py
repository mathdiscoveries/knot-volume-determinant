"""The parts at t = 6 and their configurations at
c <= 16, by formula.

usage: python3 -I -B twist_six_roster.py [-c 16] [-p PARTS.tsv]

The roster a certified job at T_J = 6 would list, as ckp_rows.py
counted it at t = 5. One map stands for each class up to duality: the
6-bond (for the 6-cycle too), K4, and the seven maps of
voldet_twist_six_sp.py. Under one crossing rule, a configuration on
the dual map draws the mirror image of the knot, and one on a map's
mirror image draws the same knot; neither changes the volume or the
determinant.

Each map's twist-reduced parts are listed as voldet_twist_six_sp does
(labelling, single crossings), with the best nerve D. A part with k
free twists, each at least 2, and its single crossings at 1 has
minimums summing to M = (6 - k) + 2k, and C(c - M + k - 1, k - 1)
configurations with exactly c crossings for c >= M (k >= 1); a part
with k = 0 has its one configuration at c = 6. This prints those
counts by c up to the ceiling, by map and in all, the parts by k and by
D, and a check at c = 17. Two checks, each exiting 1 with the failure
named on stderr: the sums against closed forms (summed over c from M
to a ceiling L >= 6, a part has C(L - 6, k) configurations, and at
c = 17 it has C(10, k - 1), none when k = 0), and every count by c
against a second count, by dynamic programming over the free sizes,
which lists no vector. With -p it writes the parts, one row each: the
map, the labelling, the single crossings (edge indices), the number of
free twists and D. Nothing is printed to stdout per configuration. A
part's minimums are 1 at its single crossings and 2 elsewhere, so in
the -p file a part with no free twist fixes its one size vector. It
enumerates no configuration, evaluates no tau and builds no graph G:
counting of the maps' parts only.

part_rows() builds every part of a map with its best nerve, 1,541 of
them over the nine maps, and it begins with
box_only(), which refuses on macOS. So on macOS
report() and the script refuse at the first map, and the module serves
the counts by formula from given numbers of free twists:
configurations(), compositions_count(), second_counts() and
closed_forms().
"""
# Standard Library
import argparse
import collections
import math
import os
import sys

# The modules lie beside this file; `python -I` leaves this folder off
# sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_twist_six as vt6  # noqa: E402
import voldet_twist_six_k4 as k4  # noqa: E402
import voldet_twist_six_sp as sp  # noqa: E402

T = vt6.T
COLUMNS = ('map', 'labelling', 'singles', 'free', 'D')


def init_maps():
    """The 6-bond, K4 and the seven maps, one per class up to
    duality."""
    return [vt6.BOND, k4.K4] + [h for h, _ in sp.init_maps()]


def box_only(name, platform=None):
    """Refuse a step that builds a map's parts on macOS. A test passes the platform rather
    than patch sys."""
    if (sys.platform if platform is None else platform) == 'darwin':
        raise RuntimeError('Linux only: %s' % name)


def part_rows(h):
    """(labelling, singles, minimums, D) for each twist-reduced part."""
    box_only('part_rows')
    out = []
    for s, ones in sp.parts_of(h):
        low = tuple(1 if e in ones else 2 for e in range(T))
        out.append((s, ones, low, vt6.best_nerve(h, s, ones)[0]))
    return out


def configurations(k, m, c):
    """Size vectors of k free twists, each at least its minimum, with
    the minimums summing to m and the sizes to c. A part with no free
    twist has the one vector of its minimums."""
    if not k:
        return int(c == m)
    return math.comb(c - m + k - 1, k - 1) if c >= m else 0


def counted_cs(ceiling):
    """c from 1 to the ceiling, and 17, each once."""
    return sorted(set(range(1, ceiling + 1)) | {vt6.CMIN})


def counts(rows, ceiling):
    """{c: configurations} for c from 1 to the ceiling and for 17."""
    out = collections.Counter()
    for _, ones, low, _ in rows:
        k = T - len(ones)
        for c in counted_cs(ceiling):
            out[c] += configurations(k, sum(low), c)
    return out


def compositions_count(k, n, low=2):
    """Vectors of k sizes, each at least low, summing to n, counted by
    dynamic programming; no vector is listed."""
    if n < 0:
        return 0
    ways = [1] + [0] * n
    for _ in range(k):
        ways = [sum(ways[total - a] for a in range(low, total + 1))
                for total in range(n + 1)]
    return ways[n]


def second_counts(by_k, ceiling):
    """{c: configurations} again, from the parts' numbers of free
    twists alone: a part with k free twists and 6 - k single crossings
    has its free sizes summing to c - (6 - k)."""
    return {c: sum(n * compositions_count(k, c - (T - k))
                   for k, n in by_k.items())
            for c in counted_cs(ceiling)}


def closed_forms(by_k, ceiling):
    """(configurations at c <= ceiling, at c = 17) from the parts'
    numbers of free twists alone."""
    below = sum(n * math.comb(ceiling - 6, k) for k, n in by_k.items()
                if ceiling >= 6)
    at17 = sum(n * math.comb(vt6.CMIN - 7, k - 1)
               for k, n in by_k.items() if k)
    return below, at17


def report(ceiling, parts_path=None):
    """(lines, every part row, failures)."""
    lines, every, failures = [], [], []
    totals = collections.Counter()
    for h in init_maps():
        rows = part_rows(h)
        every += [(h.name, ) + row for row in rows]
        by_c = counts(rows, ceiling)
        totals.update(by_c)
        lines.append('%s: parts %d, c <= %d: configurations %d' % (
            h.name, len(rows), ceiling,
            sum(by_c[c] for c in range(1, ceiling + 1))))
    by_k = collections.Counter(T - len(row[2]) for row in every)
    by_d = collections.Counter(row[4] for row in every)
    lines.append('all nine maps: parts %d' % len(every))
    lines.append('parts by free twists k: ' + ', '.join(
        'k = %d: %d' % (k, by_k[k]) for k in sorted(by_k)))
    lines.append('parts by D: ' + ', '.join(
        'D = %d: %d' % (d, by_d[d]) for d in sorted(by_d)))
    for c in range(1, ceiling + 1):
        if totals[c]:
            lines.append('c %2d: configurations %d' % (c, totals[c]))
    below = sum(totals[c] for c in range(1, ceiling + 1))
    lines.append('c <= %d: configurations %d' % (ceiling, below))
    lines.append('check, c = %d: configurations %d' % (vt6.CMIN,
                                                       totals[vt6.CMIN]))
    closed = closed_forms(by_k, ceiling)
    if closed != (below, totals[vt6.CMIN]):
        failures.append('closed forms %r differ from the sums by c %r' % (
            closed, (below, totals[vt6.CMIN])))
    lines.append('closed forms agree: %s' % (not failures))
    second = second_counts(by_k, ceiling)
    differ = [c for c in counted_cs(ceiling) if second[c] != totals[c]]
    if differ:
        failures.append('the second count differs at c = %s' % ', '.join(
            map(str, differ)))
    lines.append('second count agrees at every c: %s' % (not differ))
    if parts_path:
        with open(parts_path, 'w') as f:
            f.write('\t'.join(COLUMNS) + '\n')
            for name, s, ones, low, d in every:
                f.write('%s\t%s\t%s\t%d\t%d\n' % (
                    name, s, ','.join(map(str, ones)) or '-',
                    T - len(ones), d))
    return lines, every, failures


def main():
    p = argparse.ArgumentParser(
        description='The parts at t = 6 and their configurations at '
        'c <= 16, by formula.')
    p.add_argument('-c', '--ceiling', type=int, default=16,
                   help='the largest c counted (default 16)')
    p.add_argument('-p', '--parts', help='write the parts here, one row each')
    args = p.parse_args()
    lines, _, failures = report(args.ceiling, args.parts)
    print('\n'.join(lines))
    for failure in failures:
        print('FAIL: %s' % failure, file=sys.stderr)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
