"""sweep_lean_data.py: emit the data the Lean kernel checker of the
T_J = 7 sweep reads, after re-running the sweep with the checker's own
decision rule.

usage: python3 -I -B sweep_lean_data.py -i INPUT_DIR [-o OUT.lean]
           [-s STATS.json]

The decision rule is the one KnotVolume.SweepCore implements:
- the nerve bound decides a cell when D is in 10..16 and the cell's
  lower bound L (the larger of bound A and bound B, integer roots)
  exceeds B_7(D);
- BCB decides it when L is at least the floor k of the cell's BCB
  value U: U in millionths, weights rounded up and cuts rounded down,
  k the least integer with 2 pi log k > U / 10^6;
- an undecided cell is taken row by row as voldet_twist_seven.settle
  takes it, every row's exact tau against the same two rules; the rows
  left are written for the Lean residual list.
Emits the Lean module KnotVolume.SweepData7: the 18 class maps, the 408
rooted census entries, the signature tree, the BCB floor table, the
residual rows of each class map by part, and a sample of signatures for
timing the kernel.
"""
# Standard Library
import argparse
import bisect
import collections
import decimal
import fractions
import itertools
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import sweep_census as sc  # noqa: E402

T = 7
F = fractions.Fraction
# BCB weights and cuts in millionths: weights rounded up, cuts down.
W_UP = {1: 3663863, 2: 6089650, 3: 7855000, 4: 9237600, 5: 10149417}
CUT_DOWN = {1: 15497100, 2: 11164357, 3: 10087000, 4: 10287200,
            5: 12110000}
B7 = {10: 6290, 11: 4699, 12: 3511, 13: 2623, 14: 1959, 15: 1464, 16: 1093}


def bcb_u(full):
    """BCB's upper end in millionths at sizes full."""
    return (sum(W_UP[min(k, 5)] for k in full)
            - CUT_DOWN[min(max(full), 5)])


def init_ctx():
    ctx = decimal.Context(prec=80)
    return ctx


PI_LO = 6283184  # 2 pi > 6.283184 = PI_LO / 10^6


def exp_taylor_hi(n, x):
    """KnotVolume.expTaylorHiQP n x as an exact fraction: the Taylor sum
    below n plus Real.exp_bound's remainder x^n (n + 1) / (n! n)."""
    out = sum(x**m / math.factorial(m) for m in range(n))
    return out + x**n * (n + 1) / (math.factorial(n) * n)


def floor_of(u, ctx=None):
    """The least k that the Lean certificate accepts for BCB value u:
    with y = expTaylorHiQP 10 (u / (16 PI_LO)) it needs y^16 < k, and
    then u / PI_LO < log k, so u / 10^6 < 2 pi log k."""
    assert u <= 16 * PI_LO
    y = exp_taylor_hi(10, F(u, 16 * PI_LO))
    return math.floor(y**16) + 1


def iroot(x, p):
    lo, hi = 0, 1
    while hi**p <= x:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid**p <= x else (lo, mid)
    return lo


def bound_l(cls, cell):
    out = 0
    for p, ms in cls:
        x = p**p
        for m, k in zip(ms, cell):
            x *= k**m
        out += iroot(x, p)
    return out


class Rule:
    def __init__(self):
        self.ctx = init_ctx()
        self.floors = {}

    def floor(self, u):
        if u not in self.floors:
            self.floors[u] = floor_of(u, self.ctx)
        return self.floors[u]

    def decide(self, lo, full, d):
        if d in B7 and lo > B7[d]:
            return 'nerve'
        if lo >= self.floor(bcb_u(full)):
            return 'BCB'
        return None


def sig_flat(sig):
    ca, cb, d, n = sig
    out = [n, d, len(ca)]
    for p, ms in ca:
        out += [p, len(ms)] + list(ms)
    out.append(len(cb))
    for p, ms in cb:
        out += [p, len(ms)] + list(ms)
    return out


def sig_key(sig):
    key = 0
    for x in sig_flat(sig):
        assert 0 <= x < 255
        key = key * 256 + x + 1
    return key


def placements(s, ones, free):
    slots = [e for e in range(len(s)) if e not in ones]
    for order in sorted(set(itertools.permutations(free))):
        a = [1] * len(s)
        for e, k in zip(slots, order):
            a[e] = k
        yield tuple(a)


def settle(trees, s, ones, free, d, rule, seen):
    todo, left, taken = list(placements(s, ones, free)), [], 0
    while todo:
        a = todo.pop()
        if a in seen:
            continue
        seen.add(a)
        taken += 1
        tau = sc.tau_of(trees, s, ones, a)
        if rule.decide(tau, tuple(sorted(a)), d) is None:
            left.append((a, tau))
            todo += [a[:e] + (a[e] + 1, ) + a[e + 1:]
                     for e in range(len(a)) if a[e] >= 5]
    return taken, left


def level_code(sigma, root, depth):
    """`KnotVolume.Sweep.heapCode`: the heap's first `depth` levels (the children of `p` are
    `sigma p` and `alpha p`), each position labelled by its dart's order of first appearance.
    Invariant under rooted isomorphism."""
    pos, level = [], [root]
    for _ in range(depth):
        pos += level
        level = [x for p in level for x in (sigma[p], p ^ 1)]
    seen, out = [], []
    for d in pos:
        if d in seen:
            out.append(seen.index(d))
        else:
            out.append(len(seen))
            seen.append(d)
    return tuple(out)


def lean_list(xs):
    return '[' + ', '.join(xs) + ']'


def bools(bs):
    return lean_list(['true' if b else 'false' for b in bs])


HEADER = """/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.SweepCore

/-!
# Data of the t = 7 elimination sweep

Generated by `scripts/sweep_lean_data.py` from the combinatorial sweep: the 18 class maps (dart tables,
dart `2e + end`), the 408 rooted census entries `(map, operation, root)` sorted by heap code,
the signature tree (each signature with its undecided critical cells), the certified BCB floors,
and, for each class map, the parts with undecided cells and their rows left for SnapPy. The
kernel checks all of it (`KnotVolume.Sweep.sweep7_checked`); nothing here is trusted.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep
"""

FOOTER = """end Sweep
end KnotVolume"""


def tree_lean(items):
    """A balanced NTree literal of (key, value-source) items, sorted."""
    if not items:
        return '.leaf'
    mid = len(items) // 2
    k, v = items[mid]
    return '(.node %s %d %s %s)' % (tree_lean(items[:mid]), k, v,
                                    tree_lean(items[mid + 1:]))


def cls_lean(cls):
    return lean_list(['(%d, %s)' % (p, lean_list([str(m) for m in ms]))
                      for p, ms in cls])


def sig_lean(sig):
    ca, cb, d, n = sig
    return '⟨%s, %s, %d, %d⟩' % (cls_lean(ca), cls_lean(cb), d, n)


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('-i', '--input-dir', required=True,
                   help='directory containing the sweep modules')
    p.add_argument('-o', '--outfile')
    p.add_argument('-s', '--stats')
    args = p.parse_args()
    mods = sc.load_sweep_modules(args.input_dir)
    tfn, tsm = mods['twist_five_nerves'], mods['twist_six_maps']
    vlt, vt7 = mods['voldet_low_twist'], mods['voldet_twist_seven']
    levels = sc.init_levels(T, vt7, vlt)
    maps = levels[T]
    ms = [tsm.init_map(h) for h in maps]
    groups, summary, failures = vt7.level_check(maps, T)
    assert not failures
    reps = [g[0] for g in groups]
    rep_ms = [ms[i] for i in reps]
    # census over op(rep): 0 id, 1 dual, 2 mirror, 3 mirror of dual
    def op_sigma(sig, op):
        n = len(sig)
        if op in (1, 3):
            sig = [sig[d ^ 1] for d in range(n)]
        if op in (2, 3):
            inv = [0] * n
            for d in range(n):
                inv[sig[d]] = d
            sig = inv
        return sig
    byc = {}
    for i, m in enumerate(rep_ms):
        for op in range(4):
            sig = op_sigma(list(m[0]), op)
            mm = (tuple(sig), m[1])
            for r in range(2 * T):
                byc.setdefault(tsm.code(mm, r), (i, op, r, sig))
    assert len(byc) == 408, len(byc)
    entries = []
    for i, op, r, sig in byc.values():
        entries.append((level_code(sig, r, 7), i, op, r))
    entries.sort()
    assert len({e[0] for e in entries}) == 408
    # the sweep on the 18 class maps
    rule = Rule()
    sigs = {}
    tally = collections.Counter()
    left_parts = []
    d_tally = collections.Counter()
    for i, (gi, m) in enumerate(zip(reps, rep_ms)):
        h = maps[gi]
        trees = sc.spanning_trees(m, T)
        for s in map(''.join, itertools.product('bp', repeat=T)):
            if sc.forced_merge(m, s):
                continue
            for ones, low in tfn.parts(h, s):
                if not sc.twist_reduced_pairwise(m, s, set(ones)):
                    continue
                tally['parts'] += 1
                d = sc.nerve_best(m, s, set(ones))[0]
                d_tally[d] += 1
                ca = sc.classes(trees, s, ones, by_degree=False)
                cb = sc.classes(trees, s, ones)
                sig = (ca, cb, d, len(ones))
                if sig not in sigs:
                    und = []
                    for free in sc.critical(T, len(ones)):
                        full = tuple(sorted(free + (1, ) * len(ones)))
                        lo = max(bound_l(ca, free), bound_l(cb, free))
                        if rule.decide(lo, full, d) is None:
                            und.append(free)
                    sigs[sig] = und
                ncells = len(sc.critical(T, len(ones)))
                tally['cells'] += ncells
                und = sigs[sig]
                tally['cells to rows'] += len(und)
                if und:
                    seen, rows = set(), []
                    for free in und:
                        taken, more = settle(trees, s, ones, free, d, rule,
                                             seen)
                        tally['rows'] += taken
                        rows += more
                    tally['rows left'] += len(rows)
                    smask = sum(1 << e for e in range(T) if s[e] == 'b')
                    omask = sum(1 << e for e in ones)
                    left_parts.append((i, smask, omask, rows, h.name, s))
    print('reps %s' % [maps[g].name for g in reps])
    print('tally %s' % dict(tally))
    print('D %s' % dict(sorted(d_tally.items())))
    print('distinct sigs %d; with undecided cells %d' % (
        len(sigs), sum(1 for u in sigs.values() if u)))
    print('cells over distinct sigs %d' % sum(
        len(sc.critical(T, s[3])) for s in sigs))
    print('BCB floors %d' % len(rule.floors))
    knots = sum(1 for part in left_parts for a, tau in part[3] if tau % 2)
    print('left rows %d (odd tau %d)' % (
        sum(len(p[3]) for p in left_parts), knots))
    keys = {}
    for sig in sigs:
        k = sig_key(sig)
        assert k not in keys
        keys[k] = sig
    if args.stats:
        with open(args.stats, 'w') as f:
            json.dump({'tally': tally, 'D': d_tally,
                       'left': [(p[4], p[5], p[2], [list(a) for a, _ in p[3]],
                                 [t for _, t in p[3]]) for p in left_parts]},
                      f)
    if not args.outfile:
        return 0
    out = [HEADER]
    out.append('-- rep σ tables (dart 2e + end), in class order')
    out.append('noncomputable def rep7Tables : List (List ℕ) := %s' % lean_list(
        [lean_list([str(x) for x in m[0]]) for m in rep_ms]))
    out.append('noncomputable def rep7Names : List String := %s' % lean_list(
        ['"%s"' % maps[g].name for g in reps]))
    out.append('-- census entries (rep, op, root), sorted by heap code')
    out.append('noncomputable def census7 : List (ℕ × ℕ × ℕ) := %s' % lean_list(
        ['(%d, %d, %d)' % (i, op, r) for _, i, op, r in entries]))
    items = sorted((sig_key(s), sig_lean(s) + ', ' + lean_list(
        [lean_list([str(x) for x in c]) for c in und]))
        for s, und in sigs.items())
    out.append('noncomputable def sig7Tree : NTree (Sig × List (List ℕ)) := %s' %
               tree_lean([(k, '(%s)' % v) for k, v in items]))
    sample = [v for k, v in items[::50]]
    sample += [v for k, v in items if not v.endswith(', []')
               and v not in sample]
    out.append('noncomputable def sig7Sample : List (Sig × List (List ℕ)) := %s'
               % lean_list(['(%s)' % v for v in sample]))
    fl = sorted(rule.floors.items())
    out.append('noncomputable def bcbFloor7 : NTree ℕ := %s' % tree_lean(
        [(u, str(k)) for u, k in fl]))
    by_rep = [[] for _ in reps]
    for i, sm, om, rows, _, s in left_parts:
        sl = [s[e] == 'b' for e in range(T)]
        ol = [bool(om >> e & 1) for e in range(T)]
        by_rep[i].append('(%s, %s, %s)' % (
            bools(sl), bools(ol),
            lean_list([lean_list([str(x) for x in a]) for a, _ in rows])))
    out.append('-- rows left for SnapPy, by class map and part (labelling, '
               'single crossings)')
    out.append('noncomputable def lefts7 : List (List (List Bool × List Bool × '
               'List (List ℕ))) := %s' % lean_list(
                   [lean_list(parts) for parts in by_rep]))
    out.append(FOOTER)
    with open(args.outfile, 'w') as f:
        f.write('\n\n'.join(out) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
