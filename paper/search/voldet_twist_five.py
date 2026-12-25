"""the T_J = 5 job: Vol-Det on alternating knots of twist number 5.

"The plan" below means the working notes behind the paper; this module is its code, beside the
T_J <= 4 job `voldet_low_twist.py`, which it imports as a library and
leaves unchanged. At t = 5 the checkerboard graph G of a prime,
twist-reduced alternating diagram is one of six plane multigraphs H with
five edges, each edge a bundle or a path (the plan's step 5). The job
lists every merge-free (H, s, a) with c = sum(a) >= 17 and tau <= B5 =
639 (step 3: xi^4 = e^(20 v3 / pi) lies in (639, 640), checked in
intervals before anything is listed), and decides each knot row by
Dasbach and Tsvietkova's bound n v3 < 2 pi log tau or, where the bound
leaves it, by a certified volume. Every 100th row the bound decides is
certified too, as a check of the bound.

Subcommands:
  case       one configuration's diagram and checks; on macOS only
             outside the pool and the workload (c >= 17, tau > 639)
  enumerate  the listing at t = 5, split by type string over spawned
             workers and written in a fixed order (Linux only)
  size       the T_J = 5 job: counts, predictions, kinds, the rows the bound
             leaves and timings, under an internal deadline (Linux only)
  decide     each row's checks, the bound, certificates and the check
             of the bound (Linux only)
  counts     the decided file bound to the listing, its cells checked,
             and the claim only for a whole run (Linux only)

usage: voldet_twist_five.py [-h] {case,enumerate,size,decide,counts} ...
"""
# Standard Library
import argparse
import collections
import ctypes
import fractions
import functools
import hashlib
import itertools
import math
import multiprocessing
import os
import random
import re
import sys
import time

# voldet_low_twist.py lies beside this file. `python -I` leaves this
# folder off sys.path, so it goes first; spawned workers inherit it.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_low_twist as vlt  # noqa: E402

T = 5  # twist regions
B5 = 639  # step 3: det >= 640 is settled by vol <= 40 v3
CMIN = 17  # CKP's computation covers c <= 16; the pool and F16 lie there
MAC_TAU = B5  # a macOS case needs tau above this
TRIES = 64  # randomized triangulations after the first (95-N1, 53-N4)
GEOMETRIC = vlt.GEOMETRIC
# A float for the threshold table's xi and the tests' worked examples;
# never a cell or a decision (those are the cells' contract, below).
V3 = vlt.V3
XI = math.exp(5 * V3 / math.pi)
V3_TERMS = 200  # K, the partial sum's terms: tail <= 1/(3 (3K - 2)^2)
PRECISION = 200  # bits: the contract's series stop below 2^-200
INTERVAL_BITS = 256  # RealIntervalField precision of step 3's Sage check
CHECK_EVERY = 100  # the check of the bound: every 100th row it decides
SIZE_MINUTES = 8  # the size stage's cap (the plan's stage table)
SIZE_RESERVE = 90  # seconds the internal deadline keeps below the cap
SIZE_CHECK_EVERY = 1000  # exact checks timed on every 1,000th row
SIZE_CERTIFY_EVERY = 100  # certify timed on every 100th row left
SIZE_CERTIFY_MAX = 200
SIZE_PROGRESS = 10  # a flushed progress line per 10 timed items
KIND_CHUNK = 2000  # rows per task of size's kinds pass
# The production seed of certify's randomized triangulations; each row
# draws from row_seed(CERTIFY_SEED, its key). No other run and no test
# uses this seed.
CERTIFY_SEED = 5005
# [m] A seed setter that SnapPy may export; used only when present. Its
# documented API lists none, so seed_kernel also seeds the C library.
SNAPPY_SEED_SETTER = 'set_rand_seed'

NAMES = ('5-bond', '5-cycle', 'T311', 'C4+', 'T221', 'diamond')
DUALS = (('5-bond', '5-cycle'), ('T311', 'C4+'), ('T221', 'diamond'))
# By hand (the plan's "The size, by hand"): the 5-bond's rows per
# rotation of each labelling, and their sum. Printed met or missed.
HAND = (('ppppp', 830), ('bpppp', 2934), ('bpbpp', 28942))
HAND_TOTAL = 160210
ROWS_ESTIMATE = (1.0e6, 0.7e6, 1.5e6)  # about, low, high
LARGEST_C_ESTIMATE = 110
KNOT_SHARE_ESTIMATE = 0.5
COLUMNS = ('t', 'h', 's', 'a', 'c', 'tau', 'components', 'twists', 'kind',
           'pretzel', 'checks', 'n', 'bound', 'tries', 'attempts',
           'vol_lo', 'vol_hi', 'rhs', 'decision', 'check')
KNOT_DECISIONS = ('holds', 'holds by bound')
CHECK_CELLS = ('', 'held', 'undecided', 'contradicts', 'not run')
TRIES_CELL = re.compile(r'(\d+)(?: at (\d+) bits)?')  # "k" or "k at b bits"
DIGITS = re.compile(r'[0-9]{1,6}')  # a count cell: n, tau, components
LISTING_HEADER = 't\th\ts\ta\n'

# ---------------------------------------------------------- the graphs


def init_t311():
    """e0, e1, e2 from 0 to 1, in this order around 0; e3 1 -> 2, e4 2 ->
    0, the path e3 e4 between e2 and e0."""
    edges = ((0, 1), (0, 1), (0, 1), (1, 2), (2, 0))
    rot = (((0, 0), (1, 0), (2, 0), (4, 1)), ((3, 0), (2, 1), (1, 1),
                                               (0, 1)), ((3, 1), (4, 0)))
    return vlt.H('T311', 3, edges, rot)


def init_c4plus():
    """The 4-cycle with e0 doubled: e0, e1 from 0 to 1; e2 1 -> 2, e3 2
    -> 3, e4 3 -> 0."""
    edges = ((0, 1), (0, 1), (1, 2), (2, 3), (3, 0))
    rot = (((0, 0), (1, 0), (4, 1)), ((2, 0), (1, 1), (0, 1)),
           ((2, 1), (3, 0)), ((3, 1), (4, 0)))
    return vlt.H('C4+', 4, edges, rot)


def init_t221():
    """The triangle with two edges doubled: e0, e1 from 0 to 1; e2, e3
    from 1 to 2; e4 2 -> 0."""
    edges = ((0, 1), (0, 1), (1, 2), (1, 2), (2, 0))
    rot = (((0, 0), (1, 0), (4, 1)), ((1, 1), (0, 1), (2, 0), (3, 0)),
           ((3, 1), (2, 1), (4, 0)))
    return vlt.H('T221', 3, edges, rot)


def init_diamond():
    """K4 - e: e0 0 -> 1, e1 1 -> 2, e2 2 -> 0, e3 1 -> 3, e4 3 -> 2."""
    edges = ((0, 1), (1, 2), (2, 0), (1, 3), (3, 2))
    rot = (((0, 0), (2, 1)), ((0, 1), (1, 0), (3, 0)),
           ((4, 1), (1, 1), (2, 0)), ((3, 1), (4, 0)))
    return vlt.H('diamond', 4, edges, rot)


def init_hs():
    """The plan's six H at t = 5, one plane embedding each, in the
    listing's order."""
    bond = vlt.init_bond(T)._replace(name='5-bond')
    cycle = vlt.init_cycle(T)._replace(name='5-cycle')
    return (bond, cycle, init_t311(), init_c4plus(), init_t221(),
            init_diamond())


def init_h(name):
    for h in init_hs():
        if h.name == name:
            return h
    raise ValueError('no graph %r' % name)


def type_strings(h):
    """H's merge-free type strings (vlt.forced_merge false), in
    lexicographic order."""
    return [
        s for s in map(''.join, itertools.product('bp', repeat=T))
        if not vlt.forced_merge(h, s)
    ]


def rotation_orbits(h):
    """The type strings of a bond or a cycle grouped by rotation, which
    is an automorphism of its plane embedding; each orbit sorted."""
    out, seen = [], set()
    for s in type_strings(h):
        if s not in seen:
            orbit = sorted({s[r:] + s[:r] for r in range(T)})
            seen.update(orbit)
            out.append(orbit)
    return out


def tetrahedra(a):
    """Dasbach and Tsvietkova's count n for twists of a[e] crossings.

    >>> tetrahedra((10, 2, 2, 1, 2))  # g_4 = 1, t_2 = 3, t_1 = 1
    22
    >>> tetrahedra((4, 4, 4, 4, 5))  # every twist of at least 4
    40
    """
    t1, t2, t3 = (sum(x == i for x in a) for i in (1, 2, 3))
    g4 = sum(x >= 4 for x in a)
    s = 10 if g4 else 7 if t3 else 6
    return 10 * g4 + 8 * t3 + 6 * t2 + 4 * t1 - s


def mac_guard(h, s, a):
    """On macOS a case must lie outside the pool and the workload: at
    least CMIN crossings, checked before anything else is computed, and
    tau above B5."""
    if sys.platform != 'darwin':
        return
    if sum(a) < CMIN:
        raise RuntimeError('macOS case inside the pool: c = %d' % sum(a))
    if vlt.tau(h, s, a) <= MAC_TAU:
        raise RuntimeError('macOS case inside the workload: tau <= %d' %
                           MAC_TAU)


# ---------------------------------------------------------- the constant


class ConstantsFailed(RuntimeError):
    """The interval check of step 3 did not hold."""


def series_bounds(terms=V3_TERMS):
    """Exact rationals lo <= S <= hi for S = sum_{k >= 0} ((3k + 1)^-2 -
    (3k + 2)^-2), with v3 = (3 sqrt 3 / 4) S: the partial sum of `terms`
    terms, and that plus the tail bound 1/(3 (3K - 2)^2). Each term is
    positive and at most 2/(3k + 1)^3 (the plan's step 3)."""
    if terms < 1:
        raise ValueError('terms >= 1')
    lo = sum(
        fractions.Fraction(1, (3 * k + 1)**2) -
        fractions.Fraction(1, (3 * k + 2)**2) for k in range(terms))
    return lo, lo + fractions.Fraction(1, 3 * (3 * terms - 2)**2)


# ---------------------------------------------- the cells' contract
# Every float cell a decision rests on, and every comparison of cells,
# by one contract that the producer (decide_one, decide_volume,
# check_one, size's screen) and the reader (row_problems) share (76-A,
# 76-B). v3, pi and log tau are enclosed in exact rationals by Python's
# integers alone, so Linux and macOS compute the same enclosures. A
# cell is a double rounded outward from one end of one, and a decision
# compares two doubles strictly, with no tolerance:
#   bound = up(n v3_hi)          "holds by bound" iff bound < rhs
#   rhs = down(2 pi_lo log_lo)   "holds" iff vol_hi < rhs
#   "fails" iff vol_lo >= up(2 pi_hi log_hi)
#   "held" iff vol_lo < down(n v3_lo); else "contradicts"
# where vol_lo and vol_hi are the certified volume's ends, rounded down
# and up (interval_cells). Each rounding moves away from the inequality
# its decision certifies: "holds by bound" gives n v3 <= bound < rhs <=
# 2 pi log tau, "holds" vol <= vol_hi < rhs <= 2 pi log tau, "held" a
# certified lower end below n v3_lo. The reader recomputes bound and rhs
# from the row's own n and tau and requires equality.
TINY = fractions.Fraction(1, 1 << PRECISION)


def up(q):
    """The least double at or above the rational q.

    >>> up(fractions.Fraction(1, 3)) > fractions.Fraction(1, 3)
    True
    >>> up(fractions.Fraction(1, 2)) == 0.5
    True
    """
    out = float(q)
    while fractions.Fraction(out) < q:
        out = math.nextafter(out, math.inf)
    while fractions.Fraction(math.nextafter(out, -math.inf)) >= q:
        out = math.nextafter(out, -math.inf)
    return out


def down(q):
    """The greatest double at or below the rational q."""
    out = float(q)
    while fractions.Fraction(out) > q:
        out = math.nextafter(out, -math.inf)
    while fractions.Fraction(math.nextafter(out, math.inf)) <= q:
        out = math.nextafter(out, math.inf)
    return out


def exact(x):
    """A finite real's exact value as a Fraction: an int, a float or a
    Fraction as itself, a SageMath real by its exact_rational(). A NaN
    or an infinity raises."""
    if isinstance(x, (int, float, fractions.Fraction)):
        return fractions.Fraction(x)
    q = x.exact_rational()
    return fractions.Fraction(int(q.numerator()), int(q.denominator()))


def atan_inv(x):
    """atan(1/x) for an integer x > 1, between consecutive partial sums
    of its alternating series, whose terms decrease to 0; the last term
    is below TINY."""
    total, k = fractions.Fraction(0), 0
    while True:
        term = fractions.Fraction(1, (2 * k + 1) * x**(2 * k + 1))
        last, total = total, total + (term if k % 2 == 0 else -term)
        if term < TINY:
            return min(last, total), max(last, total)
        k += 1


def atanh_bounds(z):
    """atanh z for a rational 0 <= z < 1: the partial sum of z^(2k+1) /
    (2k+1), and that plus the tail's bound, its first term over 1 - z^2,
    once that bound is below TINY."""
    total, k = fractions.Fraction(0), 0
    while True:
        term = z**(2 * k + 1) / (2 * k + 1)
        tail = term / (1 - z * z)
        if tail < TINY:
            return total, total + tail
        total += term
        k += 1


@functools.lru_cache(maxsize=None)
def pi_bounds():
    """pi = 16 atan(1/5) - 4 atan(1/239) (Machin), enclosed."""
    a_lo, a_hi = atan_inv(5)
    b_lo, b_hi = atan_inv(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


@functools.lru_cache(maxsize=None)
def log_bounds(tau):
    """log tau for an integer tau >= 1: k log 2 + log m with tau = 2^k m
    and 1 <= m < 2, log m = 2 atanh((m - 1)/(m + 1)) with (m - 1)/(m +
    1) < 1/3, and log 2 = 2 atanh(1/3)."""
    if not (isinstance(tau, int) and tau >= 1):
        raise ValueError('tau: an integer at least 1, not %r' % (tau, ))
    k = tau.bit_length() - 1
    two_lo, two_hi = atanh_bounds(fractions.Fraction(1, 3))
    m_lo, m_hi = atanh_bounds(fractions.Fraction(tau - (1 << k),
                                                 tau + (1 << k)))
    return 2 * (k * two_lo + m_lo), 2 * (k * two_hi + m_hi)


@functools.lru_cache(maxsize=None)
def rhs_bounds(tau):
    """2 pi log tau, enclosed (every factor is nonnegative)."""
    p_lo, p_hi = pi_bounds()
    l_lo, l_hi = log_bounds(tau)
    return 2 * p_lo * l_lo, 2 * p_hi * l_hi


@functools.lru_cache(maxsize=None)
def v3_bounds():
    """v3 = (3 sqrt 3 / 4) S, enclosed: S by series_bounds, sqrt 3 by
    the integer square root at PRECISION bits."""
    lo, hi = series_bounds()
    r = math.isqrt(3 << (2 * PRECISION))  # r <= sqrt 3 * 2^P < r + 1
    unit = fractions.Fraction(1, 1 << PRECISION)
    return 3 * r * unit * lo / 4, 3 * (r + 1) * unit * hi / 4


@functools.lru_cache(maxsize=None)
def bound_cell(n):
    """The bound cell of a row with n tetrahedra: n v3's upper end, up.

    >>> bound_cell(34)
    '34.50801489216232'
    """
    return repr(up(n * v3_bounds()[1]))


@functools.lru_cache(maxsize=None)
def rhs_cell(tau):
    """The rhs cell of a row with determinant tau: 2 pi log tau's lower
    end, down."""
    return repr(down(rhs_bounds(tau)[0]))


@functools.lru_cache(maxsize=None)
def held_limit(n):
    """down(n v3_lo): a certified lower end below it holds the check."""
    return down(n * v3_bounds()[0])


@functools.lru_cache(maxsize=None)
def fails_limit(tau):
    """up(2 pi_hi log_hi tau): a certified lower end at or above it
    fails Vol-Det."""
    return up(rhs_bounds(tau)[1])


def bound_holds(bound, rhs):
    """"holds by bound": the bound cell below the rhs cell."""
    return float(bound) < float(rhs)


def volume_holds(vol_hi, rhs):
    """"holds": the certified upper end below the rhs cell."""
    return float(vol_hi) < float(rhs)


def volume_fails(vol_lo, tau):
    """"fails": the certified lower end at or above 2 pi log tau's upper
    end, up."""
    return float(vol_lo) >= fails_limit(tau)


def check_holds(vol_lo, n):
    """"held": the certified lower end below n v3's lower end, down;
    within rounding of it counts as "contradicts" (check_one)."""
    return float(vol_lo) < held_limit(n)


def step3_bounds():
    """Step 3 in the cells' contract: 2 pi log 639 < 40 v3 < 2 pi log
    640, upper end below lower end on each side. Returns 40 v3's exact
    ends; raises ConstantsFailed when the check fails. It touches no
    configuration."""
    lo, hi = (40 * x for x in v3_bounds())
    if not (rhs_bounds(B5)[1] < lo and hi < rhs_bounds(B5 + 1)[0]):
        raise ConstantsFailed('2 pi log %d < 40 v3 < 2 pi log %d fails in '
                              'the contract: 40 v3 in [%r, %r]' %
                              (B5, B5 + 1, down(lo), up(hi)))
    return lo, hi


def certify_constants():
    """Step 3 twice: in the cells' contract (step3_bounds), then in
    SageMath's intervals, 2 pi log 639 < 40 v3 < 2 pi log 640, so xi^4
    lies in (639, 640); and the contract's enclosures of pi, log 639,
    log 640 and v3 each meet SageMath's. Returns SageMath's v3
    interval, for the printed line; raises ConstantsFailed when any
    check fails."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: certify_constants')
    step3_bounds()
    # Third Party
    from sage.all import RealIntervalField
    r = RealIntervalField(INTERVAL_BITS)
    lo, hi = series_bounds()
    s = (r(lo.numerator) / r(lo.denominator)).union(
        r(hi.numerator) / r(hi.denominator))
    v3 = 3 * r(3).sqrt() / 4 * s
    low, high = (2 * r.pi() * r(x).log() for x in (B5, B5 + 1))
    if not (low.upper() < (40 * v3).lower()
            and (40 * v3).upper() < high.lower()):
        raise ConstantsFailed('2 pi log %d < 40 v3 < 2 pi log %d fails: '
                              '40 v3 in %s' % (B5, B5 + 1, 40 * v3))
    for name, ours, theirs in (('pi', pi_bounds(), r.pi()),
                               ('log %d' % B5, log_bounds(B5), r(B5).log()),
                               ('log %d' % (B5 + 1), log_bounds(B5 + 1),
                                r(B5 + 1).log()), ('v3', v3_bounds(), v3)):
        if not (ours[0] <= exact(theirs.upper())
                and exact(theirs.lower()) <= ours[1]):
            raise ConstantsFailed('%s: the contract misses SageMath (%s)' %
                                  (name, theirs))
    return v3


# ----------------------------------------------------------- the seeds


def row_seed(seed, key):
    """A row's seed: the first four bytes of SHA-256 over the named seed
    and the row's key (t, h, s, a), an unsigned 32-bit integer."""
    t, name, s, a = key
    text = '%d|%d|%s|%s|%s' % (seed, t, name, s, ','.join(map(str, a)))
    return int.from_bytes(hashlib.sha256(text.encode()).digest()[:4], 'big')


def seed_kernel(seed):
    """Seeds every generator certify's randomized triangulations may
    draw from, and returns the ones seeded.

    ASSUMPTION, tested on Linux (test_same_seed_same_triangulations):
    SnapPy's Manifold.randomize() draws from the C library's rand() or
    random() inside the SnapPea kernel. glibc's srand is srandom; both
    are called. SnapPy's own setter is used too when it exports one.
    """
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: seed_kernel')
    # Third Party
    import snappy
    used = []
    for mod in (snappy, getattr(snappy, 'SnapPy', None)):
        setter = getattr(mod, SNAPPY_SEED_SETTER, None)
        if callable(setter):
            setter(seed)
            used.append('snappy.' + SNAPPY_SEED_SETTER)
            break
    libc = ctypes.CDLL(None)
    for name in ('srandom', 'srand'):
        f = getattr(libc, name, None)
        if f is not None:
            f(ctypes.c_uint(seed))
            used.append('libc.' + name)
    random.seed(seed)
    used.append('random.seed')
    return used


# ---------------------------------------------------------- the listing


def type_rows(job):
    """One (H, s) type's a with tau <= bound, c >= cmin and five twist
    regions on G, in fills' order."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: type_rows')
    name, s, bound, cmin = job
    h = init_h(name)
    return [
        a for a in vlt.fills(h, s, bound, vlt.minimums(h, s))
        if sum(a) >= cmin and vlt.twist_regions(vlt.substitute(h, s, a)) ==
        T
    ]


def jobs_of(bound=B5, cmin=CMIN):
    """The listing's (H, s) types in its fixed order: the six H in order,
    s lexicographic."""
    return [(h.name, s, bound, cmin) for h in init_hs()
            for s in type_strings(h)]


def candidates(bound=B5, cmin=CMIN):
    """Every merge-free (5, H, s, a) with tau <= bound and c >= cmin, in
    the listing's order, in one process."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: candidates')
    for job in jobs_of(bound, cmin):
        for a in type_rows(job):
            yield T, job[0], job[1], a


def taus_of(listed):
    """Each listed row's tau."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: taus_of')
    hs = {h.name: h for h in init_hs()}
    return [vlt.tau(hs[name], s, a) for _, name, s, a in listed]


def predictions(listed, taus, constants):
    """The plan's predictions over a listing: exact ones and the hand
    counts as (text, met) pairs, and the estimates as text."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: predictions')
    by_type = collections.Counter((name, s) for _, name, s, _ in listed)
    by_h = collections.Counter(name for _, name, _, _ in listed)
    exact = []
    for x, y in DUALS:
        exact.append(('dual pair %s and %s: %d and %d' %
                      (x, y, by_h[x], by_h[y]), by_h[x] == by_h[y]))
    for h in init_hs()[:2]:
        for orbit in rotation_orbits(h):
            got = [by_type[h.name, s] for s in orbit]
            exact.append(('rotations of %s %s: %s' %
                          (h.name, orbit[0], ' '.join(map(str, got))),
                          len(set(got)) == 1))
    out = sum(sum(a) < CMIN or tau > B5
              for (_, _, _, a), tau in zip(listed, taus))
    exact.append(('rows with c < %d or tau > %d: %d' % (CMIN, B5, out),
                  out == 0))
    exact.append(('xi^4 in (%d, %d) in intervals' % (B5, B5 + 1),
                  bool(constants)))
    hand = []
    orbits = rotation_orbits(init_h('5-bond'))
    for rep, want in HAND:
        for s in next(o for o in orbits if rep in o):
            got = by_type['5-bond', s]
            hand.append(('5-bond %s: %d, by hand %d' % (s, got, want),
                         got == want))
    got = by_h['5-bond']
    hand.append(('5-bond: %d, by hand %d' % (got, HAND_TOTAL),
                 got == HAND_TOTAL))
    est = ['rows %d (estimated about %.1e, %.1e to %.1e)' %
           ((len(listed), ) + ROWS_ESTIMATE),
           'largest c %d (estimated about %d)' %
           (max((sum(a) for _, _, _, a in listed), default=0),
            LARGEST_C_ESTIMATE)]
    return exact, hand, est


def print_predictions(exact, hand, est, emit=print):
    """Prints each prediction; returns the exact ones missed."""
    missed = 0
    for text, ok in exact:
        emit('prediction (exact) %s: %s' % (text, 'met' if ok else 'MISSED'))
        missed += not ok
    for text, ok in hand:
        emit('prediction (by hand) %s: %s' % (text,
                                              'met' if ok else 'missed'))
    for text in est:
        emit('estimate %s' % text)
    return missed


# ------------------------------------------------------------- the rows


def exact_row(name, s, a, det=vlt.bareiss):
    """A configuration's row before the bound or any volume: the T_J = 2 job's
    exact checks, merge_free among them, its kind, and its rhs cell
    (rhs_cell, the cells' contract). Returns the row, the PD code and
    the checks."""
    h = init_h(name)
    mac_guard(h, s, a)
    g, pd, comps, want, checks = vlt.checks_of(h, s, a, det)
    twists = vlt.twist_regions(g)
    checks['merge_free'] = twists == T == len(h.edges)
    row = dict.fromkeys(COLUMNS, '')
    row.update(t=T, h=name, s=s, a=','.join(map(str, a)), c=sum(a),
               tau=want, components=comps, twists=twists,
               pretzel=vlt.pretzel_tangles(h, s, a), n=tetrahedra(a),
               rhs=rhs_cell(want))
    if comps > 1:
        row['kind'], row['decision'] = 'link', 'not a knot'
    elif vlt.is_torus(g):
        row['kind'], row['decision'] = 'torus', 'not hyperbolic'
    else:
        row['kind'] = 'prime'
    return row, pd, checks


def checked_row(name, s, a):
    """exact_row with Sage's determinant, and for a prime knot SnapPy's
    crossings, alternating and det checks, as vlt.decide_one makes them.
    Returns the row, the SnapPy link (None unless prime) and checks."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: checked_row')
    # Third Party
    import snappy
    from sage.all import ZZ, matrix

    def sage_det(m):
        return int(matrix(ZZ, m).det()) if m else 1

    row, pd, checks = exact_row(name, s, a, sage_det)
    link = None
    if row['kind'] == 'prime':
        link = snappy.Link(pd)
        checks['snappy_crossings'] = len(link.crossings) == sum(a)
        checks['snappy_alternating'] = bool(link.is_alternating())
        checks['snappy_det'] = int(link.determinant()) == row['tau']
    return row, link, checks


class NotCertified(RuntimeError):
    """No triangulation certified; attempts holds every one tried."""

    def __init__(self, message, attempts):
        super().__init__(message)
        self.attempts = attempts


def isosig(m):
    try:
        return m.triangulation_isosig(decorated=False)
    except Exception as e:  # recorded, never fatal
        return 'isosig error %r' % e


def certify(link, bits, seed):
    """vlt.certify with every attempt recorded (98-N3, 57-A): the kernel
    is seeded with seed, then the first triangulation and up to TRIES
    randomized ones are tried; one whose solution type is not GEOMETRIC
    is passed over, each other verified at bits, then at 4 * bits.
    Returns the volume interval, the triangulation's index, the
    precision and the attempts, each (index, solution type, bits,
    outcome, isosig). Raises NotCertified, carrying the attempts. A try
    whose exterior, randomize or solution type raises is an attempt
    too, recorded with what it reached, so no later error loses the
    earlier ones (74-C)."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: certify')
    seed_kernel(seed)
    attempts, err, seen = [], None, collections.Counter()
    for tries in range(TRIES + 1):
        kind = sig = ''
        try:
            m = link.exterior()
            if tries:
                m.randomize()
            kind = m.solution_type()
            sig = isosig(m)
        except Exception as e:  # recorded; the next try follows
            err = '%r before a certificate' % e
            seen['error'] += 1
            attempts.append((tries, kind, '', err, sig))
            continue
        seen[kind] += 1
        if kind != GEOMETRIC:
            err = kind
            attempts.append((tries, kind, '', 'passed over', sig))
            continue
        for b in (bits, 4 * bits):
            try:
                if m.verify_hyperbolicity(bits_prec=b)[0]:
                    vol = m.volume(verified=True, bits_prec=b)
                    attempts.append((tries, kind, b, 'certified', sig))
                    return vol, tries, b, tuple(attempts)
                err = 'hyperbolicity not verified at %d bits' % b
            except Exception as e:  # a failed certificate: try another
                err = '%r at %d bits' % (e, b)
            attempts.append((tries, kind, b, err, sig))
    raise NotCertified(
        'not certified: %s; solution types: %s' %
        (err, ', '.join('%s %d' % kv for kv in sorted(seen.items()))),
        tuple(attempts))


def attempts_cell(attempts):
    """Attempts as index|type|bits|outcome|isosig, joined by ';'."""

    def clean(x):
        return str(x).replace('|', '/').replace(';', ',')

    return ';'.join('|'.join(clean(x) for x in at) for at in attempts)


def interval_cells(vol):
    """A volume interval's ends as cells, each from its exact value: the
    lower end down, the upper end up (the cells' contract)."""
    return repr(down(exact(vol.lower()))), repr(up(exact(vol.upper())))


def decide_by_bound(row, checks):
    """decide's bound step on a knot row, from exact_row or checked_row:
    when twists = 5 and every check is ok (the bound's premise), the
    bound cell is written (bound_cell) and, when it lies below the rhs
    cell (bound_holds), the row is decided "holds by bound" and True
    returned. Else the row is left to a certificate: False."""
    if not (row['twists'] == T and all(checks.values())):
        return False
    row['bound'] = bound_cell(row['n'])
    if not bound_holds(row['bound'], row['rhs']):
        return False
    row['decision'] = 'holds by bound'
    row['checks'] = vlt.checks_cell(checks)
    return True


def decide_one(name, s, a, bits):
    """One configuration's row: its checks, then for a knot the bound
    (decide_by_bound) and, where the bound leaves it, the certified
    volume and the decision of vol < 2 pi log tau (decide_volume), by
    the cells' contract."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: decide_one')
    row, link, checks = checked_row(name, s, a)
    if row['kind'] == 'prime':
        if decide_by_bound(row, checks):
            return row
        seed = row_seed(CERTIFY_SEED, (T, name, s, a))
        try:
            vol, tries, b, attempts = certify(link, bits, seed)
        except NotCertified as e:
            row['attempts'] = attempts_cell(e.attempts)
            row['decision'] = 'undecided: %s' % e
        else:
            row['attempts'] = attempts_cell(attempts)
            try:
                decide_volume(row, vol, tries, b, bits)
            except Exception as e:  # an error row that keeps the attempts
                if refusal(e):
                    raise
                return dict(error_row(name, s, a, e),
                            attempts=row['attempts'])
    row['checks'] = vlt.checks_cell(checks)
    return row


def decide_volume(row, vol, tries, b, bits):
    """A certified row's cells and decision, read from the cells (the
    cells' contract): "holds" when vol_hi lies below the rhs cell
    (volume_holds), "fails" when vol_lo lies at or above 2 pi log tau's
    upper end (volume_fails), else undecided."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: decide_volume')
    row['tries'] = tries if b == bits else '%d at %d bits' % (tries, b)
    row['vol_lo'], row['vol_hi'] = interval_cells(vol)
    if volume_holds(row['vol_hi'], row['rhs']):
        row['decision'] = 'holds'
    elif volume_fails(row['vol_lo'], row['tau']):
        row['decision'] = 'fails'
    else:
        row['decision'] = 'undecided: interval meets 2 pi log tau'


def check_one(name, s, a, bits):
    """The check of the bound on one row it decided: its certificate,
    as cells, and "held" when check_holds reads the vol_lo cell below n
    v3's lower end (the cells' contract), else "contradicts" (counted
    as such even within rounding)."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: check_one')
    # Third Party
    import snappy
    pd, _ = vlt.pd_code(vlt.substitute(init_h(name), s, a))
    try:
        vol, tries, b, attempts = certify(snappy.Link(pd), bits,
                                          row_seed(CERTIFY_SEED,
                                                   (T, name, s, a)))
    except NotCertified as e:
        return dict(check='undecided', attempts=attempts_cell(e.attempts))
    try:
        lo, hi = interval_cells(vol)
        held = check_holds(lo, tetrahedra(a))
    except Exception as e:  # the check's error keeps the attempts (74-C)
        if refusal(e):
            raise
        return dict(check='error: %r' % e, attempts=attempts_cell(attempts))
    return dict(check='held' if held else 'contradicts',
                attempts=attempts_cell(attempts), vol_lo=lo, vol_hi=hi,
                tries=tries if b == bits else '%d at %d bits' % (tries, b))


def blank_row(name, s, a, kind, checks, decision):
    row = dict.fromkeys(COLUMNS, '')
    row.update(t=T, h=name, s=s, a=','.join(map(str, a)), c=sum(a),
               kind=kind, n=tetrahedra(a), checks=checks, decision=decision)
    return row


def error_row(name, s, a, e):
    """The row of a configuration whose decision raised: its checks
    fail, so the statement is not proved while it stands."""
    return blank_row(name, s, a, 'error', 'FAILED error', 'error: %r' % e)


def refusal(e):
    return isinstance(e, RuntimeError) and str(e).startswith('Linux only')


def decide_chunk(job):
    """Rows of one chunk; an error in one configuration is its own row.
    A refusal is never a row: it is raised."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: decide_chunk')
    rows, bits = job
    out = []
    for _, name, s, a in rows:
        try:
            out.append(decide_one(name, s, a, bits))
        except Exception as e:  # recorded, never dropped
            if refusal(e):
                raise
            out.append(error_row(name, s, a, e))
    return out


def check_chunk(job):
    """The check's cells for one chunk of sampled rows; an error is the
    row's check cell. A refusal is raised."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: check_chunk')
    rows, bits = job
    out = []
    for _, name, s, a in rows:
        try:
            out.append(check_one(name, s, a, bits))
        except Exception as e:  # recorded, never dropped
            if refusal(e):
                raise
            out.append(dict(check='error: %r' % e))
    return out


def kinds_chunk(rows):
    """Each row's components and whether its G is a bond or a cycle."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: kinds_chunk')
    out = []
    for _, name, s, a in rows:
        g = vlt.substitute(init_h(name), s, a)
        out.append((vlt.pd_code(g)[1], vlt.is_torus(g)))
    return out


# ------------------------------------------------ the files, both ways
# The writers enumerate and decide use, so a test reads what the job
# itself writes, and the parsers.


def listing_line(config):
    """One listed configuration (t, h, s, a), as enumerate writes it."""
    t, name, s, a = config
    return '%d\t%s\t%s\t%s\n' % (t, name, s, ','.join(map(str, a)))


def footer_line(count):
    """A file's last line: the footer and its row count."""
    return '%s\t%d\n' % (vlt.FOOTER, count)


def decided_lines(rows):
    """decide's file: the header, each row's cells, the footer."""
    return (['\t'.join(COLUMNS) + '\n'] + [
        '\t'.join(vlt.cell(r[k]) for k in COLUMNS) + '\n' for r in rows
    ] + [footer_line(len(rows))])


def parse_decided(lines):
    """decide's rows and its footer's count; the count is None when the
    footer is missing or a row is malformed or follows it."""
    out, total = [], None
    for line in lines:
        if not line.strip() or line.startswith('t\th\t'):
            continue
        if total is not None:
            return out, None
        total = vlt.footer(line)
        if total is not None:
            continue
        cells = line.rstrip('\n').split('\t')
        if len(cells) != len(COLUMNS):
            return out, None
        row = dict(zip(COLUMNS, cells))
        try:
            vlt.key_of(row)
        except ValueError:
            return out, None
        out.append(row)
    return out, total


def finite(cell):
    """A cell as a finite float, or None."""
    try:
        out = float(cell)
    except ValueError:
        return None
    return out if math.isfinite(out) else None


def digits(cell):
    """A count cell (n, tau, components) as an int: one to six ASCII
    digits, else None."""
    return int(cell) if DIGITS.fullmatch(cell) else None


def rhs_problem(row):
    """Whether the rhs cell is not rhs_cell of the row's own tau, equal
    in value, with no tolerance (76-B)."""
    rhs, tau = finite(row['rhs']), digits(row['tau'])
    if rhs is None or tau is None or tau < 1:
        return True
    return rhs != float(rhs_cell(tau))


def bound_problem(row):
    """Whether the bound cell is not bound_cell of the row's own n, equal
    in value with no tolerance (76-A), or bound_holds does not read it
    below the row's rhs cell."""
    bound, rhs, n = finite(row['bound']), finite(row['rhs']), digits(
        row['n'])
    if bound is None or rhs is None or n is None:
        return True
    return bound != float(bound_cell(n)) or not bound_holds(bound, rhs)


def certificate_problem(row):
    """Whether the volume cells fail to read as a certificate (108-A):
    vol_lo <= vol_hi, both finite; a tries cell, "k" or "k at b bits";
    and attempts whose last is the certified GEOMETRIC triangulation k,
    at b bits where the tries cell names them."""
    lo, hi = finite(row['vol_lo']), finite(row['vol_hi'])
    tries = TRIES_CELL.fullmatch(row['tries'])
    last = row['attempts'].split(';')[-1].split('|')
    if lo is None or hi is None or not lo <= hi or tries is None:
        return True
    if len(last) != 5:
        return True
    index, kind, bits, outcome, _ = last
    return not (index == tries.group(1) and kind == GEOMETRIC
                and bits.isdigit() and tries.group(2) in (None, bits)
                and outcome == 'certified')


def volume_problem(row):
    """Whether a "holds" row lacks its certificate, or volume_holds does
    not read its certified upper end below its rhs cell (108-A), the
    rule decide_volume applies."""
    rhs = finite(row['rhs'])
    return (certificate_problem(row) or rhs is None
            or not volume_holds(row['vol_hi'], rhs))


def held_problem(row):
    """Whether a "held" check lacks its certificate, or check_holds does
    not read its certified lower end below n v3's lower end for the
    row's own n, the rule check_one applies (76-B); a lower end between
    n v3's two ends is "contradicts"."""
    n = digits(row['n'])
    return (certificate_problem(row) or n is None
            or not check_holds(row['vol_lo'], n))


def row_problems(row):
    """A decided row's cells checked before it scores (54-B): kind,
    components, a as five positive integers summing to c, twists = 5,
    checks ok, n consistent with a, its decision and check cells
    consistent with its kind. Each knot decision is read from its
    evidence (108-A) by the cells' contract, as its producer read it
    (76-A, 76-B): "holds by bound" from a bound cell equal to
    bound_cell(n) and below rhs; "holds" from a certificate whose upper
    end is below rhs; for both, rhs equal to rhs_cell(tau). A "held"
    check needs a certificate whose lower end is below n v3's lower
    end, down. Returns the problems by name."""
    try:
        t, name, s, a = vlt.key_of(row)
    except ValueError:
        return ['key']
    out = []
    if t != T or name not in NAMES:
        out.append('graph')
    if len(s) != T or set(s) - set('bp'):
        out.append('s')
    if len(a) != T or min(a) < 1 or str(sum(a)) != row['c']:
        out.append('a')
    elif row['n'] != str(tetrahedra(a)):
        out.append('n')
    if row['twists'] != str(T):
        out.append('twists')
    if row['checks'] != 'ok':
        out.append('checks')
    kind, comps, decision = row['kind'], row['components'], row['decision']
    if kind not in ('prime', 'link'):
        out.append('kind')
    elif (digits(comps) is None or digits(comps) < 1
          or (digits(comps) == 1) != (kind == 'prime')):  # 74-B: 0 is none
        out.append('components')
    elif kind == 'link' and decision != 'not a knot':
        out.append('decision')
    elif kind == 'prime' and not (decision in ('holds', 'holds by bound',
                                               'fails')
                                  or decision.startswith('undecided')):
        out.append('decision')
    if decision == 'holds by bound':
        if bound_problem(row):
            out.append('bound')
        if row['check'] == 'held' and held_problem(row):
            out.append('check')
    elif row['check']:
        out.append('check')
    if decision == 'holds' and volume_problem(row):
        out.append('volume')
    if decision in KNOT_DECISIONS and rhs_problem(row):
        out.append('rhs')
    if row['check'] not in CHECK_CELLS:
        out.append('check')
    return out


def check_report(listed, rows):
    """The check of the bound read from the cells, in listing order:
    the sample (rows with a check cell), its outcomes, the rows that
    break the sampling rule (every CHECK_EVERY-th knot row the bound
    decides, from the first) and the largest certified lower end minus
    n v3 (vol_lo, rounded down, minus bound, rounded up)."""
    where = {k: i for i, k in enumerate(listed)}
    ordered = sorted(rows, key=lambda r: where.get(vlt.key_of(r), -1))
    by_bound = [r for r in ordered if r['decision'] == 'holds by bound']
    want = {id(r) for r in by_bound[::CHECK_EVERY]}
    out = collections.Counter(
        r['check'] for r in ordered if r['check'])
    out['sample'] = sum(bool(r['check']) for r in ordered)
    out['bound rows'] = len(by_bound)
    out['rule broken'] = sum((id(r) in want) != bool(r['check'])
                             for r in ordered)
    gaps = []
    for r in ordered:
        if r['check'] and r['vol_lo']:
            try:
                gaps.append(float(r['vol_lo']) - float(r['bound']))
            except ValueError:
                out['rule broken'] += 1
    return out, (max(gaps) if gaps else None)


def proved(listed, ltotal, rows, dtotal, first, exact_met):
    """The statement's claim: a whole run, not a dry subset; a nonempty
    listing with a knot row, since the registered domain has knots and
    an empty one passes every other test vacuously (74-B); no
    inventory note; every row's cells pass row_problems; every knot row
    "holds" or "holds by bound"; in the check of the bound no
    contradiction, no sample row unchecked and the sampling rule kept;
    and every exact prediction met."""
    if first or not exact_met:
        return False
    if not listed or not any(r['kind'] == 'prime' for r in rows):
        return False
    if vlt.inventory(listed, ltotal, rows, dtotal):
        return False
    if any(row_problems(r) for r in rows):
        return False
    if any(r['decision'] not in KNOT_DECISIONS for r in rows
           if r['kind'] == 'prime'):
        return False
    report, _ = check_report(listed, rows)
    return not (report['contradicts'] or report['not run']
                or report['rule broken']
                or any(k.startswith('error') for k in report))


# ------------------------------------------------------------ the exits
# Each gate's exit, a function of what the
# gate read, so a planted case shows it on macOS at unit size.


def counts_verdict(listed, ltotal, rows, dtotal, first, missed):
    """counts' gate: (inventory notes, claimed, exit).

    Exit 0 only for a whole run that proved() claims, or for a dry pass
    (first > 0) with no inventory note and no missed exact prediction;
    a dry pass never claims. Exit 1 for any inventory note (a footer
    missing or wrong, a configuration listed twice, a row missing,
    extra or decided twice), any missed exact prediction (counts counts
    an incomplete listing's as missed), and a whole run that proved()
    does not claim: an empty listing or one without a knot row, a row
    whose cells fail row_problems, a knot row not "holds" or "holds by
    bound", a check of the bound that contradicts, errs, is not run or
    breaks the sampling rule (74-A, 74-B, 108-A)."""
    notes = vlt.inventory(listed, ltotal, rows, dtotal, first)
    claimed = not first and proved(listed, ltotal, rows, dtotal, 0,
                                   not missed)
    bad = notes or missed or not (first or claimed)
    return notes, claimed, 1 if bad else 0


def decide_exit(rows):
    """decide's exit on the rows it wrote. 0 only when there are rows
    and each passes the claim's row tests: row_problems finds nothing,
    a knot row "holds" or "holds by bound", and no check of the bound
    contradicts, errs or is not run. 1 otherwise: no rows, a row not
    reached (its kind "not run"), an error row, a failed exact check,
    an undecided or failing knot row, a check not run. An undecided
    check does not block the claim (108-N3), so it is no 1 here."""
    bad = [
        r for r in rows if row_problems(r)
        or (r['kind'] == 'prime' and r['decision'] not in KNOT_DECISIONS)
        or r['check'] in ('contradicts', 'not run')
    ]
    return 1 if bad or not rows else 0


def size_exit(missed, capped, failed, outcomes):
    """size's exit. 0 only when every exact prediction was met, no
    block was cut by the internal deadline, every sampled exact check
    passed and every timing certificate certified. 1 for a missed exact
    prediction, a cut, a failed exact check (failed: the rows that
    failed one) or a timing certificate not certified or in error
    (outcomes: one per certificate run)."""
    bad = (missed or capped or failed
           or any(x != 'certified' for x in outcomes))
    return 1 if bad else 0


# --------------------------------------------------------- the deadline
#
# Every elapsed time and deadline reads time.monotonic, never the wall
# clock: a correction of the guest's clock moves time.time, so it would
# move a registered sizing timing or a deadline's decision.


class ClockError(RuntimeError):
    """A negative elapsed time: the clock read went back (94-B)."""


def elapsed(start, clock=time.monotonic):
    """Seconds from start, an earlier reading of the same clock, to
    now. A negative value is refused (ClockError), never filed as a
    timing (94-B)."""
    out = clock() - start
    if out < 0:
        raise ClockError('elapsed %r s is negative' % out)
    return out


def timed(items, work, deadline, label, clock=time.monotonic,
          emit=print, every=SIZE_PROGRESS):
    """work(item) on each item until clock() reaches deadline, a
    reading of the same clock; returns the durations, the results and
    whether the deadline stopped it. A flushed progress line follows
    every `every` items and the block's end, so a killed process still
    leaves its partial receipt (70-N2). A negative duration is never
    filed: the block's line names its refusal, and ClockError ends the
    block (94-B)."""
    times, results, capped = [], [], False
    for item in items:
        if clock() >= deadline:
            capped = True
            break
        start = clock()
        results.append(work(item))
        try:
            times.append(elapsed(start, clock))
        except ClockError as e:
            emit('%s: %s; refused: %s' % (label, timing_line(times, capped),
                                          e))
            raise
        if len(times) % every == 0:
            emit('progress %s: %d timed, %.3f s' % (label, len(times),
                                                    sum(times)))
    emit('%s: %s' % (label, timing_line(times, capped)))
    return times, results, capped


def timing_line(times, capped):
    if not times:
        return '0 timed%s' % ('; cut by the deadline' if capped else '')
    return '%d timed; mean %.4f s, max %.4f s, total %.1f s%s' % (
        len(times), sum(times) / len(times), max(times), sum(times),
        '; cut by the deadline' if capped else '')


def deadline_of(minutes, start=None):
    """size's internal deadline on the monotonic clock: SIZE_RESERVE
    seconds below its cap, so it stops and prints before the stage's
    own timeout (70-N2). start is a time.monotonic() reading, by
    default read now (143-N4)."""
    if start is None:
        start = time.monotonic()
    return start + max(60 * minutes - SIZE_RESERVE, 0)


def flushed(line):
    print(line, flush=True)


# ------------------------------------------------------------------ cli


def run_case(args):
    """One configuration's checks. Exit: 0 when every check is ok, 1
    when one FAILED, 1 with a message when the types or counts do not
    fit the edges; a configuration inside the pool or the workload is
    refused on macOS (Python's 1)."""
    h = init_h(args.graph)
    a = tuple(int(x) for x in args.counts.split(','))
    if len(args.types) != len(h.edges) or len(a) != len(h.edges):
        raise SystemExit('one type and one count per edge of %s' % h.name)
    mac_guard(h, args.types, a)
    g, pd, comps, want, checks = vlt.checks_of(h, args.types, a)
    print('graph %s types %s counts %s: c %d, tau %d, components %d, '
          'twist regions %d, n %d, torus %s, pretzel tangles %d' %
          (h.name, args.types, ','.join(map(str, a)), sum(a), want, comps,
           vlt.twist_regions(g), tetrahedra(a), vlt.is_torus(g),
           vlt.pretzel_tangles(h, args.types, a)))
    for k, ok in checks.items():
        print('check %s %s' % (k, 'ok' if ok else 'FAILED'))
    if args.pd:
        print('pd %s' % pd)
    return 0 if all(checks.values()) else 1


def run_enumerate(args):
    """The constant first, then every type over a spawned pool; imap
    yields in the jobs' order, so the file's order is fixed. Exit: 0
    when every exact prediction is met, 1 when one is missed; the
    footer is written last, so a listing cut by a refusal, failed
    constants or any exception (Python's 1) has none, and size, decide
    and counts refuse it."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_enumerate')
    v3 = certify_constants()
    print('constants: 40 v3 in %s, inside (2 pi log %d, 2 pi log %d)' %
          (40 * v3, B5, B5 + 1), flush=True)
    t0 = time.monotonic()
    jobs = jobs_of()
    listed = []
    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(args.workers) as pool, open(args.outfile, 'w') as f:
        f.write(LISTING_HEADER)
        for (name, s, _, _), rows in zip(jobs, pool.imap(type_rows, jobs)):
            for a in rows:
                f.write(listing_line((T, name, s, a)))
                listed.append((T, name, s, a))
        f.write(footer_line(len(listed)))  # the end
    seconds = elapsed(t0)
    by_type = collections.Counter((name, s) for _, name, s, _ in listed)
    for name, s, _, _ in jobs:
        print('%s %s %d' % (name, s, by_type[name, s]))
    missed = print_predictions(*predictions(listed, taus_of(listed), True))
    print('enumeration seconds %.1f' % seconds)
    print('configurations %d' % len(listed))
    return 1 if missed else 0


def enum_seconds(args):
    """The enumeration's seconds: the option, else enumerate's printed
    line in its log, else None."""
    if args.enum_seconds is not None:
        return args.enum_seconds
    for line in vlt.read_lines(args.enum_log) if args.enum_log else []:
        if line.startswith('enumeration seconds '):
            return float(line.split()[2])
    return None


def kinds_of(listed, workers, deadline):
    """kinds_chunk over a spawned pool, in order, until the deadline, a
    time.monotonic() reading; returns the kinds reached and whether the
    deadline stopped it."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: kinds_of')
    chunks = [listed[i:i + KIND_CHUNK]
              for i in range(0, len(listed), KIND_CHUNK)]
    out = []
    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(workers) as pool:
        it = pool.imap(kinds_chunk, chunks)
        for _ in chunks:
            try:
                out += it.next(
                    timeout=max(deadline - time.monotonic(), 0.01))
            except multiprocessing.TimeoutError:
                return out, True
    return out, False


def run_size(args):
    """the T_J = 5 job. Work stops at the internal deadline (deadline_of);
    each timing block prints a flushed line when it ends, and when the
    deadline stopped any work, the timings and the certificates run are
    printed again first, before the rest (105-N5, 70-N2). Every clock
    read is monotonic, and a negative elapsed time is refused: in a
    timing certificate it is the certificate's error, elsewhere it ends
    the stage (94-B). Exit: 1 for a listing without its footer (nothing
    sized); else size_exit's (1 for a missed exact prediction, a cut, a
    failed sampled exact check, a timing certificate not certified or
    in error); a refusal, failed constants or any exception: Python's
    1."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_size')
    deadline = deadline_of(args.minutes)
    v3 = certify_constants()
    listed, total = vlt.parse_listing(vlt.read_lines(args.infile))
    if total is None or total != len(listed):
        flushed('enumeration incomplete: nothing sized')
        return 1
    flushed('constants: 40 v3 in %s; listing %d rows' %
            (40 * v3, len(listed)))
    seconds = enum_seconds(args)
    timing = ['timing enumeration: %s' %
              ('%.1f s' % seconds if seconds is not None else 'not given')]
    flushed(timing[-1])
    taus = taus_of(listed)
    body = []
    exact, hand, est = predictions(listed, taus, True)
    # Exact checks on every 1,000th row.
    sample = listed[::SIZE_CHECK_EVERY]
    times, checked, capped = timed(sample, lambda x: checked_row(*x[1:]),
                                   deadline, 'timing exact checks (every '
                                   '%dth row)' % SIZE_CHECK_EVERY,
                                   emit=flushed)
    failed = [x for x, (_, _, checks) in zip(sample, checked)
              if not all(checks.values())]
    for _, name, s, a in failed:  # a failed check fails size (class 1)
        flushed('exact check FAILED %s %s %s' % (name, s, ','.join(
            map(str, a))))
    timing.append('timing exact checks (every %dth row): %s; failed %d' %
                  (SIZE_CHECK_EVERY, timing_line(times, capped),
                   len(failed)))
    # Kinds, from each row's PD code.
    start = time.monotonic()
    kinds, cut = kinds_of(listed, args.workers, deadline)
    capped |= cut
    timing.append('timing kinds pass: %d of %d rows, %.1f s on %d '
                  'workers%s' % (len(kinds), len(listed),
                                 elapsed(start), args.workers,
                                 '; cut by the deadline' if cut else ''))
    flushed(timing[-1])
    knots = [i for i, (comps, torus) in enumerate(kinds)
             if comps == 1 and not torus]
    # The rows the bound leaves, by decide's own rule (bound_holds of
    # the contract's two cells), so size counts what decide certifies.
    left = [i for i in knots
            if not bound_holds(bound_cell(tetrahedra(listed[i][3])),
                               rhs_cell(taus[i]))]
    # certify on every 100th row the bound leaves, at most 200.
    picked = left[::SIZE_CERTIFY_EVERY][:SIZE_CERTIFY_MAX]

    def certify_row(i):
        """One timing certificate, its attempts printed whole on a
        flushed line, isosigs included (74-C); an error, a refused
        negative elapsed time included (94-B), is printed and counted as
        not certified."""
        _, name, s, a = listed[i]
        attempts, outcome, seconds = (), 'certified', 0.0
        try:
            _, link, _ = checked_row(name, s, a)
            start = time.monotonic()  # certify alone is timed
            try:
                _, _, _, attempts = certify(link, args.bits, row_seed(
                    CERTIFY_SEED, listed[i]))
            except NotCertified as e:
                attempts, outcome = e.attempts, 'not certified'
            seconds = elapsed(start)
        except Exception as e:  # printed below, never dropped
            if refusal(e):
                raise
            outcome = 'error: %r' % e
        flushed('certify timing %s %s %s: %s, %.3f s; attempts %s' %
                (name, s, ','.join(map(str, a)), outcome, seconds,
                 attempts_cell(attempts)))
        return outcome, len(attempts), seconds

    _, results, cut = timed(picked, certify_row, deadline,
                            'timing certify', emit=flushed)
    capped |= cut
    certs = [x[2] for x in results]
    timing.append('timing certify (every %dth row the bound leaves, at '
                  'most %d): %d certificates ran of %d picked; certified '
                  '%d; attempts %d; %s' %
                  (SIZE_CERTIFY_EVERY, SIZE_CERTIFY_MAX, len(results),
                   len(picked), sum(x[0] == 'certified' for x in results),
                   sum(x[1] for x in results), timing_line(certs, cut)))
    flushed(timing[-1])
    # The body: counts, predictions, kinds, the rows the bound leaves.
    by_type = collections.Counter((n, s) for _, n, s, _ in listed)
    for name, s, _, _ in jobs_of():
        body.append('rows %s %s %d' % (name, s, by_type[name, s]))
    by_c = collections.Counter(sum(a) for _, _, _, a in listed)
    body += ['rows c %d: %d' % kv for kv in sorted(by_c.items())]
    body.append('largest c %d' % max(by_c, default=0))
    links = sum(comps > 1 for comps, _ in kinds)
    torus = sum(t for comps, t in kinds if comps == 1)
    body.append('knot rows %d; link rows %d; torus rows %d; rows not '
                'reached %d' % (len(knots), links, torus,
                                len(listed) - len(kinds)))
    body.append('estimate knot share %.3f (estimated about %.1f)' %
                (len(knots) / max(len(kinds), 1), KNOT_SHARE_ESTIMATE))
    body.append('knot rows the bound leaves (the cells\' contract): %d' %
                len(left))
    left_type = collections.Counter(listed[i][1:3] for i in left)
    body += ['left %s %s %d' % (n, s, k)
             for (n, s), k in sorted(left_type.items())]
    left_c = collections.Counter(sum(listed[i][3]) for i in left)
    body += ['left c %d: %d' % kv for kv in sorted(left_c.items())]
    lines = []
    missed = print_predictions(exact, hand, est, emit=lines.append)
    if capped:
        flushed('size: the internal deadline (%g-minute cap less %d s) '
                'was met; the timings first, then the partial rest' %
                (args.minutes, SIZE_RESERVE))
        for line in timing:
            flushed(line)
        flushed('certificates ran %d' % len(results))
    for line in body + lines:
        flushed(line)
    if not capped:
        for line in timing:
            flushed(line)
        flushed('certificates ran %d' % len(results))
    return size_exit(missed, capped, failed, [x[0] for x in results])


def run_decide(args):
    """The constant first; then chunks over a pool of spawned workers,
    none waited for past the wall budget (on the monotonic clock, 94-B),
    every configuration not reached listed "not run"; then the check of
    the bound on every CHECK_EVERY-th row it decided, in listing order,
    in the same pool and budget. Only a whole listing is decided. A
    negative elapsed time ends it (ClockError). Exit: 1 with nothing
    written for a listing without its footer; else the file is written
    whole, with its footer, and the exit is decide_exit's over its
    rows; a refusal, failed constants or any exception: Python's 1."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_decide')
    v3 = certify_constants()
    print('constants: 40 v3 in %s' % (40 * v3), flush=True)
    todo, total = vlt.parse_listing(vlt.read_lines(args.infile))
    if total is None or total != len(todo):
        print('enumeration incomplete: nothing decided')
        return 1
    if args.first:
        todo = todo[:args.first]
    jobs = [(todo[i:i + args.chunk], args.bits)
            for i in range(0, len(todo), args.chunk)]
    t0 = time.monotonic()
    deadline = t0 + 60 * args.minutes
    out, missed = [], 0

    def collect(pending, chunks):
        got = []
        for job, res in zip(chunks, pending):
            left = deadline - time.monotonic()
            try:
                if left <= 0 and not res.ready():
                    raise multiprocessing.TimeoutError
                got.append(res.get(timeout=max(left, 0.01)))
            except multiprocessing.TimeoutError:
                got.append(None)
            except Exception as e:  # a lost chunk
                if refusal(e):
                    raise
                got.append(e)
        return got

    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(args.workers) as pool:
        got = collect([pool.apply_async(decide_chunk, (j, )) for j in jobs],
                      jobs)
        for (rows, _), res in zip(jobs, got):
            if res is None:
                missed += len(rows)
                out += [blank_row(*x[1:], 'not run', 'not run', 'not run')
                        for x in rows]
            elif isinstance(res, Exception):
                out += [error_row(*x[1:], res) for x in rows]
            else:
                out += res
        bound = [i for i, r in enumerate(out)
                 if r['decision'] == 'holds by bound']
        sample = bound[::CHECK_EVERY]
        checks = [(sample[i:i + args.chunk], args.bits)
                  for i in range(0, len(sample), args.chunk)]
        keyed = [([(T, out[i]['h'], out[i]['s'],
                    tuple(int(x) for x in out[i]['a'].split(',')))
                   for i in idx], b) for idx, b in checks]
        got = collect([pool.apply_async(check_chunk, (j, )) for j in keyed],
                      keyed)
        for (idx, _), res in zip(checks, got):
            for k, i in enumerate(idx):
                if res is None:
                    out[i]['check'] = 'not run'
                elif isinstance(res, Exception):
                    out[i]['check'] = 'error: %r' % res
                else:
                    out[i].update(res[k])
        pool.terminate()
    with open(args.outfile, 'w') as f:
        f.writelines(decided_lines(out))
    unchecked = sum(out[i]['check'] == 'not run' for i in sample)
    print('decided %d; not run %d; holds by bound %d; check sample %d, '
          'not run %d; %.1f s' % (len(out) - missed, missed, len(bound),
                                  len(sample), unchecked, elapsed(t0)))
    return decide_exit(out)


def tally(rows):
    """Counts by H: kinds, decisions, failed checks."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: tally')
    out = collections.defaultdict(collections.Counter)
    for r in rows:
        out[r['h']]['rows'] += 1
        out[r['h']]['kind ' + r['kind']] += 1
        out[r['h']]['decision ' + r['decision'].split(':')[0]] += 1
        if r['kind'] == 'prime':  # labels, no novelty reading (74-N3)
            out[r['h']]['knots ' + ('in' if vlt.burton(r) else 'outside')
                        + " Burton's computed pretzels"] += 1
    return out


def run_counts(args):
    """The decisions counted and bound to the listing. The claim's line
    is printed only when proved() makes it. Exit: counts_verdict's (0
    for the claim or a clean dry pass; 1 for an inventory note, a
    missed exact prediction, or a whole run not claimed); a refusal on
    macOS, or any exception, ends it with Python's 1."""
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: run_counts')
    listed, ltotal = vlt.parse_listing(vlt.read_lines(args.listing))
    rows, dtotal = parse_decided(vlt.read_lines(args.infile))
    problems = collections.Counter(p for r in rows for p in row_problems(r))
    print('row cells checked: %d rows, %d with a problem%s' %
          (len(rows), sum(bool(row_problems(r)) for r in rows),
           ' (%s)' % ', '.join('%s %d' % kv for kv in sorted(
               problems.items())) if problems else ''))
    for name, count in sorted(tally(rows).items()):
        print('%s: %s' % (name, ', '.join('%s %d' % kv
                                          for kv in sorted(count.items()))))
    prime = [r for r in rows if r['kind'] == 'prime']
    decisions = collections.Counter(r['decision'].split(':')[0]
                                    for r in prime)
    print('knot rows %d; %s' % (len(prime), ', '.join(
        '%s %d' % kv for kv in sorted(decisions.items()))))
    report, gap = check_report(listed, rows)
    print('check of the bound: sample %d (every %dth of %d knot rows the '
          'bound decides); held %d; undecided %d; contradicting %d; not '
          'run %d; sampling rule broken %d' %
          (report['sample'], CHECK_EVERY, report['bound rows'],
           report['held'], report['undecided'], report['contradicts'],
           report['not run'], report['rule broken']))
    print('largest certified lower end minus n v3: %s' %
          ('%.6f' % gap if gap is not None else 'none'))
    try:
        constants = bool(certify_constants())
    except ConstantsFailed as e:
        print('constants: %s' % e)
        constants = False
    whole = ltotal is not None and ltotal == len(listed)
    missed = print_predictions(*predictions(
        listed, taus_of(listed), constants)) if whole else 1
    if not whole:
        print('predictions not read: the listing is incomplete')
    notes, claimed, code = counts_verdict(listed, ltotal, rows, dtotal,
                                          args.first, missed)
    first = min(args.first, len(listed))
    done = ('the first %d listed configurations decided once' % first
            if args.first else 'every listed configuration decided once')
    print('inventory: listed %d, footer %s; decided %d, footer %s; %s' %
          (len(listed), ltotal, len(rows), dtotal, '; '.join(notes) or done))
    if args.first:
        print('dry subset: the first %d of %d listed configurations; the '
              'statement is not claimed' % (first, len(listed)))
    elif claimed:
        print('every knot configuration decided "holds": True')
    else:
        print('the statement is not proved')
    return code


def at_least(low, kind=int):
    """An option's type: a finite number of the kind, at least low, or
    the parser's exit 2 (fail-closed class 3: --first -5 would cut the
    listing from its end, --chunk 0 would loop on nothing)."""

    def parse(text):
        try:
            out = kind(text)
        except ValueError:
            raise argparse.ArgumentTypeError('not a number: %r' % text)
        if not (math.isfinite(out) and out >= low):
            raise argparse.ArgumentTypeError('%r: at least %s, finite' %
                                             (text, low))
        return out

    parse.__name__ = kind.__name__  # the parser's error names the kind
    return parse


BITS = at_least(53)  # certify's precision: doubles at least
COUNT = at_least(1)  # workers, a chunk's rows
FIRST = at_least(0)  # 0 is a whole run
MINUTES = at_least(1, float)
SECONDS = at_least(0, float)


def init_parser():
    """The subcommands' options. An option out of its range is refused
    with the parser's exit 2 before any work."""
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='verb', required=True)
    c = sub.add_parser('case', help='one configuration and its checks')
    c.add_argument('-g', '--graph', required=True, help=', '.join(NAMES))
    c.add_argument('-t', '--types', required=True,
                   help='b (bundle) or p (path) for each edge, as ppppp')
    c.add_argument('-a', '--counts', required=True,
                   help='a[e] for each edge, as 3,3,3,5,5')
    c.add_argument('-p', '--pd', action='store_true',
                   help='print the PD code')
    e = sub.add_parser('enumerate', help='the listing (Linux only)')
    e.add_argument('-o', '--outfile', required=True)
    e.add_argument('-w', '--workers', type=COUNT, default=1)
    z = sub.add_parser('size', help='the T_J = 5 job (Linux only)')
    z.add_argument('-i', '--infile', required=True,
                   help="enumerate's output")
    z.add_argument('-e', '--enum-log',
                   help="enumerate's printed output, for its seconds")
    z.add_argument('-s', '--enum-seconds', type=SECONDS,
                   help="the enumeration's seconds, over --enum-log")
    z.add_argument('-w', '--workers', type=COUNT, default=1)
    z.add_argument('-m', '--minutes', type=MINUTES, default=SIZE_MINUTES,
                   help='the stage cap; work stops %d s below it '
                   '(default %d)' % (SIZE_RESERVE, SIZE_MINUTES))
    z.add_argument('-b', '--bits', type=BITS, default=53)
    d = sub.add_parser('decide', help='decisions (Linux only)')
    d.add_argument('-i', '--infile', required=True,
                   help="enumerate's output")
    d.add_argument('-b', '--bits', type=BITS, default=53)
    d.add_argument('-c', '--chunk', type=COUNT, default=20)
    d.add_argument('-w', '--workers', type=COUNT, default=1)
    d.add_argument('-m', '--minutes', type=MINUTES, default=40,
                   help='no chunk is waited for past this wall budget')
    d.add_argument('-f', '--first', type=FIRST, default=0,
                   help='only the first N configurations (the dry pass)')
    d.add_argument('-o', '--outfile', required=True)
    n = sub.add_parser('counts', help="a decided file's counts")
    n.add_argument('-i', '--infile', required=True, help="decide's output")
    n.add_argument('-l', '--listing', required=True,
                   help="enumerate's output, the inventory to cover")
    n.add_argument('-f', '--first', type=FIRST, default=0,
                   help='the dry pass: only the first N were decided')
    return ap


def main(argv=None):
    args = init_parser().parse_args(argv)
    return {
        'case': run_case,
        'enumerate': run_enumerate,
        'size': run_size,
        'decide': run_decide,
        'counts': run_counts,
    }[args.verb](args)


if __name__ == '__main__':
    sys.exit(main())
