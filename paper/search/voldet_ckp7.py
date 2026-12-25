"""The certified T_J = 7 job, certified volumes for the 658 rows that
the T_J = 7 job left at T_J = 7.

"The page" below means the working notes behind the paper. The
rows are the T_J = 7 job's out/rows.tsv (SHA-256
ROWS_SHA256), every one on the map E7.21 at D = 14. Each row is
built as the certified T_J = 6 job built its rows at t = 6 and decided the same way:
its exact checks and SnapPy's, then for a knot its certified volume
(voldet_twist_five.certify), Vol-Det against 2 pi log tau
(decide_volume) and the nerve test against 2(40 - D)G. A link is "not
a knot" and gets no volume. The certify path is that of the T_J = 6
job, with t = 7, the named map E7_21 in place of the
roster's maps, the file's tau and D checked on each row, and the plants
moved to rows of this file.

Stages (each a subcommand; the job's run.sh caps each):
  plants  Linux only. The constants (pi, log and v3 against SageMath; G
          against SageMath; 2(40 - D)G against the page), the named map
          against the T_J = 7 job's own list of maps, the rows file, then 4_1
          at certify, the TAU_PLANT row with tau planted as tau + 2,
          and the LINK_PLANT row. Each must come out as planted, else
          the job stops before any row.
  decide  Linux only. Every row on a pool of spawned workers under an
          internal deadline; a row not reached is written "not
          reached".
  counts  the reading: the rows file and the decided file bound one to
          one, each decided row's cells read back, the counts, and the
          last line. It reads two files and builds no diagram, so it
          runs on the pulled files on macOS too.

usage: voldet_ckp7.py [-h] {plants,decide,counts} ...
"""
# Standard Library
import argparse
import collections
import fractions
import functools
import hashlib
import math
import multiprocessing
import os
import sys
import time

# The job's modules lie beside this file; `python -I` leaves this folder
# off sys.path, so it goes first; spawned workers inherit it.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402
import voldet_twist_seven as vt7  # noqa: E402

T = 7  # seven twist regions
CMIN = 17  # CKP's computation covers c <= 16
NERVE = 6 * T - 2  # 40
# 2(40 - D)G at D = 14, cut to six decimals: 52 G = 47.6302108...
NERVE_TABLE = {14: '47.630210'}
ROWS_SHA256 = ('96dae5b05eadd6a5d1cd63f94a05e56c67f111964ac4d3af87e952ad'
               '9b4229a6')
ROWS_BY_C = {20: 2, 21: 144, 22: 180, 23: 158, 24: 42, 25: 132}
ROWS = sum(ROWS_BY_C.values())  # 658
MAP = 'E7.21'
# E7.21 as the T_J = 7 job's vt7.out prints it: "edges 0-4 0-1 2-1 3-2 4-3 0-2
# 1-3" and "rotation 5+ 0+ 1+ | 1- 6+ 2- | 3- 5- 2+ | 6- 4- 3+ | 0- 4+",
# a dart (e, 0) for e's tail (+) and (e, 1) for its head (-). plants
# holds it to the map of that name in vt7.init_levels(7), edge by edge.
E7_21 = vlt.H(MAP, 5, ((0, 4), (0, 1), (2, 1), (3, 2), (4, 3), (0, 2),
                       (1, 3)),
              (((5, 0), (0, 0), (1, 0)), ((1, 1), (6, 0), (2, 1)),
               ((3, 1), (5, 1), (2, 0)), ((6, 1), (4, 1), (3, 0)),
               ((0, 1), (4, 0))))
E7_21_SHAPE = ((2, 3, 3, 3, 3), (3, 3, 4, 4))  # vt7.out's degrees, faces
BITS = 53  # certify's first precision; it tries 4 * BITS next
CHUNK = 4  # rows per task
RESERVE = 60  # seconds an internal deadline keeps below its stage's cap
FIG8 = '4_1'
FIG8_LO, FIG8_HI = fractions.Fraction('2.029882'), fractions.Fraction(
    '2.029884')
NERVE_PLANT = 2.0
# The plants are rows of the file: the last row, a knot (tau odd), and
# the first, a link (tau even). Each (labelling, singles, D, a, tau).
TAU_PLANT = ('ppppbpp', (), 14, (3, 3, 3, 3, 3, 4, 4), 1855)
LINK_PLANT = ('bbppppp', (1, ), 14, (2, 1, 4, 4, 4, 4, 4), 1372)
COLUMNS = vt7.COLUMNS  # the rows file's
KEY_COLUMNS = ('labelling', 'singles', 'a')
DECIDED_COLUMNS = ('map', 'labelling', 'singles', 'D', 'a', 'c', 'tau',
                   'components', 'twists', 'kind', 'checks', 'tries',
                   'attempts', 'vol_lo', 'vol_hi', 'rhs', 'decision',
                   'nerve_lo', 'nerve_test')
ROW_COLUMNS = ('tau', 'components', 'twists', 'kind', 'rhs', 'decision')
FOOTER = vlt.FOOTER


def box_only(name):
    if sys.platform == 'darwin':
        raise RuntimeError('Linux only: %s' % name)


def mac_guard(a):
    """On macOS a row must lie at CMIN crossings or more, checked
    before anything else is computed."""
    if sys.platform == 'darwin' and sum(a) < CMIN:
        raise RuntimeError('Linux only: c = %d is inside c <= %d on macOS'
                           % (sum(a), CMIN - 1))


# ------------------------------------------------------------- the bound


@functools.lru_cache(maxsize=None)
def series_s():
    total, n, binom = fractions.Fraction(0), 0, 1
    while True:
        term = fractions.Fraction(1, binom * (2 * n + 1)**2)
        if term < vt5.TINY:
            return total, total + 2 * term
        total += term
        n += 1
        binom = binom * 2 * (2 * n - 1) // n


@functools.lru_cache(maxsize=None)
def catalan_bounds():
    """G enclosed: (lo, hi), rationals, hi - lo below 2^-190."""
    p = vt5.PRECISION
    r = math.isqrt(3 << (2 * p))  # r <= sqrt 3 * 2^p < r + 1
    lo_z = fractions.Fraction(1 << p, r + 1)  # below 1/sqrt 3
    hi_z = fractions.Fraction(1 << p, r)  # above it
    l_lo = 2 * vt5.atanh_bounds(lo_z)[0]
    l_hi = 2 * vt5.atanh_bounds(hi_z)[1]
    p_lo, p_hi = vt5.pi_bounds()
    s_lo, s_hi = series_s()
    return p_lo * l_lo / 8 + 3 * s_lo / 8, p_hi * l_hi / 8 + 3 * s_hi / 8


@functools.lru_cache(maxsize=None)
def nerve_cell(d):
    """The nerve bound's cell, 2(40 - D)G's lower end, down."""
    if not 0 < d < NERVE:
        raise ValueError('D = %r' % (d, ))
    return repr(vt5.down(2 * (NERVE - d) * catalan_bounds()[0]))


@functools.lru_cache(maxsize=None)
def nerve_over_limit(d):
    """2(40 - D)G's upper end, up: a certified lower end at or above it
    reaches the bound."""
    return vt5.up(2 * (NERVE - d) * catalan_bounds()[1])


def nerve_table_problems():
    """NERVE is 6t - 2 = 40 and each D's cell begins with the page's
    2(40 - D)G cut to six decimals. Returns the problems."""
    out = [] if NERVE == 40 == 6 * T - 2 else ['the count is %d' % NERVE]
    for d, printed in sorted(NERVE_TABLE.items()):
        got = nerve_cell(d)[:len(printed)]
        if got != printed:
            out.append('D %d: %s, the page %s' % (d, got, printed))
    return out


def bound_test(vol_lo, vol_hi, cell, limit):
    """'inside' when the volume's upper end lies below the bound's cell,
    'over' when its lower end lies at or above limit, else
    'undecided'."""
    if float(vol_hi) < float(cell):
        return 'inside'
    if float(vol_lo) >= float(limit):
        return 'over'
    return 'undecided'


def nerve_test(vol_lo, vol_hi, d):
    return bound_test(vol_lo, vol_hi, nerve_cell(d), nerve_over_limit(d))


def check_constants():
    """vt5.certify_constants, G's enclosure against SageMath's catalan
    and the nerve table. Raises ConstantsFailed."""
    box_only('check_constants')
    v3 = vt5.certify_constants()
    # Third Party
    from sage.all import RealIntervalField, catalan
    g = RealIntervalField(vt5.INTERVAL_BITS)(catalan)
    lo, hi = catalan_bounds()
    if not (lo <= vt5.exact(g.upper()) and vt5.exact(g.lower()) <= hi):
        raise vt5.ConstantsFailed('G: the enclosure misses SageMath (%s)' %
                                  g)
    problems = nerve_table_problems()
    if problems:
        raise vt5.ConstantsFailed('the nerve table: %s' % '; '.join(problems))
    return v3, g


def map_problems(levels=None):
    """E7_21 against its shape and against the map of its name in
    vt7.init_levels(7) (Linux only), edge by edge and dart by dart: the
    rows' labellings name its edges by index. Returns the problems."""
    out = [] if vt7.shape(E7_21) == E7_21_SHAPE else ['shape']
    if levels is None:
        levels = vt7.init_levels(T)
    found = [h for h in levels[T] if h.name == MAP]
    if len(found) != 1:
        return out + ['%d maps named %s' % (len(found), MAP)]
    if (found[0].n, found[0].edges, found[0].rot) != (
            E7_21.n, E7_21.edges, E7_21.rot):
        out.append('E7_21 differs from the listed map')
    return out


# -------------------------------------------------------------- the rows


def ones_of(cell):
    return () if cell == '-' else tuple(int(x) for x in cell.split(','))


def ones_cell(ones):
    return ','.join(map(str, ones)) if ones else '-'


def record_of(row):
    """A rows-file row's record (s, ones, D, a, tau)."""
    return (row['labelling'], ones_of(row['singles']), int(row['D']),
            tuple(int(x) for x in row['a'].split(',')), int(row['tau']))


def rows_problems(data):
    """The rows file's bytes against the T_J = 7 job's pull: its SHA-256, its
    header, ROWS rows by c as ROWS_BY_C, each on E7.21 with seven sizes
    whose ones are the singles, D = 14 and B = 1,959. Returns (records,
    problems)."""
    out, recs = [], []
    if hashlib.sha256(data).hexdigest() != ROWS_SHA256:
        out.append('sha256')
    lines = data.decode().split('\n')
    if lines[0] != '\t'.join(COLUMNS) or lines[-1] != '':
        return [], out + ['header or end']
    by_c = collections.Counter()
    for line in lines[1:-1]:
        row = dict(zip(COLUMNS, line.split('\t')))
        try:
            rec = record_of(row)
        except (KeyError, ValueError):
            return [], out + ['row %r' % line]
        s, ones, d, a, _ = rec
        if (row['map'] != MAP or len(s) != T or len(a) != T
                or ones != tuple(e for e in range(T) if a[e] == 1)
                or int(row['c']) != sum(a) or d != 14
                or row['B'] != '1959'):
            out.append('row %r' % line)
        by_c[sum(a)] += 1
        recs.append(rec)
    if dict(by_c) != ROWS_BY_C:
        out.append('by c %s' % sorted(by_c.items()))
    return recs, out


def read_rows(path):
    with open(path, 'rb') as f:
        return rows_problems(f.read())


def exact_row(rec, det=vlt.bareiss):
    """A row's cells before any volume: voldet_low_twist's exact checks
    on E7_21, merge_free (seven twist regions), the file's tau and D
    and the singles; its kind and its rhs cell. Returns the row cells,
    the PD code and the checks."""
    s, ones, d, a, tau = rec
    mac_guard(a)
    g, pd, comps, want, checks = vlt.checks_of(E7_21, s, a, det)
    twists = vlt.twist_regions(g)
    checks['merge_free'] = twists == T == len(E7_21.edges)
    checks['rows_tau'] = want == tau
    checks['rows_D'] = vt7.best_nerve(E7_21, s, ones) == d
    row = dict(tau=want, components=comps, twists=twists, kind='prime',
               rhs=vt5.rhs_cell(want), decision='')
    if comps > 1:
        row['kind'], row['decision'] = 'link', 'not a knot'
    elif vlt.is_torus(g):
        row['kind'], row['decision'] = 'torus', 'not hyperbolic'
    return row, pd, checks


def checked_row(rec):
    """exact_row with Sage's determinant, and for a knot SnapPy's
    crossings, alternating and det checks. Returns the row, the SnapPy
    link (None unless prime) and the checks."""
    box_only('checked_row')
    # Third Party
    import snappy
    from sage.all import ZZ, matrix

    def sage_det(m):
        return int(matrix(ZZ, m).det()) if m else 1

    row, pd, checks = exact_row(rec, sage_det)
    link = None
    if row['kind'] == 'prime':
        link = snappy.Link(pd)
        checks['snappy_crossings'] = len(link.crossings) == sum(rec[3])
        checks['snappy_alternating'] = bool(link.is_alternating())
        checks['snappy_det'] = int(link.determinant()) == row['tau']
    return row, link, checks


def cells_of(rec):
    s, ones, d, a, _ = rec
    return dict(map=MAP, labelling=s, singles=ones_cell(ones), D=d,
                a=','.join(map(str, a)), c=sum(a))


def text_row(row):
    return {k: vlt.cell(row[k]) for k in DECIDED_COLUMNS}


def seed_key(s, a):
    """A row's key for voldet_twist_five.row_seed, (t, h, s, a) with
    the map's name as h: the form the certified T_J = 6 job's rows took."""
    return (T, MAP, s, tuple(a))


# 4_1's key, the form the certified T_J = 6 job's plant took.
PLANT_KEY = (T, 'plant', FIG8, (4, ))


def decide_row(rec, bits=BITS, seed=vt5.CERTIFY_SEED, tau=None):
    """One row decided: its kind and checks; for a knot whose checks are
    ok, its certificate (certify, seeded by row_seed of seed and the
    row's seed_key), Vol-Det (decide_volume) and the nerve test against
    2(40 - D)G. tau, when given, is planted as the row's determinant before
    SnapPy's check. Every cell is text."""
    return text_row(decided(rec, bits, seed, tau))


def decided(rec, bits, seed, tau):
    box_only('decide_row')
    s, _, d, a, _ = rec
    row, link, checks = checked_row(rec)
    out = dict.fromkeys(DECIDED_COLUMNS, '')
    out.update(cells_of(rec))
    if tau is not None and row['kind'] == 'prime':
        row['tau'], row['rhs'] = tau, vt5.rhs_cell(tau)
        checks['snappy_det'] = int(link.determinant()) == tau
    for k in ROW_COLUMNS:
        out[k] = row[k]
    out['checks'] = vlt.checks_cell(checks)
    if row['kind'] != 'prime' or out['checks'] != 'ok':
        return out
    out['nerve_lo'] = nerve_cell(d)
    try:
        vol, tries, b, attempts = vt5.certify(
            link, bits, vt5.row_seed(seed, seed_key(s, a)))
    except vt5.NotCertified as e:
        out['attempts'] = vt5.attempts_cell(e.attempts)
        out['decision'] = 'undecided: %s' % e
        out['nerve_test'] = 'undecided'
        return out
    out['attempts'] = vt5.attempts_cell(attempts)
    vt5.decide_volume(row, vol, tries, b, bits)
    for k in ('tries', 'vol_lo', 'vol_hi', 'decision'):
        out[k] = row[k]
    out['nerve_test'] = nerve_test(out['vol_lo'], out['vol_hi'], d)
    return out


def error_row(rec, e):
    out = dict.fromkeys(DECIDED_COLUMNS, '')
    out.update(cells_of(rec), kind='error', checks='FAILED error',
               decision='error: %r' % e)
    return text_row(out)


def unreached_row(rec):
    out = dict.fromkeys(DECIDED_COLUMNS, '')
    out.update(cells_of(rec), kind='not reached', decision='not reached')
    return text_row(out)


def decide_chunk(job):
    """A chunk's rows; an error in one row is its own row. A refusal is
    raised, never a row."""
    box_only('decide_chunk')
    recs, bits = job
    out = []
    for rec in recs:
        try:
            out.append(decide_row(rec, bits))
        except Exception as e:  # recorded, never dropped
            if vt5.refusal(e):
                raise
            out.append(error_row(rec, e))
    return out


# ------------------------------------------------------- reading a row


def row_problems(row):
    """A decided row's cells read back: map E7.21, a as seven positive
    integers summing to c; checks ok; kind link, torus or prime with its
    components; a link or torus row has no volume; a knot's decision is
    decide_volume's on its own cells, rhs is rhs_cell(tau), nerve_lo is
    nerve_cell(D) and the nerve test is bound_test's on its cells. 'not
    reached' is no problem: it is counted."""
    kind = row['kind']
    if kind == 'not reached':
        return []
    out = [] if row['map'] == MAP else ['map']
    try:
        a = tuple(int(x) for x in row['a'].split(','))
        if len(a) != T or min(a) < 1 or str(sum(a)) != row['c']:
            out.append('a')
    except ValueError:
        out.append('a')
    if row['checks'] != 'ok':
        out.append('checks')
    comps = vt5.digits(row['components'])
    if kind not in ('link', 'torus', 'prime'):
        out.append('kind')
    elif comps is None or comps < 1 or (comps == 1) == (kind == 'link'):
        out.append('components')
    if kind in ('link', 'torus'):
        want = 'not a knot' if kind == 'link' else 'not hyperbolic'
        if row['decision'] != want or row['vol_lo'] or row['vol_hi']:
            out.append('decision')
        return out
    if kind != 'prime':
        return out
    tau = vt5.digits(row['tau'])
    if tau is None or tau < 1 or row['rhs'] != vt5.rhs_cell(tau):
        out.append('rhs')
    try:
        d = int(row['D'])
        if row['nerve_lo'] != nerve_cell(d):
            out.append('nerve')
    except ValueError:
        out.append('nerve')
        d = None
    decision = row['decision']
    if decision.startswith('undecided') and not row['vol_lo']:
        if row['nerve_test'] != 'undecided':
            out.append('nerve')
        return out
    if vt5.certificate_problem(row):
        out.append('certificate')
        return out
    if 'rhs' not in out:
        if vt5.volume_holds(row['vol_hi'], row['rhs']):
            want = 'holds'
        elif vt5.volume_fails(row['vol_lo'], tau):
            want = 'fails'
        else:
            want = 'undecided: interval meets 2 pi log tau'
        if decision != want:
            out.append('decision')
    if d is not None and 'nerve' not in out and (
            row['nerve_test'] != nerve_test(row['vol_lo'], row['vol_hi'], d)):
        out.append('nerve')
    return out


def parity_problems(rows):
    """Within a labelling and its singles, rows whose sizes agree mod 2
    have the same number of components. Returns the classes that
    disagree."""
    seen = collections.defaultdict(set)
    for r in rows:
        if r['kind'] in ('link', 'torus', 'prime'):
            a = tuple(int(x) % 2 for x in r['a'].split(','))
            seen[(r['labelling'], r['singles'], a)].add(r['components'])
    return sorted(k for k, v in seen.items() if len(v) > 1)


def decide_exit(rows):
    """1 when a row has a problem, when there are no rows, or when no
    row was reached; else 0. A row not reached, undecided or failing is
    an outcome, not a problem."""
    if not rows or all(r['kind'] == 'not reached' for r in rows):
        return 1
    return 1 if any(row_problems(r) for r in rows) else 0


# ------------------------------------------------------------- the files


def lines_of(columns, rows):
    return (['\t'.join(columns) + '\n']
            + ['\t'.join(vlt.cell(r[k]) for k in columns) + '\n'
               for r in rows] + ['%s\t%d\n' % (FOOTER, len(rows))])


def parse_rows(columns, lines):
    """(rows, footer count): the count is None when the footer is
    missing, a row is malformed or a line follows the footer."""
    out, total, header = [], None, '\t'.join(columns) + '\n'
    for line in lines:
        if line == header or not line.strip():
            continue
        if total is not None:
            return out, None
        total = vlt.footer(line)
        if total is not None:
            continue
        cells = line.rstrip('\n').split('\t')
        if len(cells) != len(columns):
            return out, None
        out.append(dict(zip(columns, cells)))
    return out, total


def key_of_rec(rec):
    s, ones, _, a, _ = rec
    return s, ones_cell(ones), ','.join(map(str, a))


def binding_problems(recs, rows):
    """Each rows-file record decided exactly once, by (labelling,
    singles, a), with the file's D; and, unless the row was not reached
    or erred, the file's tau. Returns the problems."""
    want = {key_of_rec(r): r for r in recs}
    got = collections.Counter(tuple(r[k] for k in KEY_COLUMNS) for r in rows)
    out = []
    if len(want) != len(recs):
        out.append('a key twice in the rows file')
    if set(got) != set(want) or any(n != 1 for n in got.values()):
        out.append('the decided keys are not the rows file\'s, once each')
    for r in rows:
        rec = want.get(tuple(r[k] for k in KEY_COLUMNS))
        if rec is None:
            continue
        if r['D'] != str(rec[2]):
            out.append('D of %s' % r['a'])
        if r['kind'] not in ('not reached', 'error') and (
                r['tau'] != str(rec[4])):
            out.append('tau of %s' % r['a'])
    return out


# ------------------------------------------------------------- the stages


def deadline_of(minutes):
    return time.monotonic() + max(60 * minutes - RESERVE, 0)


def fig8_inside(lo, hi):
    return (FIG8_LO <= fractions.Fraction(float(lo))
            and fractions.Fraction(float(hi)) <= FIG8_HI)


def shifted(cell, by=0.01):
    return repr(float(cell) + by)


def plants(bits=BITS, seed=vt5.CERTIFY_SEED, emit=print):
    """The three row plants, each (name, came out as planted)."""
    box_only('plants')
    # Third Party
    import snappy
    out = []
    # 1. 4_1 at certify, Vol-Det with tau 1, the nerve test at 2.0, and
    # the same interval moved by 0.01 outside the band both ways.
    try:
        vol, _, _, _ = vt5.certify(snappy.Link(FIG8), bits,
                                   vt5.row_seed(seed, PLANT_KEY))
        lo, hi = vt5.interval_cells(vol)
        inside = fig8_inside(lo, hi)
        wrong = (fig8_inside(shifted(lo), shifted(hi))
                 or fig8_inside(shifted(lo, -0.01), shifted(hi, -0.01)))
        fails = (not vt5.volume_holds(hi, vt5.rhs_cell(1))
                 and vt5.volume_fails(lo, 1))
        over = bound_test(lo, hi, repr(NERVE_PLANT), NERVE_PLANT) == 'over'
        emit('plant 4_1: certified [%s, %s], in [%s, %s] %s; moved by '
             '0.01, in %s; tau 1: %s; nerve bound %s: %s' %
             (lo, hi, FIG8_LO, FIG8_HI, inside, wrong,
              'fails' if fails else 'NOT fails', NERVE_PLANT,
              'over' if over else 'NOT over'))
        out.append(('4_1', inside and not wrong and fails and over))
    except Exception as e:  # a plant that raises did not come out
        if vt5.refusal(e):
            raise
        emit('plant 4_1: error %r' % e)
        out.append(('4_1', False))
    # 2. TAU_PLANT, a knot of the file, tau planted as tau + 2.
    try:
        tau = TAU_PLANT[4]
        own_row, _, own = checked_row(TAU_PLANT)
        row = decide_row(TAU_PLANT, bits, seed, tau=tau + 2)
        ok = (own_row['kind'] == 'prime' and all(own.values())
              and own_row['tau'] == tau and tau % 2 == 1
              and row['kind'] == 'prime'
              and row['checks'] == 'FAILED snappy_det'
              and row['vol_lo'] == '' and decide_exit([row]) == 1)
        emit('plant tau + 2: %s %s, tau %d planted %d: checks %s; own '
             'checks %s; decide exit %d' %
             (TAU_PLANT[0], row['a'], tau, tau + 2, row['checks'],
              vlt.checks_cell(own), decide_exit([row])))
        out.append(('tau + 2', ok))
    except Exception as e:
        if vt5.refusal(e):
            raise
        emit('plant tau + 2: error %r' % e)
        out.append(('tau + 2', False))
    # 3. LINK_PLANT, a link of the file: no volume.
    try:
        row = decide_row(LINK_PLANT, bits, seed)
        ok = (row['kind'] == 'link' and row['decision'] == 'not a knot'
              and row['checks'] == 'ok' and not row['vol_lo']
              and not row['attempts'])
        emit('plant link: %s %s: kind %s, components %s, checks %s, '
             'volume %s' % (LINK_PLANT[0], row['a'], row['kind'],
                            row['components'], row['checks'],
                            row['vol_lo'] or 'none'))
        out.append(('link', ok))
    except Exception as e:
        if vt5.refusal(e):
            raise
        emit('plant link: error %r' % e)
        out.append(('link', False))
    return out


def run_plants(args):
    """Exit 0 only when the constants, the map and the rows file hold
    and every plant came out as planted."""
    box_only('run_plants')
    v3, g = check_constants()
    print('constants: 40 v3 in %s; G in %s; 2(%d - D)G as the page for D '
          'in %s' % (40 * v3, g, NERVE, sorted(NERVE_TABLE)), flush=True)
    problems = map_problems()
    print('map %s: %s' % (MAP, '; '.join(problems) or 'as listed'),
          flush=True)
    recs, rp = read_rows(args.infile)
    print('rows: %d; %s' % (len(recs), '; '.join(rp) or 'as pulled'),
          flush=True)
    if problems or rp:
        return 1
    got = plants(args.bits)
    for name, ok in got:
        print('plant %s %s' % (name, 'as planted' if ok else 'NOT AS PLANTED'))
    return 0 if got and all(ok for _, ok in got) else 1


def pooled(work, jobs, workers, deadline):
    """work over jobs on a pool of spawned workers; a job not done by the
    deadline is None, a job that raised is its exception."""
    out = []
    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(workers) as pool:
        pending = [pool.apply_async(work, (j, )) for j in jobs]
        for res in pending:
            left = deadline - time.monotonic()
            try:
                if left <= 0 and not res.ready():
                    raise multiprocessing.TimeoutError
                out.append(res.get(timeout=max(left, 0.01)))
            except multiprocessing.TimeoutError:
                out.append(None)
            except Exception as e:  # a lost chunk
                if vt5.refusal(e):
                    raise
                out.append(e)
        pool.terminate()
    return out


def run_decide(args):
    box_only('run_decide')
    v3, g = check_constants()
    print('constants: 40 v3 in %s; G in %s' % (40 * v3, g), flush=True)
    recs, rp = read_rows(args.infile)
    if rp:
        print('rows file: %s; nothing decided' % '; '.join(rp))
        return 1
    jobs = [(recs[i:i + args.chunk], args.bits)
            for i in range(0, len(recs), args.chunk)]
    t0 = time.monotonic()
    got = pooled(decide_chunk, jobs, args.workers, deadline_of(args.minutes))
    out = []
    for (chunk, _), res in zip(jobs, got):
        if res is None:
            out += [unreached_row(r) for r in chunk]
        elif isinstance(res, Exception):
            out += [error_row(r, res) for r in chunk]
        else:
            out += res
    with open(args.outfile, 'w') as f:
        f.writelines(lines_of(DECIDED_COLUMNS, out))
    kinds = collections.Counter(r['kind'] for r in out)
    print('decided %d of %d rows in %.1f s on %d workers; %s' %
          (len(out) - kinds['not reached'], len(out), vt5.elapsed(t0),
           args.workers, ', '.join('%s %d' % kv
                                   for kv in sorted(kinds.items()))))
    print('rows with a problem %d' % sum(bool(row_problems(r)) for r in out))
    return decide_exit(out)


def closest(knots):
    """The certified knot row whose vol_hi / rhs is largest, or None."""
    done = [r for r in knots if r['vol_hi']]
    if not done:
        return None
    return max(done, key=lambda r: (float(r['vol_hi']) / float(r['rhs']),
                                    r['labelling'], r['a']))


def reading(recs, rp, rows, total):
    """The reading's lines and the outcome (True when every knot row is
    certified and Vol-Det holds on it, every row read back, the files
    bound): (lines, outcome, problems)."""
    problems = list(rp)
    if total is None or total != len(rows):
        problems.append('the decided file is not whole')
    problems += binding_problems(recs, rows)
    bad = [r for r in rows if row_problems(r)]
    parity = parity_problems(rows)
    kinds = collections.Counter(r['kind'] for r in rows)
    knots = [r for r in rows if r['kind'] == 'prime']
    decisions = collections.Counter(
        r['decision'].split(':')[0] for r in knots)
    nerve = collections.Counter(r['nerve_test'] for r in knots)
    out = ['read: rows %d (%s); decided %d; bound one to one: %s' %
           (len(recs), 'as pulled' if not rp else '; '.join(rp), len(rows),
            not problems)]
    out.append('read: kinds: ' + ', '.join(
        '%s %d' % (k, kinds[k]) for k in ('prime', 'link', 'torus', 'error',
                                          'not reached')))
    for c in sorted(ROWS_BY_C):
        at = [r for r in rows if r['c'] == str(c)]
        kc = [r for r in at if r['kind'] == 'prime']
        out.append('read: c = %d: rows %d, knots %d, Vol-Det holds %d' %
                   (c, len(at), len(kc),
                    sum(r['decision'] == 'holds' for r in kc)))
    out.append('read: knots certified %d of %d; Vol-Det holds %d, fails '
               '%d, undecided %d' %
               (sum(bool(r['vol_hi']) for r in knots), len(knots),
                decisions['holds'], decisions['fails'],
                decisions['undecided']))
    out.append('read: the nerve test: inside %d, over %d, undecided %d' %
               (nerve['inside'], nerve['over'], nerve['undecided']))
    top = closest(knots)
    if top is not None:
        out.append('read: closest knot: %s singles %s sizes %s (c = %s), '
                   'tau %s: vol_hi %s, 2 pi log tau %s, ratio %.4f' %
                   (top['labelling'], top['singles'], top['a'], top['c'],
                    top['tau'], top['vol_hi'], top['rhs'],
                    float(top['vol_hi']) / float(top['rhs'])))
    out.append('read: rows with a problem %d; parity classes that disagree '
               '%d' % (len(bad), len(parity)))
    outcome = (not problems and not bad and not parity and knots != []
               and kinds['error'] == kinds['not reached'] == 0
               and decisions['holds'] == len(knots))
    out.append('T_J = 7, the T_J = 7 job\'s %d rows: every knot certified and '
               'Vol-Det holds on each: %s' % (ROWS, outcome))
    return out, outcome, problems + ['a row with a problem'] * bool(bad)


def run_counts(args):
    """The reading. Exit 0 when the files are whole and bound and every
    row reads back, whatever the outcome; 1 otherwise."""
    recs, rp = read_rows(args.rows)
    rows, total = parse_rows(DECIDED_COLUMNS, vlt.read_lines(args.infile))
    lines, _, problems = reading(recs, rp, rows, total)
    for line in lines:
        print(line)
    return 1 if problems else 0


def init_parser():
    """Every option has a single-letter form beside its long one."""
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='verb', required=True)
    p = sub.add_parser('plants', help='the constants, the map, the rows '
                       'file and the plants (Linux only)')
    p.add_argument('-i', '--infile', required=True, help='the rows file')
    p.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    d = sub.add_parser('decide', help='kinds, certificates, tests '
                       '(Linux only)')
    d.add_argument('-i', '--infile', required=True, help='the rows file')
    d.add_argument('-o', '--outfile', required=True)
    d.add_argument('-w', '--workers', type=vt5.COUNT, default=1)
    d.add_argument('-m', '--minutes', type=vt5.MINUTES, required=True,
                   help='the stage cap; work stops %d s below it' % RESERVE)
    d.add_argument('-c', '--chunk', type=vt5.COUNT, default=CHUNK)
    d.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    n = sub.add_parser('counts', help='the reading of the two files')
    n.add_argument('-r', '--rows', required=True, help='the rows file')
    n.add_argument('-i', '--infile', required=True, help="decide's output")
    return ap


def main(argv=None):
    args = init_parser().parse_args(argv)
    return {
        'plants': run_plants,
        'decide': run_decide,
        'counts': run_counts,
    }[args.verb](args)


if __name__ == '__main__':
    sys.exit(main())
