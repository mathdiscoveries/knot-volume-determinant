"""The certified T_J = 8 job, certified volumes for the 417,798 rows
that the T_J = 8 job left at T_J = 8.

"The page" below means the working notes behind the paper. The
rows are the T_J = 8 job's out/rows.tsv (gunzipped,
SHA-256 ROWS_SHA256), on 37 maps at D = 13 to
18. The maps are read from the T_J = 8 job's out/vt8.out (SHA-256
MAPS_SHA256), which prints each map's edges and rotation. Each row is
built and decided as the certified T_J = 7 job decided its rows at t = 7: its exact
checks and SnapPy's, then for a knot its certified volume
(voldet_twist_five.certify), Vol-Det against 2 pi log tau
(decide_volume) and the nerve test against 2(46 - D)G. A link is "not
a knot" and gets no volume.

Copied, cited by blob: this is voldet_ckp7.py (blob 3a597b80f6, as
the certified T_J = 7 job ran it), with t = 8, the maps read from a file in place of
the one named map, the map's name in every row's key, the plants moved
to rows of this file, and a timed probe before the rows. `diff` of the
two files shows every change.

Stages (each a subcommand; the job's run.sh caps each):
  plants  Linux only. The constants (pi, log and v3 against SageMath; G
          against SageMath; 2(46 - D)G against the page), the maps
          against the T_J = 8 job's own list of maps, the rows file, then 4_1
          at certify, the TAU_PLANT row with tau planted as tau + 2,
          and the LINK_PLANT row. Each must come out as planted, else
          the job stops before any row.
  probe   Linux only. Every STEP-th row, timed on the pool after each
          worker is warm. Exits 3, before any other row, when the time
          it projects for the whole file is more than MARK of the
          decide stage's working time.
  decide  Linux only. Every row on a pool of spawned workers under an
          internal deadline; a row not reached is written "not
          reached".
  counts  the reading: the rows file and the decided file bound one to
          one, each decided row's cells read back, the counts, and the
          last line. It reads two files and builds no diagram, so it
          runs on the pulled files on macOS too.

usage: voldet_ckp8.py [-h] {plants,probe,decide,counts} ...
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
import re
import sys
import time

# The job's modules lie beside this file; `python -I` leaves this folder
# off sys.path, so it goes first; spawned workers inherit it.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402
import voldet_twist_seven as vt7  # noqa: E402

T = 8  # eight twist regions
CMIN = 17  # CKP's computation covers c <= 16
NERVE = 6 * T - 2  # 46
# 2(46 - D)G for the rows' D, cut to six decimals: 66 G = 60.4537292...
# at D = 13 down to 56 G = 51.2940732... at D = 18.
NERVE_TABLE = {13: '60.453729', 14: '58.621798', 15: '56.789866',
               16: '54.957935', 17: '53.126004', 18: '51.294073'}
# B(D) as the T_J = 8 job's vt8.out prints it, for the rows' D.
B_OF = {13: 15085, 14: 11270, 15: 8420, 16: 6290, 17: 4699, 18: 3511}
ROWS_SHA256 = ('858f7891e2448538afa9dcf33cbe8d3946114d0e9adb757c9e1f5e35'
               '2511053d')
MAPS_SHA256 = ('6cbb9926994b2095cc6b8c9f5dc218f58a56a92407e00ce3090caee6'
               '29ec0286')
ROWS_BY_C = {20: 232, 21: 1578, 22: 4349, 23: 8539, 24: 12505, 25: 18233,
             26: 19456, 27: 24794, 28: 38760, 29: 47157, 30: 52397,
             31: 62336, 32: 59422, 33: 30704, 34: 16608, 35: 8144,
             36: 7152, 37: 5408, 38: 24}
ROWS = sum(ROWS_BY_C.values())  # 417,798
MAPS = 37  # the maps the rows lie on
Rec = collections.namedtuple('Rec', 'map s ones d a tau')
# A map's lines in vt8.out, as voldet_twist_seven.class_lines prints
# them: its name, shape and spanning trees, then "  edges 0-5 0-1 ..."
# and "  rotation 6+ 0+ 1+ | 1- 7+ 2- | ...", a dart (e, 0) for e's
# tail (+) and (e, 1) for its head (-). plants holds each to the map of
# its name in vt7.init_levels(8), edge by edge.
MAP_LINE = re.compile(r'(E%d\.\d+): vertex degrees \(([\d, ]+)\), faces '
                      r'\(([\d, ]+)\), spanning trees \d+' % T)
MAP_NAME = re.compile(r'E%d\.\d+' % T)
STEP = 500  # the probe takes every STEP-th row
MARK = 0.8  # the probe's pass mark, a share of decide's working time
BITS = 53  # certify's first precision; it tries 4 * BITS next
CHUNK = 8  # rows per task
RESERVE = 60  # seconds an internal deadline keeps below its stage's cap
FIG8 = '4_1'
FIG8_LO, FIG8_HI = fractions.Fraction('2.029882'), fractions.Fraction(
    '2.029884')
NERVE_PLANT = 2.0
# The plants are rows of the file: the last row with an odd tau, a
# knot, and the first row, a link (tau even). Each a Rec: (map,
# labelling, singles, D, a, tau).
TAU_PLANT = Rec('E8.143', 'pppppppp', (), 14, (3, 3, 4, 4, 4, 4, 5, 5),
                11057)
LINK_PLANT = Rec('E8.06', 'bppbbppp', (), 16, (2, 3, 4, 2, 2, 4, 3, 4),
                 3564)
COLUMNS = vt7.COLUMNS  # the rows file's
KEY_COLUMNS = ('map', 'labelling', 'singles', 'a')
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
    """The nerve bound's cell, 2(46 - D)G's lower end, down."""
    if not 0 < d < NERVE:
        raise ValueError('D = %r' % (d, ))
    return repr(vt5.down(2 * (NERVE - d) * catalan_bounds()[0]))


@functools.lru_cache(maxsize=None)
def nerve_over_limit(d):
    """2(46 - D)G's upper end, up: a certified lower end at or above it
    reaches the bound."""
    return vt5.up(2 * (NERVE - d) * catalan_bounds()[1])


def nerve_table_problems():
    """NERVE is 6t - 2 = 46 and each D's cell begins with the page's
    2(46 - D)G cut to six decimals. Returns the problems."""
    out = [] if NERVE == 46 == 6 * T - 2 else ['the count is %d' % NERVE]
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


def ints_of(text):
    return tuple(int(x) for x in text.split(','))


def dart_of(text):
    """'6+' is (6, 0), edge 6's tail; '1-' is (1, 1), edge 1's head."""
    return int(text[:-1]), '+-'.index(text[-1])


def maps_of(lines):
    """{name: (the map, its printed shape)} for the eight-edge maps
    among vt8.out's lines. A map whose edges or rotation line is
    missing or malformed is left out, and so is found missing later."""
    out = {}
    for i, line in enumerate(lines[:-2]):
        m = MAP_LINE.fullmatch(line)
        e, r = lines[i + 1], lines[i + 2]
        if not m or not e.startswith('  edges ') or not r.startswith(
                '  rotation '):
            continue
        try:
            edges = tuple(tuple(int(x) for x in pair.split('-'))
                          for pair in e.split()[1:])
            rot = tuple(tuple(dart_of(d) for d in darts.split())
                        for darts in r[len('  rotation '):].split(' | '))
            shape = (ints_of(m.group(2)), ints_of(m.group(3)))
        except ValueError:
            continue
        out[m.group(1)] = (vlt.H(m.group(1), len(rot), edges, rot), shape)
    return out


def maps_problems(data):
    """The maps file's bytes against the T_J = 8 job's pull: its SHA-256, and
    each map it prints against its printed shape, with T edges, every
    dart once. Box only: it takes the shape of every map of the file.
    Returns ({name: map}, problems)."""
    box_only('maps_problems')
    out = [] if hashlib.sha256(data).hexdigest() == MAPS_SHA256 else [
        'sha256']
    maps = {}
    for name, (h, shape) in sorted(maps_of(data.decode().split('\n')).items()):
        darts = sorted(d for darts in h.rot for d in darts)
        if (len(h.edges) != T or vt7.shape(h) != shape
                or darts != [(e, end) for e in range(T) for end in (0, 1)]):
            out.append('map %s' % name)
        maps[name] = h
    return maps, out


def read_maps(path):
    with open(path, 'rb') as f:
        return maps_problems(f.read())


def map_problems(maps, names, levels=None):
    """Each of the rows' maps, by name, against the map of its name in
    vt7.init_levels(8) (Linux only), edge by edge and dart by dart: the
    rows' labellings name its edges by index. Returns the problems."""
    if levels is None:
        levels = vt7.init_levels(T)
    listed = collections.defaultdict(list)
    for h in levels[T]:
        listed[h.name].append(h)
    out = [] if len(names) == MAPS else ['%d maps in the rows' % len(names)]
    for name in sorted(names):
        found = listed[name]
        if name not in maps:
            out.append('%s is not in the maps file' % name)
        elif len(found) != 1:
            out.append('%d maps named %s' % (len(found), name))
        elif (found[0].n, found[0].edges, found[0].rot) != (
                maps[name].n, maps[name].edges, maps[name].rot):
            out.append('%s differs from the listed map' % name)
    return out


# -------------------------------------------------------------- the rows


def ones_of(cell):
    return () if cell == '-' else tuple(int(x) for x in cell.split(','))


def ones_cell(ones):
    return ','.join(map(str, ones)) if ones else '-'


def record_of(row):
    """A rows-file row's record, a Rec (map, s, ones, D, a, tau)."""
    return Rec(row['map'], row['labelling'], ones_of(row['singles']),
               int(row['D']), tuple(int(x) for x in row['a'].split(',')),
               int(row['tau']))


def rows_problems(data):
    """The rows file's bytes against the T_J = 8 job's pull: its SHA-256, its
    header, ROWS rows by c as ROWS_BY_C on MAPS maps, each with eight
    sizes whose ones are the singles, a D of B_OF and its B. Returns
    (records, problems)."""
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
        _, s, ones, d, a, _ = rec
        if (not MAP_NAME.fullmatch(rec.map) or len(s) != T or len(a) != T
                or ones != tuple(e for e in range(T) if a[e] == 1)
                or int(row['c']) != sum(a) or d not in B_OF
                or row['B'] != str(B_OF.get(d))):
            out.append('row %r' % line)
        by_c[sum(a)] += 1
        recs.append(rec)
    if dict(by_c) != ROWS_BY_C:
        out.append('by c %s' % sorted(by_c.items()))
    if len({rec.map for rec in recs}) != MAPS:
        out.append('maps %d' % len({rec.map for rec in recs}))
    return recs, out


def read_rows(path):
    with open(path, 'rb') as f:
        return rows_problems(f.read())


def exact_row(h, rec, det=vlt.bareiss):
    """A row's cells before any volume: voldet_low_twist's exact checks
    on the row's map h, merge_free (eight twist regions), the file's
    tau and D and the singles; its kind and its rhs cell. Returns the
    row cells, the PD code and the checks."""
    _, s, ones, d, a, tau = rec
    mac_guard(a)
    if h.name != rec.map:
        raise ValueError('the map %s for a row on %s' % (h.name, rec.map))
    g, pd, comps, want, checks = vlt.checks_of(h, s, a, det)
    twists = vlt.twist_regions(g)
    checks['merge_free'] = twists == T == len(h.edges)
    checks['rows_tau'] = want == tau
    checks['rows_D'] = vt7.best_nerve(h, s, ones) == d
    row = dict(tau=want, components=comps, twists=twists, kind='prime',
               rhs=vt5.rhs_cell(want), decision='')
    if comps > 1:
        row['kind'], row['decision'] = 'link', 'not a knot'
    elif vlt.is_torus(g):
        row['kind'], row['decision'] = 'torus', 'not hyperbolic'
    return row, pd, checks


def checked_row(h, rec):
    """exact_row with Sage's determinant, and for a knot SnapPy's
    crossings, alternating and det checks. Returns the row, the SnapPy
    link (None unless prime) and the checks."""
    box_only('checked_row')
    # Third Party
    import snappy
    from sage.all import ZZ, matrix

    def sage_det(m):
        return int(matrix(ZZ, m).det()) if m else 1

    row, pd, checks = exact_row(h, rec, sage_det)
    link = None
    if row['kind'] == 'prime':
        link = snappy.Link(pd)
        checks['snappy_crossings'] = len(link.crossings) == sum(rec.a)
        checks['snappy_alternating'] = bool(link.is_alternating())
        checks['snappy_det'] = int(link.determinant()) == row['tau']
    return row, link, checks


def cells_of(rec):
    name, s, ones, d, a, _ = rec
    return dict(map=name, labelling=s, singles=ones_cell(ones), D=d,
                a=','.join(map(str, a)), c=sum(a))


def text_row(row):
    return {k: vlt.cell(row[k]) for k in DECIDED_COLUMNS}


def seed_key(rec):
    """A row's key for voldet_twist_five.row_seed, (t, h, s, a) with
    the map's name as h: the form the certified T_J = 6 job's rows took."""
    return (T, rec.map, rec.s, tuple(rec.a))


# 4_1's key, the form the certified T_J = 6 job's plant took.
PLANT_KEY = (T, 'plant', FIG8, (4, ))


def decide_row(h, rec, bits=BITS, seed=vt5.CERTIFY_SEED, tau=None):
    """One row decided: its kind and checks; for a knot whose checks are
    ok, its certificate (certify, seeded by row_seed of seed and the
    row's seed_key), Vol-Det (decide_volume) and the nerve test against
    2(46 - D)G. tau, when given, is planted as the row's determinant before
    SnapPy's check. Every cell is text."""
    return text_row(decided(h, rec, bits, seed, tau))


def decided(h, rec, bits, seed, tau):
    box_only('decide_row')
    d = rec.d
    row, link, checks = checked_row(h, rec)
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
            link, bits, vt5.row_seed(seed, seed_key(rec)))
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
    """A chunk's rows, each (its map, its record); an error in one row
    is its own row. A refusal is raised, never a row."""
    box_only('decide_chunk')
    pairs, bits = job
    out = []
    for h, rec in pairs:
        try:
            out.append(decide_row(h, rec, bits))
        except Exception as e:  # recorded, never dropped
            if vt5.refusal(e):
                raise
            out.append(error_row(rec, e))
    return out


def timed_chunk(job):
    """decide_chunk with its seconds, taken after the worker is warm:
    SnapPy and SageMath are imported before the clock starts."""
    box_only('timed_chunk')
    # Third Party
    import snappy  # noqa: F401
    from sage.all import ZZ, matrix  # noqa: F401
    t0 = time.monotonic()
    return decide_chunk(job), time.monotonic() - t0


# ------------------------------------------------------- reading a row


def row_problems(row):
    """A decided row's cells read back: a map's name, a as eight positive
    integers summing to c; checks ok; kind link, torus or prime with its
    components; a link or torus row has no volume; a knot's decision is
    decide_volume's on its own cells, rhs is rhs_cell(tau), nerve_lo is
    nerve_cell(D) and the nerve test is bound_test's on its cells. 'not
    reached' is no problem: it is counted."""
    kind = row['kind']
    if kind == 'not reached':
        return []
    out = [] if MAP_NAME.fullmatch(row['map']) else ['map']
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
    """Within a map's labelling and its singles, rows whose sizes agree
    mod 2 have the same number of components. Returns the classes that
    disagree."""
    seen = collections.defaultdict(set)
    for r in rows:
        if r['kind'] in ('link', 'torus', 'prime'):
            a = tuple(int(x) % 2 for x in r['a'].split(','))
            seen[(r['map'], r['labelling'], r['singles'],
                  a)].add(r['components'])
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
    name, s, ones, _, a, _ = rec
    return name, s, ones_cell(ones), ','.join(map(str, a))


def binding_problems(recs, rows):
    """Each rows-file record decided exactly once, by (map, labelling,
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
        if r['D'] != str(rec.d):
            out.append('D of %s' % r['a'])
        if r['kind'] not in ('not reached', 'error') and (
                r['tau'] != str(rec.tau)):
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


def plants(maps, bits=BITS, seed=vt5.CERTIFY_SEED, emit=print):
    """The three row plants, each (name, came out as planted). maps is
    {name: map}, with the two plant rows' maps in it."""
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
        tau, h = TAU_PLANT.tau, maps[TAU_PLANT.map]
        own_row, _, own = checked_row(h, TAU_PLANT)
        row = decide_row(h, TAU_PLANT, bits, seed, tau=tau + 2)
        ok = (own_row['kind'] == 'prime' and all(own.values())
              and own_row['tau'] == tau and tau % 2 == 1
              and row['kind'] == 'prime'
              and row['checks'] == 'FAILED snappy_det'
              and row['vol_lo'] == '' and decide_exit([row]) == 1)
        emit('plant tau + 2: %s %s, tau %d planted %d: checks %s; own '
             'checks %s; decide exit %d' %
             (TAU_PLANT.map, row['a'], tau, tau + 2, row['checks'],
              vlt.checks_cell(own), decide_exit([row])))
        out.append(('tau + 2', ok))
    except Exception as e:
        if vt5.refusal(e):
            raise
        emit('plant tau + 2: error %r' % e)
        out.append(('tau + 2', False))
    # 3. LINK_PLANT, a link of the file: no volume.
    try:
        row = decide_row(maps[LINK_PLANT.map], LINK_PLANT, bits, seed)
        ok = (row['kind'] == 'link' and row['decision'] == 'not a knot'
              and row['checks'] == 'ok' and not row['vol_lo']
              and not row['attempts'])
        emit('plant link: %s %s: kind %s, components %s, checks %s, '
             'volume %s' % (LINK_PLANT.map, row['a'], row['kind'],
                            row['components'], row['checks'],
                            row['vol_lo'] or 'none'))
        out.append(('link', ok))
    except Exception as e:
        if vt5.refusal(e):
            raise
        emit('plant link: error %r' % e)
        out.append(('link', False))
    return out


def inputs_of(args):
    """The two input files read: (maps, records, problems). A row whose
    map the maps file lacks is a problem."""
    maps, mp = read_maps(args.maps)
    recs, rp = read_rows(args.infile)
    lost = sorted({rec.map for rec in recs} - set(maps))
    return maps, recs, mp + rp + ['no map %s' % name for name in lost]


def run_plants(args):
    """Exit 0 only when the constants, the maps and the rows file hold
    and every plant came out as planted."""
    box_only('run_plants')
    v3, g = check_constants()
    print('constants: 40 v3 in %s; G in %s; 2(%d - D)G as the page for D '
          'in %s' % (40 * v3, g, NERVE, sorted(NERVE_TABLE)), flush=True)
    maps, recs, rp = inputs_of(args)
    print('rows: %d; maps read %d; %s' %
          (len(recs), len(maps), '; '.join(rp) or 'as pulled'), flush=True)
    if rp:
        return 1
    names = {rec.map for rec in recs}
    problems = map_problems(maps, names)
    print('maps %d: %s' % (len(names), '; '.join(problems) or 'as listed'),
          flush=True)
    if problems:
        return 1
    got = plants(maps, args.bits)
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


def jobs_of(maps, recs, chunk, bits):
    return [([(maps[rec.map], rec) for rec in recs[i:i + chunk]], bits)
            for i in range(0, len(recs), chunk)]


def projected(seconds, sample, rows, workers):
    """The minutes the whole file would take on the workers, from the
    sample's worker-seconds."""
    return seconds / sample * rows / workers / 60


def run_probe(args):
    """Every STEP-th row, timed. Exit 0 when each sampled row was
    reached and read back and the projection is at most MARK of the
    decide stage's working time; 3 when the projection is over; 1
    otherwise."""
    box_only('run_probe')
    maps, recs, rp = inputs_of(args)
    if rp:
        print('inputs: %s; nothing timed' % '; '.join(rp))
        return 1
    sample = recs[::args.step]
    jobs = jobs_of(maps, sample, args.chunk, args.bits)
    t0 = time.monotonic()
    got = pooled(timed_chunk, jobs, args.workers, deadline_of(args.minutes))
    if any(res is None or isinstance(res, Exception) for res in got):
        print('probe: a chunk was not reached or was lost')
        return 1
    rows = [r for res in got for r in res[0]]
    seconds = sum(res[1] for res in got)
    kinds = collections.Counter(r['kind'] for r in rows)
    bad = sum(bool(row_problems(r)) for r in rows)
    minutes = projected(seconds, len(rows), len(recs), args.workers)
    room = MARK * max(60 * args.decide - RESERVE, 0) / 60
    print('probe: %d rows (every %dth) in %.1f s on %d workers, %.1f '
          'worker-seconds; %s; rows with a problem %d' %
          (len(rows), args.step, vt5.elapsed(t0), args.workers, seconds,
           ', '.join('%s %d' % kv for kv in sorted(kinds.items())), bad))
    print('probe: %d rows would take %.1f minutes on %d workers; the '
          'mark is %.1f (%.2f of decide\'s %d minutes less %d s): %s' %
          (len(recs), minutes, args.workers, room, MARK, args.decide,
           RESERVE, 'inside' if minutes <= room else 'OVER'))
    if bad or decide_exit(rows):
        return 1
    return 0 if minutes <= room else 3


def run_decide(args):
    box_only('run_decide')
    v3, g = check_constants()
    print('constants: 40 v3 in %s; G in %s' % (40 * v3, g), flush=True)
    maps, recs, rp = inputs_of(args)
    if rp:
        print('inputs: %s; nothing decided' % '; '.join(rp))
        return 1
    jobs = jobs_of(maps, recs, args.chunk, args.bits)
    t0 = time.monotonic()
    got = pooled(decide_chunk, jobs, args.workers, deadline_of(args.minutes))
    out = []
    for (chunk, _), res in zip(jobs, got):
        if res is None:
            out += [unreached_row(r) for _, r in chunk]
        elif isinstance(res, Exception):
            out += [error_row(r, res) for _, r in chunk]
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
                                    r['map'], r['labelling'], r['a']))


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
        out.append('read: closest knot: %s %s singles %s sizes %s (c = '
                   '%s), tau %s: vol_hi %s, 2 pi log tau %s, ratio %.4f' %
                   (top['map'], top['labelling'], top['singles'], top['a'],
                    top['c'],
                    top['tau'], top['vol_hi'], top['rhs'],
                    float(top['vol_hi']) / float(top['rhs'])))
    out.append('read: rows with a problem %d; parity classes that disagree '
               '%d' % (len(bad), len(parity)))
    outcome = (not problems and not bad and not parity and knots != []
               and kinds['error'] == kinds['not reached'] == 0
               and decisions['holds'] == len(knots))
    out.append('T_J = 8, the T_J = 8 job\'s %d rows: every knot certified and '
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
    p = sub.add_parser('plants', help='the constants, the maps, the rows '
                       'file and the plants (Linux only)')
    p.add_argument('-i', '--infile', required=True, help='the rows file')
    p.add_argument('-a', '--maps', required=True, help='the maps file')
    p.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    t = sub.add_parser('probe', help='a timed sample of the rows '
                       '(Linux only)')
    t.add_argument('-i', '--infile', required=True, help='the rows file')
    t.add_argument('-a', '--maps', required=True, help='the maps file')
    t.add_argument('-w', '--workers', type=vt5.COUNT, default=1)
    t.add_argument('-m', '--minutes', type=vt5.MINUTES, required=True,
                   help='the stage cap; work stops %d s below it' % RESERVE)
    t.add_argument('-d', '--decide', type=vt5.MINUTES, required=True,
                   help="the decide stage's cap, which the projection is "
                   'held to')
    t.add_argument('-s', '--step', type=vt5.COUNT, default=STEP)
    t.add_argument('-c', '--chunk', type=vt5.COUNT, default=CHUNK)
    t.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    d = sub.add_parser('decide', help='kinds, certificates, tests '
                       '(Linux only)')
    d.add_argument('-i', '--infile', required=True, help='the rows file')
    d.add_argument('-a', '--maps', required=True, help='the maps file')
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
        'probe': run_probe,
        'decide': run_decide,
        'counts': run_counts,
    }[args.verb](args)


if __name__ == '__main__':
    sys.exit(main())
