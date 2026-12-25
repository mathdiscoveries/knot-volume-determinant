"""Certificates by other routes for the one
knot that the certified T_J = 8 job left undecided at T_J = 8.

"The page" below means the working notes behind the paper. The knot is ROW, a row
of the T_J = 8 job's rows file (map E8.76, labelling ppppbbpp, sizes
4,6,4,6,2,2,3,7, c = 34, tau 8,393). the certified T_J = 8 job's certify passed over
each of its 65 triangulations as "contains negatively oriented
tetrahedra"; that row's attempts cell in the certified T_J = 8 job's decided file
has SHA-256 ATTEMPTS_SHA256. A certificate
needs a triangulation whose tetrahedra are all positively oriented, so
the same knot's complement is tried here by other routes. Each try is
recorded as voldet_twist_five.certify records its tries, and each route
stops at its first certificate:

  again    the certified T_J = 8 job's call unchanged: certify at row_seed(5005, the
           row's key). Its attempts cell is held to ATTEMPTS_SHA256.
  more     the exterior, then up to MORE randomized triangulations of
           it, under each seed of MORE_SEEDS. Each try starts from the
           diagram's own triangulation, as certify's tries do.
  walk     one exterior randomized again and again: try i is try
           i - 1's triangulation randomized once more, up to MORE
           tries under each seed of WALK_SEEDS, so the tries move away
           from the diagram's own triangulation.
  canon    the exterior, randomized once after the first try, then
           canonize(): SnapPy's retriangulation from the canonical
           cell decomposition. Up to CANON tries under each of
           CANON_SEEDS.
  mirror   the mirror image's exterior, tried as certify tries.
  diagram  another diagram of the same knot: BACKTRACK random
           Reidemeister moves and simplify('global'), under each seed
           of DIAGRAM_SEEDS, held to one component and the row's tau,
           then tried as certify tries.

A route's run is one (route, seed) job. The knot's reading: every
certified interval must meet every other; Vol-Det holds when a
certified upper end lies below 2 pi log tau, and the nerve test reads
the same intervals against 2(46 - D)G.

The job is also the test of a proof step ("The
undecided row is a certified row's mirror image"): ROW's knot is the
mirror image of TWIN's, the row with sizes 6,4,6,4,2,2,3,7 on the same
map and labelling, so every certificate of ROW must meet the certified T_J = 8 job's
certificate of TWIN, TWIN_CELLS. The reading counts those that do.

Stages (each a subcommand; the job's run.sh caps each):
  plants  Linux only. the certified T_J = 8 job's constants, the two input files, ROW,
          NEIGHBOUR and TWIN as rows of the file with ok checks, then
          4_1 by every route (certified inside [2.029882, 2.029884]),
          NEIGHBOUR by every route (an interval meeting the certified T_J = 8 job's
          certificate of it; again, the same cells) and TWIN by again
          (the certified T_J = 8 job's cells of it). Each must come out as planted,
          else the job stops before ROW.
  routes  Linux only. ROW by every job, on a pool, under an internal
          deadline; a job not done by it is written "not reached".
  counts  the reading of the routes file. It builds no diagram, so it
          runs on the pulled file on macOS too.

usage: voldet_cert8d.py [-h] {plants,routes,counts} ...
"""
# Standard Library
import argparse
import collections
import hashlib
import os
import random
import sys

# The job's modules lie beside this file; `python -I` leaves this folder
# off sys.path, so it goes first; spawned workers inherit it.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import voldet_ckp8 as ckp  # noqa: E402
import voldet_low_twist as vlt  # noqa: E402
import voldet_twist_five as vt5  # noqa: E402

Rec = ckp.Rec
ROW = Rec('E8.76', 'ppppbbpp', (), 15, (4, 6, 4, 6, 2, 2, 3, 7), 8393)
ATTEMPTS_SHA256 = ('8612db69becfcf43fd56592c4a40de31'
                   'b93e3bea80460a766d4e3a8ef23afb59')
ATTEMPTS = 65  # tries in that cell: the first and TRIES randomized
# The first certified knot of the certified T_J = 8 job's decided file on ROW's map and
# labelling at c = 34, with its cells there (certified at try 2).
NEIGHBOUR = Rec('E8.76', 'ppppbbpp', (), 15, (5, 5, 5, 6, 2, 2, 7, 2),
                8203)
NEIGHBOUR_CELLS = ('33.62504405016931', '33.62504405058464')
NEIGHBOUR_TRIES = '2'
# The row the certified T_J = 8 job certified whose knot is ROW's mirror image, with
# its cells there (certified at try 0).
TWIN = Rec('E8.76', 'ppppbbpp', (), 15, (6, 4, 6, 4, 2, 2, 3, 7), 8393)
TWIN_CELLS = ('34.06806413866831', '34.06806413910177')
TWIN_TRIES = '0'
BITS = ckp.BITS  # 53, then 4 * 53, as certify
TRIES = vt5.TRIES  # 64 randomized tries after the first, as certify
MORE = 1000
CANON = 8
BACKTRACK = 60
MORE_SEEDS = (5101, 5102, 5103)
WALK_SEEDS = (5501, 5502)
CANON_SEEDS = (5201, 5202)
MIRROR_SEEDS = (5301, )
DIAGRAM_SEEDS = (5401, 5402, 5403, 5404, 5405, 5406)
ROUTES = ('again', 'more', 'walk', 'canon', 'mirror', 'diagram')
COLUMNS = ('route', 'seed', 'crossings', 'outcome', 'tries', 'bits',
           'vol_lo', 'vol_hi', 'count', 'attempts')
FOOTER = vlt.FOOTER


def jobs_of(bits=BITS):
    """Every (route, seed) job, in the routes file's order."""
    out = [('again', vt5.row_seed(vt5.CERTIFY_SEED, ckp.seed_key(ROW)))]
    for route, seeds in (('more', MORE_SEEDS), ('walk', WALK_SEEDS),
                         ('canon', CANON_SEEDS),
                         ('mirror', MIRROR_SEEDS),
                         ('diagram', DIAGRAM_SEEDS)):
        out += [(route, s) for s in seeds]
    return out


# ------------------------------------------------------------ the routes


def tried(make, count, bits):
    """voldet_twist_five.certify's loop over the manifolds make(0) to
    make(count): a try whose solution type is not GEOMETRIC is passed
    over, each other verified at bits, then at 4 * bits. Returns (vol,
    try, bits, attempts) at the first certificate; raises
    vt5.NotCertified carrying the attempts."""
    ckp.box_only('tried')
    attempts, err, seen = [], None, collections.Counter()
    for i in range(count + 1):
        kind = sig = ''
        try:
            m = make(i)
            kind = m.solution_type()
            sig = vt5.isosig(m)
        except Exception as e:  # recorded; the next try follows
            if vt5.refusal(e):
                raise
            err = '%r before a certificate' % e
            seen['error'] += 1
            attempts.append((i, kind, '', err, sig))
            continue
        seen[kind] += 1
        if kind != vt5.GEOMETRIC:
            err = kind
            attempts.append((i, kind, '', 'passed over', sig))
            continue
        for b in (bits, 4 * bits):
            try:
                if m.verify_hyperbolicity(bits_prec=b)[0]:
                    vol = m.volume(verified=True, bits_prec=b)
                    attempts.append((i, kind, b, 'certified', sig))
                    return vol, i, b, tuple(attempts)
                err = 'hyperbolicity not verified at %d bits' % b
            except Exception as e:  # a failed certificate: try another
                err = '%r at %d bits' % (e, b)
            attempts.append((i, kind, b, err, sig))
    raise vt5.NotCertified(
        'not certified: %s; solution types: %s' %
        (err, ', '.join('%s %d' % kv for kv in sorted(seen.items()))),
        tuple(attempts))


def randomized(make):
    """Try i: make()'s exterior, randomized once when i > 0."""

    def out(i):
        m = make()
        if i:
            m.randomize()
        return m

    return out


def walked(make):
    """Try 0: make()'s exterior. Try i: the triangulation try i - 1
    left, randomized once more. tried calls the tries in order."""
    held = []

    def out(i):
        if not held:
            held.append(make())
        if i:
            held[0].randomize()
        return held[0]

    return out


def canonized(link):
    def out(i):
        m = link.exterior()
        if i:
            m.randomize()
        m.canonize()
        return m

    return out


def other_diagram(link, seed, steps=BACKTRACK):
    """A diagram of the same knot: steps random Reidemeister moves, then
    simplify('global'), with Python's generator seeded by seed."""
    ckp.box_only('other_diagram')
    random.seed(seed)
    out = link.copy()
    out.backtrack(steps=steps)
    out.simplify('global')
    return out


def route_run(link, route, seed, tau, bits=BITS):
    """One job on a built knot: (crossings, vol, try, bits, attempts),
    vol None when not certified. Raises vt5.NotCertified as certify
    does; a diagram that is not one component of determinant tau raises
    ValueError before any try."""
    ckp.box_only('route_run')
    vt5.seed_kernel(seed)
    crossings = len(link.crossings)
    if route == 'again':
        return (crossings, ) + vt5.certify(link, bits, seed)
    if route == 'more':
        return (crossings, ) + tried(randomized(link.exterior), MORE, bits)
    if route == 'walk':
        return (crossings, ) + tried(walked(link.exterior), MORE, bits)
    if route == 'canon':
        return (crossings, ) + tried(canonized(link), CANON, bits)
    if route == 'mirror':
        m = link.mirror()
        return (crossings, ) + tried(randomized(m.exterior), TRIES, bits)
    if route == 'diagram':
        d = other_diagram(link, seed)
        comps, det = len(d.link_components), int(d.determinant())
        if comps != 1 or det != tau:
            raise ValueError('the diagram has %d components and '
                             'determinant %d' % (comps, det))
        return (len(d.crossings), ) + tried(randomized(d.exterior), TRIES,
                                           bits)
    raise ValueError('no route %r' % route)


def route_row(link, route, seed, tau, bits=BITS):
    """One job's row of the routes file, every cell text."""
    out = dict.fromkeys(COLUMNS, '')
    out.update(route=route, seed=str(seed))
    try:
        crossings, vol, i, b, attempts = route_run(link, route, seed, tau,
                                                   bits)
        out['vol_lo'], out['vol_hi'] = vt5.interval_cells(vol)
        out.update(outcome='certified', tries=str(i), bits=str(b),
                   crossings=str(crossings))
    except vt5.NotCertified as e:
        attempts = e.attempts
        out['outcome'] = str(e)
    except Exception as e:  # recorded, never dropped
        if vt5.refusal(e):
            raise
        attempts = ()
        out['outcome'] = 'error: %r' % e
    out['count'] = str(len(attempts))
    out['attempts'] = vt5.attempts_cell(attempts)
    return out


def built(h, rec):
    """The row's knot from its map: checked_row's kind and checks, which
    must be a prime knot with every check ok."""
    row, link, checks = ckp.checked_row(h, rec)
    if row['kind'] != 'prime' or not all(checks.values()):
        raise ValueError('%s %s: kind %s, checks %s' %
                         (rec.map, rec.a, row['kind'],
                          vlt.checks_cell(checks)))
    return link


def run_job(job):
    """A pool task: (h, rec, route, seed, bits) to its row."""
    ckp.box_only('run_job')
    h, rec, route, seed, bits = job
    return route_row(built(h, rec), route, seed, rec.tau, bits)


# ------------------------------------------------------------ the plants


def plants(maps, bits=BITS, emit=print):
    """4_1 and NEIGHBOUR by every route, each (name, came out as
    planted)."""
    ckp.box_only('plants')
    # Third Party
    import snappy
    out = []
    seeds = {route: seed for route, seed in reversed(jobs_of(bits))}
    for route in ROUTES:
        name = '4_1 by %s' % route
        row = route_row(snappy.Link(ckp.FIG8), route, seeds[route], 5,
                        bits)
        ok = (row['outcome'] == 'certified'
              and ckp.fig8_inside(row['vol_lo'], row['vol_hi']))
        emit('plant %s: %s [%s, %s]' %
             (name, row['outcome'], row['vol_lo'], row['vol_hi']))
        out.append((name, ok))
    link = built(maps[NEIGHBOUR.map], NEIGHBOUR)
    lo, hi = NEIGHBOUR_CELLS
    for route in ROUTES:
        name = 'neighbour by %s' % route
        row = route_row(link, route, vt5.row_seed(
            vt5.CERTIFY_SEED, ckp.seed_key(NEIGHBOUR))
            if route == 'again' else seeds[route], NEIGHBOUR.tau, bits)
        ok = row['outcome'] == 'certified' and meets(
            (row['vol_lo'], row['vol_hi']), NEIGHBOUR_CELLS)
        if route == 'again':
            ok = ok and (row['vol_lo'], row['vol_hi'], row['tries']) == (
                lo, hi, NEIGHBOUR_TRIES)
        emit('plant %s: %s at try %s [%s, %s]; the certified T_J = 8 job [%s, %s] at try '
             '%s' % (name, row['outcome'], row['tries'], row['vol_lo'],
                     row['vol_hi'], lo, hi, NEIGHBOUR_TRIES))
        out.append((name, ok))
    row = route_row(built(maps[TWIN.map], TWIN), 'again', vt5.row_seed(
        vt5.CERTIFY_SEED, ckp.seed_key(TWIN)), TWIN.tau, bits)
    emit('plant twin by again: %s at try %s [%s, %s]; the certified T_J = 8 job [%s, %s] '
         'at try %s' % ((row['outcome'], row['tries'], row['vol_lo'],
                         row['vol_hi']) + TWIN_CELLS + (TWIN_TRIES, )))
    out.append(('twin by again',
                (row['vol_lo'], row['vol_hi'], row['tries']) == TWIN_CELLS
                + (TWIN_TRIES, )))
    return out


def inputs(args):
    """The two input files, every map of the rows checked against
    the T_J = 8 job's list as the certified T_J = 8 job checked them (map_problems wants all
    of the rows' maps, not this job's one), and the three rows found in
    the file: (maps, problems)."""
    maps, recs, rp = ckp.inputs_of(args)
    if rp:
        return maps, rp
    out = ckp.map_problems(maps, {rec.map for rec in recs})
    have = set(recs)
    out += ['no row %s %s' % (r.map, r.a) for r in (ROW, NEIGHBOUR, TWIN)
            if r not in have]
    return maps, out


def run_plants(args):
    """Exit 0 only when the constants and the inputs hold and every
    plant came out as planted."""
    ckp.box_only('run_plants')
    v3, g = ckp.check_constants()
    print('constants: 40 v3 in %s; G in %s' % (40 * v3, g), flush=True)
    maps, problems = inputs(args)
    print('inputs: %s' % ('; '.join(problems) or 'as pulled'), flush=True)
    if problems:
        return 1
    got = plants(maps, args.bits)
    for name, ok in got:
        print('plant %s %s' % (name, 'as planted' if ok else 'NOT AS PLANTED'))
    return 0 if got and all(ok for _, ok in got) else 1


def run_routes(args):
    """ROW by every job. Exit 0 when every job returned its row; 1 when
    one was not reached or lost (its row is written so)."""
    ckp.box_only('run_routes')
    maps, problems = inputs(args)
    if problems:
        print('inputs: %s' % '; '.join(problems))
        return 1
    jobs = [(maps[ROW.map], ROW, route, seed, args.bits)
            for route, seed in jobs_of(args.bits)]
    got = ckp.pooled(run_job, jobs, args.workers,
                     ckp.deadline_of(args.minutes))
    rows, code = [], 0
    for (_, _, route, seed, _), row in zip(jobs, got):
        if not isinstance(row, dict):
            code = 1
            row = dict.fromkeys(COLUMNS, '')
            row.update(route=route, seed=str(seed),
                       outcome='not reached' if row is None else
                       'lost: %r' % (row, ))
        rows.append(row)
        print('%s %s: %s' % (route, seed, row['outcome']), flush=True)
    with open(args.outfile, 'w') as f:
        f.write(''.join(ckp.lines_of(COLUMNS, rows)))
    return code


# ----------------------------------------------------------- the reading


def meets(a, b):
    """Two intervals of cells meet."""
    return float(a[0]) <= float(b[1]) and float(b[0]) <= float(a[1])


def row_problems(row):
    """A routes-file row against its own cells."""
    out = []
    if row['route'] not in ROUTES:
        out.append('route')
    certified = row['outcome'] == 'certified'
    try:
        if certified and not (float(row['vol_lo']) <= float(row['vol_hi'])):
            out.append('interval')
    except ValueError:
        out.append('interval')
    if certified != bool(row['vol_hi']) or certified != bool(row['vol_lo']):
        out.append('interval')
    if row['attempts'] and str(len(row['attempts'].split(';'))) != (
            row['count']):
        out.append('count')
    return out


def again_as_before(rows):
    """The again row's attempts cell is the certified T_J = 8 job's, byte for byte."""
    again = [r for r in rows if r['route'] == 'again']
    return len(again) == 1 and hashlib.sha256(
        again[0]['attempts'].encode()).hexdigest() == ATTEMPTS_SHA256


def reading(rows, total):
    """The counts' lines, the outcome (Vol-Det holds for ROW by a
    certificate, with every certified interval meeting every other and
    TWIN's) and the problems."""
    problems = []
    if total != len(rows):
        problems.append('footer %s for %d rows' % (total, len(rows)))
    want = [(r, str(s)) for r, s in jobs_of()]
    if [(r['route'], r['seed']) for r in rows] != want:
        problems.append('the jobs are not the plan\'s')
    bad = [r for r in rows if row_problems(r)]
    cert = [r for r in rows if r['outcome'] == 'certified' and r not in bad]
    rhs, nerve = vt5.rhs_cell(ROW.tau), ckp.nerve_cell(ROW.d)
    out = []
    for r in rows:
        out.append('read: %s %s: %s%s' % (
            r['route'], r['seed'], r['outcome'].split(';')[0],
            ' at try %s, %s bits, crossings %s: [%s, %s]' %
            (r['tries'], r['bits'], r['crossings'], r['vol_lo'],
             r['vol_hi']) if r in cert else ', tries %s' % r['count']))
    agree = all(meets((a['vol_lo'], a['vol_hi']), (b['vol_lo'], b['vol_hi']))
                for a in cert for b in cert)
    holds = [r for r in cert if vt5.volume_holds(r['vol_hi'], rhs)]
    fails = [r for r in cert if vt5.volume_fails(r['vol_lo'], ROW.tau)]
    inside = [r for r in cert
              if ckp.nerve_test(r['vol_lo'], r['vol_hi'], ROW.d) == 'inside']
    twin = [r for r in cert
            if meets((r['vol_lo'], r['vol_hi']), TWIN_CELLS)]
    routes = sorted({r['route'] for r in cert}, key=ROUTES.index)
    out.append('read: again as the certified T_J = 8 job (attempts cell, SHA-256): %s' %
               again_as_before(rows))
    out.append('read: certified by %d of %d jobs, routes %s; every two '
               'intervals meet: %s' % (len(cert), len(rows),
                                       ', '.join(routes) or 'none', agree))
    out.append('read: 2 pi log %d = %s: below it %d, at or above its upper '
               'end %d; the nerve bound 2(46 - %d)G = %s: inside %d' %
               (ROW.tau, rhs, len(holds), len(fails), ROW.d, nerve,
                len(inside)))
    out.append('read: the mirror row\'s certificate in the certified T_J = 8 job [%s, '
               '%s]: certified intervals meeting it %d of %d' %
               (TWIN_CELLS + (len(twin), len(cert))))
    if cert:
        his = [float(r['vol_hi']) for r in cert]
        out.append('read: narrowest upper end %r; ratio to 2 pi log tau '
                   '%.4f' % (min(his), min(his) / float(rhs)))
    out.append('read: rows with a problem %d' % len(bad))
    outcome = (not problems and not bad and agree and holds != []
               and fails == [] and len(twin) == len(cert))
    out.append('the certified T_J = 8 job\'s undecided knot %s %s sizes %s: certified, and '
               'Vol-Det holds: %s' %
               (ROW.map, ROW.s, ','.join(map(str, ROW.a)), outcome))
    return out, outcome, problems + ['a row with a problem'] * bool(bad)


def run_counts(args):
    """The reading. Exit 0 when the file is whole and every row reads
    back, whatever the outcome; 1 otherwise."""
    rows, total = ckp.parse_rows(COLUMNS, vlt.read_lines(args.infile))
    lines, _, problems = reading(rows, total)
    for line in lines:
        print(line)
    return 1 if problems else 0


def init_parser():
    """Every option has a single-letter form beside its long one."""
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='verb', required=True)
    p = sub.add_parser('plants', help='the constants, the inputs and the '
                       'plants (Linux only)')
    p.add_argument('-i', '--infile', required=True, help='the rows file')
    p.add_argument('-a', '--maps', required=True, help='the maps file')
    p.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    r = sub.add_parser('routes', help='the knot by every route (Linux only)')
    r.add_argument('-i', '--infile', required=True, help='the rows file')
    r.add_argument('-a', '--maps', required=True, help='the maps file')
    r.add_argument('-o', '--outfile', required=True)
    r.add_argument('-w', '--workers', type=vt5.COUNT, default=1)
    r.add_argument('-m', '--minutes', type=vt5.MINUTES, required=True,
                   help='the stage cap; work stops %d s below it' %
                   ckp.RESERVE)
    r.add_argument('-b', '--bits', type=vt5.BITS, default=BITS)
    n = sub.add_parser('counts', help='the reading of the routes file')
    n.add_argument('-i', '--infile', required=True, help="routes' output")
    return ap


def main(argv=None):
    args = init_parser().parse_args(argv)
    return {
        'plants': run_plants,
        'routes': run_routes,
        'counts': run_counts,
    }[args.verb](args)


if __name__ == '__main__':
    sys.exit(main())
