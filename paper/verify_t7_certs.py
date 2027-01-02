"""Archived certificate audit for t = 7 residual SnapPy volume enclosures.

Reads the archived 658-row decided transcript (`t7-decided.tsv.gz`, produced
upstream by SageMath 10.10 / SnapPy 3.3.2) and verifies:
  1. Exact row counts (658 total: 300 prime knot rows, 358 link rows:
     250 two-component and 108 three-component). The 300 prime knot rows
     are checked to lie on E7.21 with D = 14.
  2. Every prime knot row has odd determinant tau, certified triangulation
     interval [vol_lo, vol_hi] with vol_lo <= vol_hi, decision == 'holds',
     and vol_hi < 2 * pi * log(tau).
  3. The largest ratio vol_hi / (2 * pi * log(tau)) over the knot rows, in
     floating point, is below 0.59335. It occurs at E7.21, ppppbpp,
     (3, 3, 3, 4, 3, 3, 4), tau = 1845, whose sizes sum to c = 23.
  4. Exact 1-to-1 match of all 300 knot rows (labelling, sizes, ceil(vol_hi*1e6))
     against the 300-row table snappy7 in Challenge.lean.

Scope notice: this script audits the archived SnapPy transcript and its
Lean table binding; it does NOT re-execute SnapPy's 3-manifold interval solver.
"""

# Standard Library
from collections import Counter
import csv
import gzip
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
SNAPPY_T7 = HERE / 'certs' / 't7-decided.tsv.gz'
CHALLENGE_LEAN = REPO / 'findings' / 'stable-knot-volume' / 'lean' / 'Challenge.lean'
if not CHALLENGE_LEAN.is_file():
    CHALLENGE_LEAN = HERE.parent / 'lean' / 'Challenge.lean'


def main() -> None:
    assert SNAPPY_T7.is_file(), f'missing {SNAPPY_T7}'
    rows = []
    footer = None
    with gzip.open(SNAPPY_T7, 'rt', encoding='utf-8') as fh:
        lines = [line.rstrip('\n') for line in fh]
    assert lines[-1] == '#complete\t658', f'unexpected footer: {lines[-1]!r}'
    footer = lines[-1]
    reader = csv.DictReader(lines[:-1], delimiter='\t')
    for row in reader:
        rows.append(row)

    assert len(rows) == 658, f'expected 658 rows, got {len(rows)}'
    knots = [r for r in rows if r['kind'] == 'prime']
    links = [r for r in rows if r['kind'] == 'link']
    assert len(knots) == 300, f'expected 300 prime knot rows, got {len(knots)}'
    assert len(links) == 358, f'expected 358 link rows, got {len(links)}'

    comp_counts = Counter(int(r['components']) for r in links)
    assert comp_counts == {2: 250, 3: 108}, f'unexpected link components: {comp_counts}'

    max_ratio = 0.0
    max_row = None
    tsv_tuples = set()
    for r in knots:
        assert r['map'] == 'E7.21'
        assert int(r['D']) == 14
        assert int(r['components']) == 1
        assert r['checks'] == 'ok'
        assert r['decision'] == 'holds'
        tau = int(r['tau'])
        assert tau % 2 == 1, f'even tau on knot row: {r}'
        vol_lo = float(r['vol_lo'])
        vol_hi = float(r['vol_hi'])
        assert 0.0 < vol_lo <= vol_hi
        rhs = 2.0 * math.pi * math.log(tau)
        assert vol_hi < rhs
        ratio = vol_hi / rhs
        if ratio > max_ratio:
            max_ratio = ratio
            max_row = r
        sizes = tuple(int(x) for x in r['a'].split(','))
        u_bound = math.ceil(vol_hi * 1_000_000)
        tsv_tuples.add((r['labelling'], sizes, u_bound))

    assert len(tsv_tuples) == 300
    assert max_row is not None
    assert max_row['labelling'] == 'ppppbpp'
    assert max_row['a'] == '3,3,3,4,3,3,4'
    assert int(max_row['tau']) == 1845
    assert 0.59325 < max_ratio < 0.59335

    # Cross-check against Challenge.lean snappy7 table (fail closed if missing or unparseable).
    assert CHALLENGE_LEAN.is_file(), f'missing {CHALLENGE_LEAN} for snappy7 cross-check'
    txt = CHALLENGE_LEAN.read_text(encoding='utf-8')
    m = re.search(r'def snappy7\b(.*?)def ', txt, re.S)
    assert m is not None, f'could not parse def snappy7 table in {CHALLENGE_LEAN}'
    entries = re.findall(
        r'\((\d+),\s*\[([^\]]+)\],\s*\[([^\]]+)\],\s*(\d+)\)',
        m.group(1),
    )
    lean_tuples = set()
    for _idx, labs_s, sizes_s, u_s in entries:
        lab = ''.join('b' if 'true' in tok else 'p' for tok in labs_s.split(','))
        sizes = tuple(int(x.strip()) for x in sizes_s.split(','))
        lean_tuples.add((lab, sizes, int(u_s)))
    assert len(lean_tuples) == 300, f'expected 300 Lean snappy7 entries, got {len(lean_tuples)}'
    assert lean_tuples == tsv_tuples, 'Challenge.lean snappy7 mismatch with t7-decided.tsv.gz'
    lean_checked = len(lean_tuples)

    print(f'rows_total={len(rows)} knots={len(knots)} links={len(links)} (2-comp=250, 3-comp=108)')
    print(f'max_ratio={max_ratio:.6f} witness=E7.21/{max_row["labelling"]}/{max_row["a"]} tau={max_row["tau"]}')
    print(f'lean_snappy7_exact_matches={lean_checked}')
    print('scope=archived_snappy_transcript_audit_only (SnapPy 3.3.2 / SageMath 10.10 not re-executed)')
    print('T7 SNAPPY CERT CHECK PASSED')


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(f'FAILED: {exc}', file=sys.stderr)
        sys.exit(1)
