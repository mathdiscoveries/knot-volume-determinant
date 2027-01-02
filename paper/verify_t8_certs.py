"""Archived certificate audit for t = 8 terminal expansion and SnapPy receipts.

Reads the archived t = 8 certificate bundle under certs/:
  - t8-vt8.out          : edges and rotations of the 18 seven-edge and 62
                          eight-edge map classes (37 of the 62 have residual
                          rows) and expansion summary (2,213,178 rows at t = 8)
  - t8-rows.tsv.gz      : all 417,798 residual rows left after exact-tau filtering
  - t8-gate.out         : expansion gate summary
  - t8-e876-routes.tsv  : all 15 E8.76 retriangulation jobs (14 certified intervals)
  - t8-e876-counts.out  : E8.76 certification summary
  - t8c-counts.out      : primary SnapPy pass summary over all 417,798 rows (173,627/173,628 knots)
  - t8c-files.sha256    : upstream SHA-256 manifest pinning the 27 MB decided.tsv.gz
                          (867d9d959b6b2b50919080c9213138993498181aab810ef421f69af779c0caeb)

Scope notice: this script audits the archived 417,798-row expansion output, the
15-job E8.76 retriangulation transcript, and the primary-pass SHA-256 receipts;
the 27 MB primary SnapPy transcript (`decided.tsv.gz`) remains archived upstream
by its pinned SHA-256, and neither the 2.21M-row terminal expansion nor SnapPy
3.3.2 / SageMath 10.10 is re-executed here.
"""

# Standard Library
from collections import Counter
import csv
import gzip
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SNAPPY_DIR = HERE / 'certs'


def main() -> None:
    rows_gz = SNAPPY_DIR / 't8-rows.tsv.gz'
    vt8_out = SNAPPY_DIR / 't8-vt8.out'
    gate_out = SNAPPY_DIR / 't8-gate.out'
    routes_tsv = SNAPPY_DIR / 't8-e876-routes.tsv'
    routes_counts = SNAPPY_DIR / 't8-e876-counts.out'
    t8c_counts = SNAPPY_DIR / 't8c-counts.out'
    t8c_sha = SNAPPY_DIR / 't8c-files.sha256'

    for p in (rows_gz, vt8_out, gate_out, routes_tsv, routes_counts, t8c_counts, t8c_sha):
        assert p.is_file(), f'missing {p}'

    # 1. Audit all 417,798 residual t = 8 rows directly.
    total_rows = 0
    knot_rows = 0
    link_rows = 0
    maps_seen: set[str] = set()
    by_c: Counter[int] = Counter()
    by_map: Counter[str] = Counter()
    d_min, d_max = 999, 0
    found_e8_143 = False
    found_e8_76 = False

    with gzip.open(rows_gz, 'rt', encoding='utf-8') as fh:
        header = fh.readline().rstrip('\n').split('\t')
        assert header == ['map', 'labelling', 'singles', 'a', 'c', 'tau', 'D', 'B'], header
        for line in fh:
            parts = line.rstrip('\n').split('\t')
            mname, lab, _singles, a_str, c_str, tau_str, d_str, _b_str = parts
            total_rows += 1
            maps_seen.add(mname)
            by_map[mname] += 1
            c_val = int(c_str)
            tau_val = int(tau_str)
            d_val = int(d_str)
            by_c[c_val] += 1
            if d_val < d_min:
                d_min = d_val
            if d_val > d_max:
                d_max = d_val
            if tau_val % 2 == 1:
                knot_rows += 1
            else:
                link_rows += 1
            if mname == 'E8.143' and lab == 'pppppppp' and a_str == '4,4,3,3,3,4,4,3' and tau_val == 6897:
                found_e8_143 = True
            if mname == 'E8.76' and lab == 'ppppbbpp' and a_str == '4,6,4,6,2,2,3,7' and tau_val == 8393:
                found_e8_76 = True

    assert total_rows == 417_798, f'expected 417798 rows, got {total_rows}'
    assert knot_rows == 173_628, f'expected 173628 odd-tau knot rows, got {knot_rows}'
    assert link_rows == 244_170, f'expected 244170 even-tau link rows, got {link_rows}'
    assert len(maps_seen) == 37, f'expected 37 map classes, got {len(maps_seen)}'
    assert min(by_c) == 20 and max(by_c) == 38
    assert d_min == 13 and d_max == 18
    assert found_e8_143 and found_e8_76

    top5 = sum(by_map[m] for m in ('E8.71', 'E8.143', 'E8.102', 'E8.76', 'E8.29'))
    assert top5 == 413_304 and (total_rows - top5) == 4_494

    # 2. Audit all 15 E8.76 retriangulation jobs directly from t8-e876-routes.tsv.
    csv.field_size_limit(10_000_000)
    with routes_tsv.open('r', encoding='utf-8') as fh:
        r_lines = [line.rstrip('\n') for line in fh]
    assert r_lines[-1] == '#complete\t15', f'unexpected footer: {r_lines[-1]!r}'
    route_rows = list(csv.DictReader(r_lines[:-1], delimiter='\t'))
    assert len(route_rows) == 15, f'expected 15 E8.76 jobs, got {len(route_rows)}'
    cert_jobs = [r for r in route_rows if r['outcome'] == 'certified']
    assert len(cert_jobs) == 14, f'expected 14 certified E8.76 jobs, got {len(cert_jobs)}'
    lo_max = max(float(r['vol_lo']) for r in cert_jobs)
    hi_min = min(float(r['vol_hi']) for r in cert_jobs)
    hi_max = max(float(r['vol_hi']) for r in cert_jobs)
    assert lo_max < hi_min, 'E8.76 certified intervals failed to intersect'
    assert abs(lo_max - 34.06806413878211) < 1e-13
    assert abs(hi_min - 34.06806413898797) < 1e-13
    e8_rhs = 2.0 * math.pi * math.log(8393)
    assert hi_max < e8_rhs and 0.60005 < hi_min / e8_rhs < 0.60015

    # 3. Audit gate and upstream primary-pass receipts.
    gate_txt = gate_out.read_text(encoding='utf-8')
    assert 'taken row by row 7092: rows 2213178, left 417798, cells cut 0' in gate_txt
    assert 'gate: pass' in gate_txt

    t8c_txt = t8c_counts.read_text(encoding='utf-8')
    assert 'knots certified 173627 of 173628; Vol-Det holds 173627, fails 0, undecided 1' in t8c_txt
    assert 'rows with a problem 0; parity classes that disagree 0' in t8c_txt

    sha_txt = t8c_sha.read_text(encoding='utf-8')
    assert '867d9d959b6b2b50919080c9213138993498181aab810ef421f69af779c0caeb  ./decided.tsv.gz' in sha_txt

    vt8_txt = vt8_out.read_text(encoding='utf-8')
    assert 'E8.143' in vt8_txt and 'E8.76' in vt8_txt

    print(f't8_residual_rows={total_rows} knots={knot_rows} links={link_rows} maps={len(maps_seen)} c_range={min(by_c)}..{max(by_c)} D_range={d_min}..{d_max}')
    print(f't8_top5_rows={top5} other_32_maps_rows={total_rows - top5}')
    print(f'e876_jobs={len(route_rows)} certified={len(cert_jobs)} intersection=[{lo_max:.14f}, {hi_min:.14f}] ratio={hi_min / e8_rhs:.6f}')
    print('upstream_t8_decided_tsv_gz_sha256=867d9d959b6b2b50919080c9213138993498181aab810ef421f69af779c0caeb')
    print('scope=archived_table_and_receipt_audit_only (27 MB decided.tsv.gz pinned upstream; SnapPy 3.3.2 not re-executed)')
    print('T8 CERT BUNDLE CHECK PASSED')


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(f'FAILED: {exc}', file=sys.stderr)
        sys.exit(1)
