# Vol-Det searches for alternating knots with 7 and 8 twist regions

**What the programs compute.** For an alternating knot with a given number
t of twist regions and at least 17 crossings, `voldet_twist_seven.py` lists
every plane map with t edges and every way of placing twists on it. Two
published volume bounds settle almost all cases. The cases that they leave
are printed as rows. `voldet_ckp7.py` (t = 7), `voldet_ckp8.py` (t = 8) and
`voldet_cert8d.py` (one last knot at t = 8) build each remaining knot, compute
a verified upper bound for its volume with SnapPy, and compare it with
2 pi log det.

**Which statements rest on them.** Theorem 1 (t = 7) rests on the 300
verified volume bounds, and Theorem 2 (t = 8) on the 173,628 verified volume
bounds. The rest of both proofs is described in the paper.

**Files.** The `twist_*` and other `voldet_*` programs are modules of the
four above or checks of the smaller cases. `rows7.tsv` holds the 658 rows
left at t = 7. The rows and results for t = 8 are in `../certs/`.
In the comments, "the page" and "the plan" mean the working notes behind the
paper.

**How to run them.** The two listings need only Python 3; the volume
steps need SageMath (10.10 was used) with SnapPy 3.3.2. The volume steps run
on Linux.

    # t = 7: the listing, about 30 seconds
    python3 -I -B voldet_twist_seven.py -o rows.tsv
    cmp rows.tsv rows7.tsv

    # t = 7: the volumes, under 1 minute on 16 processors
    python -I voldet_ckp7.py decide -i rows7.tsv -o decided7.tsv -w 16 -m 40
    python -I voldet_ckp7.py counts -r rows7.tsv -i decided7.tsv
    gzip -dc ../certs/t7-decided.tsv.gz | cmp - decided7.tsv

    # t = 8: a sample of every 500th row, under 1 minute on 16 processors
    gzip -dc ../certs/t8-rows.tsv.gz > rows8.tsv
    python -I voldet_ckp8.py probe -i rows8.tsv -a ../certs/t8-vt8.out -w 16 -m 20 -d 600

    # t = 8: all rows, about 2.6 hours on 16 processors
    python -I voldet_ckp8.py decide -i rows8.tsv -a ../certs/t8-vt8.out -o decided8.tsv -w 16 -m 190
    python -I voldet_ckp8.py counts -r rows8.tsv -i decided8.tsv

    # t = 8: the last knot, by other triangulations
    python -I voldet_cert8d.py routes -i rows8.tsv -a ../certs/t8-vt8.out -o routes8.tsv -w 16 -m 30
    python -I voldet_cert8d.py counts -i routes8.tsv

**Expected output.** Both `cmp` commands print nothing. The last line of
`counts` for t = 7 says that every knot is certified and that Vol-Det holds
on each. The probe says `rows with a problem 0`. The counts for all t = 8 rows are those
of `../certs/t8c-counts.out`: 173,627 of the 173,628 knots certified, and the
last one undecided, which is why its last line says False. That knot is settled
by `voldet_cert8d.py`. The last line of the final
command says that the knot is certified and that Vol-Det holds.

**What was rerun, on 25 December 2026.**
- t = 7, listing and all 658 rows: the same files, byte for byte.
- t = 8, volumes: all 417,798 rows, in 9,267 seconds on 16 processors. The
  counts are those of `../certs/t8c-counts.out`. The result file is the
  recorded one except in two volume bounds, which differ in the 15th digit
  (by 7e-15); every verdict is the same. An earlier sample of 836 rows also
  found no problem.
- t = 8, the last knot: certified again. SnapPy picks some triangulations at
  random, so the file differs from `../certs/t8-e876-routes.tsv` in the
  triangulations and in the last digits of the bounds, not in the results.
- t = 8, listing (`voldet_twist_seven.py -t 8 -c 7 -o rows8.tsv`, 7 minutes):
  all 417,798 rows, the same file as `../certs/t8-rows.tsv.gz` unpacked.

The complete list of t = 8 volumes (27,828,670 bytes, larger than 20 MB) is
not included.
`../certs/t8c-counts.out` has its counts.
