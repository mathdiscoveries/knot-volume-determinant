# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for `knot-volume-determinant`. | Sections 3, 4, 7 | 2 s |
| `paper/figures/make_architecture.py` | Generate the proof-architecture schematic (300 DPI) for `knot-volume-determinant` Draft 6. | not named in the text | 2 s |
| `paper/figures/make_bounds_examples.py` | Generate the worked-examples volume-bound comparison figure (300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure (1:1 print scale, 300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 1 s |
| `paper/figures/make_residuals.py` | Generate the residual crossing-number distribution figure (300 DPI) for `knot-volume-determinant` Draft 3. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verify_t7_certs.py` | Archived certificate audit for t = 7 residual SnapPy volume enclosures. | Section 7 | not run for this page |
| `paper/verify_t8_certs.py` | Archived certificate audit for t = 8 terminal expansion and SnapPy receipts. | Section 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 1: Every alternating hyperbolic knot K with T_J(K) = 7 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6 and given that the 300 stored SnapPy verified volume upper bounds enclose the hyperbolic volumes of the knots represented by their matching census rows (links and c <= 16 excluded) | in Lean, from a hypothesis that the program checks | `paper/verify_t7_certs.py`, not run for this page; `verify_t7_certs.out` is what it printed in an earlier run |
| Thm. 2: Every alternating hyperbolic knot K with T_J(K) = 8 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6, composing Prop. 8 (terminal placement expansion into R_knot of cardinality 173,628) directly inside Lean 4 (paper_thm2_tj8_composed, with no h_terminal premise and no free Residual8 set), and given SnapPy verified volume enclosures over terminalResidual8 R_knot with upper ends below 2 pi log tau (assumed in Lean via hsnappy_enclose, hsnappy_bound; links and c <= 16 excluded) | in Lean, from a hypothesis that the program checks | `paper/verify_t8_certs.py`, not run for this page; `verify_t8_certs.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `verify_t7_certs.out`, `verify_t8_certs.out`.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-27-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7b789023892c0ae3a85f26f5249cd5db3c4f026d7879c884f44fad3481404128`; of this copy: `d7d2b386b79d2460d05be2ccb78bd11425f0b8a13c3fc5436b03296be2654b1c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `0cd55b744f3a6f727b618ff1b7d48fd340086dc69dc74a411271a1c9e48b0f7d`; of this copy: `fc28c5ba29c3711cca4cb01d0b94f8452cbc24b82768e33ad05ab4182d8f16d1`.
