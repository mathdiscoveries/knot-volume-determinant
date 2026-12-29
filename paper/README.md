# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for `knot-volume-determinant`. | Sections 3, 4, 7 | 2 s |
| `paper/figures/make_architecture.py` | Generate the proof-architecture schematic (300 DPI) for `knot-volume-determinant` Draft 6. | not named in the text | 1 s |
| `paper/figures/make_bounds_examples.py` | Generate the worked-examples volume-bound comparison figure (300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure (1:1 print scale, 300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 1 s |
| `paper/figures/make_residuals.py` | Generate the residual crossing-number distribution figure (300 DPI) for `knot-volume-determinant` Draft 3. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/verify_t7_certs.py` | Archived certificate audit for t = 7 residual SnapPy volume enclosures. | Section 7 | not run for this page |
| `paper/verify_t8_certs.py` | Archived certificate audit for t = 8 terminal expansion and SnapPy receipts. | Section 7 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Thm. 1: Every alternating hyperbolic knot K with T_J(K) = 7 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6 and given that the 300 stored SnapPy verified volume upper bounds enclose the hyperbolic volumes of the knots represented by their matching census rows (multicomponent links and c <= 16 excluded) | Conditional Lean proof with an external certificate. Pure-kernel Lean 4 theorem KnotVolume.thm_tj7_unconditional_census (0 sorry, 0 native_decide, committed receipt) discharging Tutte R(7) = 408 (tutteCountSeven), hemisphere-edge combinatorics, admissibility, knot-determinant parity, the 408-map census, and the t = 7 elimination sweep in kernel, conditional on atomic published-literature hypotheses (Menasco 1984; Lackenby 2004; FKP 2008, 2019; Stoimenow 2007; Atkinson 2009; ABEV 2022; Adams 2017) and 300 external SnapPy 3.3.2 / SageMath 10.10 verified volume enclosures. | `paper/verify_t7_certs.py`, not run for this page; `verify_t7_certs.out` is what it printed in an earlier run (Archived t = 7 SnapPy transcript audit (verifies the complete 658-row t7-decided.tsv.gz table and its 300/300 binding to Challenge.lean snappy7; does NOT re-execute SnapPy 3.3.2 / SageMath 10.10).) |
| Thm. 2: Every alternating hyperbolic knot K with T_J(K) = 8 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6, composing Prop. 8 (terminal placement expansion into R_knot of cardinality 173,628) directly inside Lean 4 (paper_thm2_tj8_composed, with no h_terminal premise and no free Residual8 set), and given SnapPy verified volume enclosures over terminalResidual8 R_knot with upper ends below 2 pi log tau (assumed in Lean via hsnappy_enclose, hsnappy_bound; multicomponent links and c <= 16 excluded) | Conditional Lean proof with an external certificate. Pure-kernel Lean 4 theorem KnotVolume.paper_thm2_tj8_composed (0 sorry, 0 native_decide, committed receipt) discharging Tutte R(8) = 1,938 (tutteCountEight) and composing both stages internally on primitive 8-edge Tait data (routing the first stage through paper_thm2_tj8_unconditional_census / paper_thm2_tj8_conditional via prop_t8_first_stage and tutteCountEight, and invoking prop_t8_terminal_reduction directly by name to derive admissibility, Odd tau from linkComponentCount X = 1, first-stage survivor coverage, and terminal expansion into R_all / R_knot of sizes 417,798 / 173,628 with no h_terminal premise and no free residual set), conditional on atomic published-literature hypotheses (Menasco 1984; KMT; Lackenby 2004; FKP 2008, 2019; Stoimenow 2007; Atkinson 2009; ABEV 2022; Adams 2017) and 173,628 external SnapPy 3.3.2 / SageMath 10.10 verified volume enclosures over terminalResidual8 R_knot (hsnappy_enclose, with 173,627 primary successes and 14 certificates for the remaining E8.76 row), the match to the archived table and the strict upper-endpoint comparisons against 2 pi log tau (hsnappy_bound). | `paper/verify_t8_certs.py`, not run for this page; `verify_t8_certs.out` is what it printed in an earlier run (Archived t = 8 certificate bundle audit (audits the bundled 417,798-row expansion table, 15-job E8.76 retriangulation log, and upstream SHA-256 manifest for the 27 MB primary SnapPy transcript decided.tsv.gz; does NOT re-execute the terminal expansion or SnapPy 3.3.2).) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `verify_t7_certs.out`, `verify_t8_certs.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-29-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7b789023892c0ae3a85f26f5249cd5db3c4f026d7879c884f44fad3481404128`; of this copy: `d7d2b386b79d2460d05be2ccb78bd11425f0b8a13c3fc5436b03296be2654b1c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `0cd55b744f3a6f727b618ff1b7d48fd340086dc69dc74a411271a1c9e48b0f7d`; of this copy: `fc28c5ba29c3711cca4cb01d0b94f8452cbc24b82768e33ad05ab4182d8f16d1`.
