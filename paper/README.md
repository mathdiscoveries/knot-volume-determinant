# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for `knot-volume-determinant`. | Sections 3, 4, 7 | 3 s |
| `paper/figures/make_architecture.py` | Generate the proof-architecture schematic (300 DPI) for `knot-volume-determinant` Draft 6. | not named in the text | 15 s |
| `paper/figures/make_bounds_examples.py` | Generate the worked-examples volume-bound comparison figure (300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero figure (1:1 print scale, 300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 2 s |
| `paper/figures/make_residuals.py` | Generate the residual crossing-number distribution figure (300 DPI) for `knot-volume-determinant` Draft 3. | not named in the text | 3 s |
| `paper/search/voldet_cert8d.py` | Certificates by other routes for the one knot that the certified T_J = 8 job left undecided at T_J = 8. | not named in the text | not run for this page |
| `paper/search/voldet_ckp7.py` | The certified T_J = 7 job, certified volumes for the 658 rows that the T_J = 7 job left at T_J = 7. | not named in the text | not run for this page |
| `paper/verify_t7_certs.py` | Archived certificate audit for t = 7 residual SnapPy volume enclosures. | Section 7 | 3 s |
| `paper/verify_t8_certs.py` | Archived certificate audit for t = 8 terminal expansion and SnapPy receipts. | Section 7 | 1 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 1: Every alternating hyperbolic knot K with T_J(K) = 7 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6 and given that the 300 stored SnapPy verified volume upper bounds enclose the hyperbolic volumes of the knots represented by their matching census rows (links and c <= 16 excluded) | in Lean, from a hypothesis that the program checks | `paper/verify_t7_certs.py` |
| Thm. 2: Every alternating hyperbolic knot K with T_J(K) = 8 and c(K) >= 17 satisfies vol(K) < 2 pi log det(K), under the published geometric and Tait-graph hypotheses of Sections 5 and 6, composing Prop. 8 (terminal placement expansion into R_knot of cardinality 173,628) directly inside Lean 4 (paper_thm2_tj8_composed, with no h_terminal premise and no free Residual8 set), and given SnapPy verified volume enclosures over terminalResidual8 R_knot with upper ends below 2 pi log tau (assumed in Lean via hsnappy_enclose, hsnappy_bound; links and c <= 16 excluded) | in Lean, from a hypothesis that the program checks | `paper/verify_t8_certs.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy, sage, snappy.

`verify_t7_certs.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s . lean` in the main folder of this repository.

## What was run again, and what was not

On 25 December 2026:

- **Theorem 1 (7 twist regions).** `search/voldet_twist_seven.py` and `search/voldet_ckp7.py` gave the list of 658 cases and all 658 decisions again, byte for byte. The 300 volume bounds that the theorem needs are among them.
- **Theorem 2 (8 twist regions), the list of cases.** `search/voldet_twist_seven.py` gave all 417,798 rows again, byte for byte.
- **Theorem 2, the volumes.** `search/voldet_ckp8.py` ran again on all 417,798 rows (9,267 seconds on 16 processors), and no row had a problem. The counts are the recorded ones in `certs/t8c-counts.out`: 173,627 of the 173,628 knots certified, and one left to the program in the next point. Against the recorded results of the single rows, two volume bounds (one each in the maps E8.71 and E8.143) differ in the 15th digit, by at most 7.1e-15. SnapPy certified the enclosure of the volume anew in each row, and the inequality holds with the new bounds too: in all 173,627 rows the upper bound of the volume lies at least 17.99 below 2 pi log det. Every verdict is the same.
- **Theorem 2, the last knot.** `search/voldet_cert8d.py` certified it again, but the recorded file `certs/t8-e876-routes.tsv` does not come out the same: SnapPy picks triangulations at random, so another run gives other routes. The proof does not depend on the route. On each triangulation the program verifies the hyperbolic structure anew and computes a rigorous interval for the volume of the same knot.

These runs used SageMath 10.10 and SnapPy 3.3.2 on Linux; `search/README.md` has the commands. `verify_t7_certs.py` and `verify_t8_certs.py` check the recorded lists and the table in the Lean files. They do not compute volumes.

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `fa2dc761b5ed1bc3970a55da76cc49cca7cdedba7b84ff7b27703d82c0940603`; of this copy: `9b3ab11f588343ba9c77bb3c6f1173001028908e4cbeab1d80096977b473b5f3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `0cd55b744f3a6f727b618ff1b7d48fd340086dc69dc74a411271a1c9e48b0f7d`; of this copy: `fc28c5ba29c3711cca4cb01d0b94f8452cbc24b82768e33ad05ab4182d8f16d1`.
