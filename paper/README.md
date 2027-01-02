# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for `knot-volume-determinant`. | Sections 3, 4, 7 | 3 s |
| `paper/figures/make_architecture.py` | Generate the proof-architecture schematic (300 DPI) for `knot-volume-determinant` Draft 6. | not named in the text | 2 s |
| `paper/figures/make_bounds_examples.py` | Generate the worked-examples volume-bound comparison figure (300 DPI) for `knot-volume-determinant` Draft 4. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate the page-one graphic (6.50 x 1.84 in canvas, 300 DPI) for `knot-volume-determinant`. | not named in the text | 1 s |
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
| Lem. 3: For every prime, twist-reduced alternating diagram of a hyperbolic link K with t >= 3 twist regions (proved in Lean for all t >= 2 and PlanarNonsep sigma under cited NervePolyhedronHyp), the hemisphere edge set has cardinality 6t - 2 - D, vol(S^3 \ K) < 2(6t - 2 - D_max)G, and det(K) > B_t(D_max) implies vol(K) < 2 pi log det(K) | Lean proof assuming Dehn/polyhedral bounds Lean 4 pure kernel + Mathlib v4.35.0 + Box 1 defs (0 sorry, 0 native_decide, committed receipt) deriving the finite edge set hemisphereEdges and its cardinality 6t - 2 - D directly from PlanarNonsep sigma (t >= 2), orthoscheme maximization, and both inequalities from the cited hyperbolic Dehn-filling, polyhedral decomposition, and orthoscheme hypothesis structure NervePolyhedronHyp over hemisphereEdges (citing FKP 2019; Lackenby 2004 Agol-D. Thurston appendix; Atkinson 2009; ABEV 2022 Lemma 3.2). | none named |

The paper lists these external checks.

- `paper/verify_t7_certs.py`, not run for this page; `verify_t7_certs.out` is what it printed in an earlier run checks the hypothesis Archived 658-row t = 7 SnapPy decided transcript (300 certified prime knot rows + 358 link rows on E7.21, produced upstream by SageMath 10.10 / SnapPy 3.3.2), verified row-by-row for odd determinant, certified volume enclosure vol_hi < 2 pi log tau (max ratio 0.593274 < 0.59335), and exact 300/300 match against Challenge.lean snappy7. SnapPy's 3-manifold interval solver itself is NOT re-executed here.
- `paper/verify_t8_certs.py`, not run for this page; `verify_t8_certs.out` is what it printed in an earlier run checks the hypothesis Archived t = 8 terminal-expansion output (all 417,798 residual rows across 37 map classes in t8-rows.tsv.gz, carrying no volume columns; 173,628 odd-tau knot rows + 244,170 even-tau link rows; gate output confirming 2,213,178 rows expanded with 0 multisets cut; note that the terminal placement reduction into R_all / R_knot is proved unconditionally in pure-kernel Lean 4 as KnotVolume.prop_t8_terminal_reduction and composed directly inside Theorem 2 via KnotVolume.paper_thm2_tj8_composed with no h_terminal premise and no free Residual8 set), archived 15-job E8.76 retriangulation transcript (t8-e876-routes.tsv, one failed replay labelled again and 14 successful jobs across more, walk, canon, mirror, diagram with interval intersection [34.06806413878211, 34.06806413898797]), and primary-pass summary + SHA-256 manifest (t8c-counts.out (the same file is here as `paper/certs/t8c-counts.out`), t8c-files.sha256 pinning the 27 MB primary transcript decided.tsv.gz, which is not bundled, at 867d9d959b6b2b50919080c9213138993498181aab810ef421f69af779c0caeb). The checker is paper/verify_t8_certs.py in this paper's public repository, https://github.com/mathdiscoveries/knot-volume-determinant. SnapPy 3.3.2 / SageMath 10.10 is not re-executed here.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `verify_t7_certs.out`, `verify_t8_certs.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `certs/` is `paper/certs/`.

These files belong to the edition 2027-01-02-v14 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-02-v13 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7b789023892c0ae3a85f26f5249cd5db3c4f026d7879c884f44fad3481404128`; of this copy: `d7d2b386b79d2460d05be2ccb78bd11425f0b8a13c3fc5436b03296be2654b1c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `0cd55b744f3a6f727b618ff1b7d48fd340086dc69dc74a411271a1c9e48b0f7d`; of this copy: `fc28c5ba29c3711cca4cb01d0b94f8452cbc24b82768e33ad05ab4182d8f16d1`.
