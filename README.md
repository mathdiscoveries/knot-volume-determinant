# The Volume-Determinant Inequality for Alternating Hyperbolic Knots with Seven and Eight Twist Regions

Lean 4.35 + Mathlib formalization supporting the Champanerkar--Kofman--Purcell volume--determinant inequality $\mathrm{vol}(K) < 2\pi \log \det(K)$ for alternating hyperbolic knots with $7$ or $8$ twist regions and $c(K) \ge 17$ crossings (**5 of 6 main results Lean-backed**: 3 unconditional pure-kernel + 2 conditional assembly from separated external hypotheses; `70` compared theorems in `Challenge.lean` / `Solution.lean`; `161/161` axiom-audited public theorems and lemmas in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/knot-volume-determinant
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Weighted spanning-tree determinant lower bounds (Lemma 4; `paper_lem2_tau_bounds`, `lem_tau_bounds`, `boundA_le_tau`, `boundB_le_tau`, `placement_minimization`):** Unconditional pure-kernel proof of AM--GM Bound A, active-count-stratified Bound B, rearrangement placement minimization (and Bound A placement corollary), and exact integer $N$-th and $p_k$-th root forms on every connected nonempty finite multigraph $H$.
- **Monotonicity, Adams BCB saturation, and finite critical lowering (Lemma 5; `paper_lem3_critical_lowering`, `lem_critical_lowering`, `critical_cell_lowering`, `upward_expansion_finite`):** Unconditional pure-kernel proof of multi-affinity (with positive linear coefficient $\ge 1$ for positive weights) and strict linear monotonicity of $\tau(a)$ on connected, loopless, bridgeless multigraphs, Adams bigon-chain saturation at twist sizes $\ge 5$ (`bcbPrinted <= bcbUpper`), critical-cell lowering at $c_{\min} = 17$, and explicit crossing-increment cutoff plus finite termination of upward expansion.
- **Analytic reductions, certified constants, thresholds, Tutte counts, witnesses, and finite-model satisfiability (Proposition 8; `paper_prop3_kernel_checks`, `lem_nerve_bound`, `nerveThresholds_t7_and_margin`, `nerveThresholds_t8_and_margin`, `tutte_dvd_all`, `witness_E7_21_complete`, `witness_E8_76_complete`, `burton_thresholds_t7_t8`):** Unconditional pure-kernel verification of orthoscheme calculus maximization $\Lambda(\theta) + \Lambda(\pi/2 - \theta) \le G$, hemisphere edge-count algebra and ABEV Lemma 3.2 equivalence, certified Euler-accelerated enclosures for $G$, $v_8 = 4G$, $v_3$, $\exp(G/\pi)$, and $\exp(v_3/\pi)$, all $25$ nerve thresholds $B_t(D)$ for $t \in \{5, 6, 7, 8\}$ (margins $> 0.1389$ at $t = 7$ and $> 0.0809$ at $t = 8$), general Tutte divisibility and $R(2..8) = 1, 2, 6, 22, 91, 408, 1{,}938$, worked $7$-bond ($\tau = 1{,}024$) and $8$-bond ($\tau = 1{,}472$) checks, residual witness maps `E7.21`, `E8.76` (with combinatorial involution $\sigma = (0\;2)(3\;5)(1)(4)$ and exact $14$-certificate common interval intersection), and recorded `E8.143` numeral/ratio arithmetic, $17$ archived sweep tally identities, Burton Theorem 5.1 thresholds ($16{,}178$ and $81{,}399$) for Burton's exact algebraic root $\gamma^5 = (\gamma + 1)^2$, and simultaneous singleton-model satisfiability of the five model-dependent premises of Theorems 1 and 2 on `E7.21` and `E8.76`.
- **Conditional assembly of Theorems 1 and 2 (`paper_thm1_tj7_conditional`, `paper_thm2_tj8_conditional`, `thm_tj7_conditional`, `thm_tj8_conditional`):** Pure-kernel assembly of $\mathrm{vol}(K) < 2\pi \log \det(K)$ for $T_J(K) \in \{7, 8\}$ and $c(K) \ge 17$, parameterized strictly by atomic external hypotheses for published geometric reductions (`TwistReducedAtlasHyp`, `PublishedVolumeBoundsHyp`), archived cell-elimination sweeps (`EliminationSweepCert`), and SnapPy verified volume enclosures on the residual knot lists (`300` at $t = 7$, `173,628` at $t = 8$).

## Scope & External Trust Boundary

- **Written-only geometric reduction:** Lemma 3's hyperbolic-polyhedron reduction (Dehn-filling monotonicity and Agol--D. Thurston ideal polyhedron decomposition) remains a written proof citing published theorems; its orthoscheme maximization, hemisphere edge count, ABEV equivalence, threshold implication from `NervePolyhedronHyp`, and all $25$ thresholds are proved in Lean 4.
- **External computations:** The complete $7$- and $8$-edge plane-map enumeration/elimination sweeps ($351{,}521$ of $351{,}593$ cells at $t = 7$; $4{,}860{,}736$ of $4{,}867{,}828$ cells at $t = 8$) and the SageMath 10.10 / SnapPy 3.3.2 verified volume enclosures (`300` and `173,628` residual knots) are external certificates not re-executed inside Lean 4.
- **Unclaimed / open scope:** Multi-component alternating links, $c \le 16$, and $T_J \ge 9$ are not claimed.

## Verification

```sh
lake build Challenge Solution
```

No human mathematician has yet refereed the proof.
