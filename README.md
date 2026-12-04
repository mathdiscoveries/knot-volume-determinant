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

## Prior Work and Antecedents

- **Abhijit Champanerkar, Ilya Kofman, and Jessica S. Purcell**, *"Geometrically and diagrammatically maximal knots"* (`https://doi.org/10.1112/jlms/jdw062`) — Poses Conjecture 1.10 (vol(K) < 2*pi*log(det(K)) for all alternating hyperbolic links), proves asymptotic sharpness of 2*pi (Corollary 1.11), and checks knots through c <= 16 experimentally.
- **Colin Adams**, *"Bipyramids and bounds on volumes of hyperbolic links"* (`https://doi.org/10.1016/j.topol.2017.03.002`) — Theorem 3.1 provides the bigon-chain upper bound (BCB) whose saturation for twist sizes >= 5 and conservative rounding (bcbPrinted <= bcbUpper) are formalized in KnotVolume.
- **Christopher K. Atkinson**, *"Volume estimates for equiangular hyperbolic Coxeter polyhedra"* (`https://doi.org/10.2140/agt.2009.9.1225`) — Provides Milnor's orthoscheme decomposition and 2*Lambda(pi/4) = G = v_8/4 used in orthoscheme_sum_le_catalan and Lemma 3.
- **S. Alexandrov, N. Bogachev, A. Egorov, and A. Vesnin**, *"On volumes of hyperbolic right-angled polyhedra"* (`https://arxiv.org/abs/2111.08789`) — Lemma 3.2 gives the right-angled ideal polyhedron bound whose algebraic equivalence to the general-t nerve bound is formalized in abev_lemma32_equiv.
- **Stephan D. Burton**, *"The determinant and volume of 2-bridge links and alternating 3-braids"* (`https://arxiv.org/abs/1704.02344`) — Theorem 5.1 establishes asymptotic crossing thresholds c >= 16,178 (t = 7) and c >= 81,399 (t = 8), verified in pure-kernel Lean 4 in burton_thresholds_t7_t8.
- **W. T. Tutte**, *"A census of planar maps"* (`https://doi.org/10.4153/CJM-1963-029-x`) — Rooted nonseparable planar map formula R(E) = 2(3E-3)!/(E!(2E-1)!) (read via OEIS A000139 [to check]); exact divisibility and R(2..8) are proved in tutte_dvd_all and tutteRooted_values.
- **Marc Lackenby**, *"The volume of hyperbolic alternating link complements"* (`https://doi.org/10.1112/s0024611503014291`) — Twist-region invariants and the Agol-D. Thurston right-angled ideal polyhedron appendix underlying TwistReducedAtlasHyp and NervePolyhedronHyp.
- **David Futer, Efstratia Kalfagianni, and Jessica S. Purcell**, *"A survey of hyperbolic knot theory"* (`https://doi.org/10.1007/978-3-030-16031-9_1`) — Fully augmented link structure and Thurston Dehn-filling monotonicity underlying Lemma 3.
- **Alexander Stoimenow**, *"Graphs, determinants of knots and hyperbolic volume"* (`https://doi.org/10.2140/pjm.2007.232.423`) — Spanning-tree determinant identity det(K) = tau(G) (cited via Burton 2018 [to check]) underlying hatlas and weightedTauNat.
