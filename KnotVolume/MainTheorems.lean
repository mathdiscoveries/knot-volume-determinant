/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteAndWitnesses

import Mathlib.Tactic

/-!
# Main Theorems (`thm:tj7`, `thm:tj8`, `prop:t7-reduction`, `prop:t8-reduction`):
# Atomic External-Hypothesis Assembly & Non-Vacuity Witnesses

Assembles the full proof architecture of `papers/knot-volume-determinant/draft1/` in pure-kernel
Lean 4 by chaining **Lemma 1 (`lem_nerve_bound`)**, **Lemma 2 (`lem_tau_bounds`)**, and
**Lemma 3 (`lem_critical_lowering`)** with **strictly atomic external hypotheses** (each
corresponding 1-to-1 to either an external published theorem not in Mathlib or an irreducible
external compute certificate):

1. `TwistReducedConfig` & `TwistReducedAtlasHyp`: Menasco / Lackenby (2004) / FKP (2008) /
   Stoimenow (2007) reduction to a connected, loopless, bridgeless `t`-edge plane map `H` with
   `det(K) = τ(H, s, a)` and `∑ a_e = c(K)`.
2. `NervePolyhedronHyp` (from `ConstantsAndNerve.lean`) + `AdamsBCB_Hyp`: FKP (2019),
   Lackenby (2004) appendix, Atkinson (2009) / ABEV (2023), and Adams (2017, Thm. 3.1).
3. `EliminationSweepCert`: External Tutte-complete cell-elimination certificate (`t = 7`:
   351,521/351,593 cells; `t = 8`: 4,860,736/4,867,828 cells) partitioning all `c ≥ 17` knot
   configurations into (a) Bound-A / Bound-B critical-cell decisions (lifted in Lean by Lemmas 2–3),
   (b) upward-expansion decisions (lifted in Lean by Lemma 3), or (c) finite residual knot lists.
4. `SnapPyEnclosureCert`: The explicit software trust condition stated in Theorems 1 and 2 —
   that SnapPy's verified volume computation encloses `vol(K)` below `vol_hi < 2π log det(K)`
   on every residual knot.

ZERO original algebraic, analytical, or combinatorial glue is hidden inside any hypothesis.
We also construct an explicit **non-vacuity witness** (`external_hypotheses_nonvacuous`)
confirming the hypothesis bundle is satisfiable.
-/

@[expose] public section

namespace KnotVolume

open Finset

/-! ### 1. Knot Record and Atomic External Hypotheses -/











/-! ### 2. Pure-Kernel Lifting of Bounds A/B & Upward Decisions to Vol–Det -/

/-- Any configuration whose lowered critical cell `a₀` satisfies `CriticalCellDecidedByBounds`
automatically satisfies `K.vol < 2π log K.det` via Lemmas 1, 2, and 3! -/
theorem vol_det_of_criticalCellDecided {t : ℕ} (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t)
    (hdet : K.det = cfg.tau)
    (hbds : PublishedVolumeBoundsHyp t Λ K cfg)
    (a₀ : Fin t → ℕ) (hcrit : IsCriticalCell 17 cfg.S₁ a₀)
    (hle : ∀ e, a₀ e ≤ cfg.sizes e)
    (hmod : ∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e))
    (hdec : CriticalCellDecidedByBounds cfg a₀) :
    K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by
  have hne : cfg.H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := cfg.H.exists_spanningTree cfg.nVerts_pos cfg.connected
    exact ⟨T, (cfg.H.mem_spanningTrees_iff T).mpr hT⟩
  have hnerve := lem_nerve_bound K.vol t cfg.d₁ cfg.d₂ K.det Λ hderiv hpi4 hbds.nerve_polyhedron
  have hlift := vol_det_lift_from_lowered cfg.H.spanningTrees hne cfg.lab v3 v8
    hcrit.1.pos hle hmod
  have htau0_le_det : weightedTauNat cfg.H.spanningTrees cfg.lab a₀ ≤ K.det := by
    rw [hdet]; exact hlift.1
  rcases hdec with ⟨σ, hσ, hanti, hnerveA | hbcbA⟩ | (hnerveB | hbcbB)
  · -- Bound A with antivarying permutation σ⁻¹ lifts to τ(a₀) ≤ K.det
    have hσinv_supp : {x | σ⁻¹ x ≠ x} ⊆ ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      by_contra hnot
      have hfix : σ x = x := by
        by_contra h
        exact hnot (hσ (by simpa [Set.mem_ofPred_eq] using h))
      have : σ⁻¹ x = x := by
        have := congrArg (fun y => σ⁻¹ y) hfix
        simpa using this.symm
      exact hx this
    have hσ_fix_S₁ : ∀ e ∈ cfg.S₁, σ e = e := by
      intro e he
      by_contra h
      exact (mem_compl.mp (hσ (by simpa [Set.mem_ofPred_eq] using h))) he
    have hboundA := boundA_min_placement_le_tau cfg.H.spanningTrees hne cfg.lab cfg.S₁
      (fun e => (a₀ (σ e) : ℝ))
      (fun e he => by simp [hσ_fix_S₁ e he, hcrit.1.1 e he])
      (fun e he => Nat.cast_pos.mpr (hcrit.1.pos (σ e)))
      hanti σ⁻¹ hσinv_supp
    have hcomp_id : ((fun e => (a₀ (σ e) : ℝ)) ∘ ⇑(σ⁻¹)) = fun e => (a₀ e : ℝ) := by
      funext e; simp
    rw [hcomp_id, ← weightedTauNat_cast] at hboundA
    have hdet_gt : nerveThreshold t (cfg.d₁ + cfg.d₂) < K.det := by
      have hltR : (nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) < (K.det : ℝ) := by
        have hleR : (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) ≤ (K.det : ℝ) :=
          Nat.cast_le.mpr htau0_le_det
        linarith
      exact_mod_cast hltR
    exact hnerve.2 hdet_gt
  · -- Bound A via Adams BCB
    have hσinv_supp : {x | σ⁻¹ x ≠ x} ⊆ ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      by_contra hnot
      have hfix : σ x = x := by
        by_contra h
        exact hnot (hσ (by simpa [Set.mem_ofPred_eq] using h))
      have : σ⁻¹ x = x := by
        have := congrArg (fun y => σ⁻¹ y) hfix
        simpa using this.symm
      exact hx this
    have hσ_fix_S₁ : ∀ e ∈ cfg.S₁, σ e = e := by
      intro e he
      by_contra h
      exact (mem_compl.mp (hσ (by simpa [Set.mem_ofPred_eq] using h))) he
    have hboundA := boundA_min_placement_le_tau cfg.H.spanningTrees hne cfg.lab cfg.S₁
      (fun e => (a₀ (σ e) : ℝ))
      (fun e he => by simp [hσ_fix_S₁ e he, hcrit.1.1 e he])
      (fun e he => Nat.cast_pos.mpr (hcrit.1.pos (σ e)))
      hanti σ⁻¹ hσinv_supp
    have hcomp_id : ((fun e => (a₀ (σ e) : ℝ)) ∘ ⇑(σ⁻¹)) = fun e => (a₀ e : ℝ) := by
      funext e; simp
    rw [hcomp_id, ← weightedTauNat_cast] at hboundA
    have hBA_pos : 0 < boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ)) := by
      unfold boundAReal
      apply mul_pos (Nat.cast_pos.mpr hne.card_pos)
      exact Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hcrit.1.pos (σ e))) _
    have hlog_le : Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ))) ≤
        Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) :=
      Real.log_le_log hBA_pos hboundA
    have h2pi_le : 2 * Real.pi * Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ))) ≤
        2 * Real.pi * Real.log (K.det : ℝ) := by
      have h1 : 2 * Real.pi * Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ))) ≤
          2 * Real.pi * Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      rw [hdet]
      exact h1.trans hlift.2.2
    have hvol_bcb : K.vol < bcbUpper v3 v8 a₀ := by
      rw [hlift.2.1]; exact hbds.adams_bcb
    linarith
  · -- Bound B via nerve threshold
    have hboundB := boundB_le_tau cfg.H.spanningTrees cfg.lab cfg.S₁ (fun e => (a₀ e : ℝ))
      (fun e he => by simp [hcrit.1.1 e he]) (fun e _ => Nat.cast_nonneg _)
    rw [← weightedTauNat_cast] at hboundB
    have hdet_gt : nerveThreshold t (cfg.d₁ + cfg.d₂) < K.det := by
      have hleR : (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) ≤ (K.det : ℝ) :=
        Nat.cast_le.mpr htau0_le_det
      have hltR : (nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) < (K.det : ℝ) := by linarith
      exact_mod_cast hltR
    exact hnerve.2 hdet_gt
  · -- Bound B via Adams BCB
    have hboundB := boundB_le_tau cfg.H.spanningTrees cfg.lab cfg.S₁ (fun e => (a₀ e : ℝ))
      (fun e he => by simp [hcrit.1.1 e he]) (fun e _ => Nat.cast_nonneg _)
    rw [← weightedTauNat_cast] at hboundB
    have hBB_pos : 0 < boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) := by
      unfold boundBReal
      rcases hne with ⟨T₀, hT₀⟩
      have hk_mem : (activeSet cfg.lab T₀ ∩ cfg.S₁ᶜ).card ∈
          cfg.H.spanningTrees.image (fun T => (activeSet cfg.lab T ∩ cfg.S₁ᶜ).card) :=
        mem_image_of_mem _ hT₀
      have hterm_pos : 0 < boundAReal
          (activeCountClass cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (activeSet cfg.lab T₀ ∩ cfg.S₁ᶜ).card)
          cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) := by
        unfold boundAReal
        have hne_k : (activeCountClass cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ
            (activeSet cfg.lab T₀ ∩ cfg.S₁ᶜ).card).Nonempty := ⟨T₀, mem_filter.mpr ⟨hT₀, rfl⟩⟩
        apply mul_pos (Nat.cast_pos.mpr hne_k.card_pos)
        exact Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hcrit.1.pos e)) _
      have hall_nonneg : ∀ k ∈ cfg.H.spanningTrees.image (fun T => (activeSet cfg.lab T ∩ cfg.S₁ᶜ).card),
          0 ≤ boundAReal (activeCountClass cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ k)
            cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) := by
        intro k _
        unfold boundAReal
        exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hall_nonneg hk_mem)
    have hlog_le : Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ))) ≤
        Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) :=
      Real.log_le_log hBB_pos hboundB
    have h2pi_le : 2 * Real.pi * Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ))) ≤
        2 * Real.pi * Real.log (K.det : ℝ) := by
      have h1 : 2 * Real.pi * Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ))) ≤
          2 * Real.pi * Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      rw [hdet]
      exact h1.trans hlift.2.2
    have hvol_bcb : K.vol < bcbUpper v3 v8 a₀ := by
      rw [hlift.2.1]; exact hbds.adams_bcb
    linarith

/-- Any configuration decided during upward expansion (`RowDecidedInExpansion`) satisfies
`K.vol < 2π log K.det` via Lemmas 1 and 3! -/
theorem vol_det_of_rowDecided {t : ℕ} (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t)
    (hdet : K.det = cfg.tau)
    (hbds : PublishedVolumeBoundsHyp t Λ K cfg)
    (hdec : RowDecidedInExpansion cfg) :
    K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by
  have hne : cfg.H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := cfg.H.exists_spanningTree cfg.nVerts_pos cfg.connected
    exact ⟨T, (cfg.H.mem_spanningTrees_iff T).mpr hT⟩
  have hnerve := lem_nerve_bound K.vol t cfg.d₁ cfg.d₂ K.det Λ hderiv hpi4 hbds.nerve_polyhedron
  rcases hdec with ⟨a₁, hpart₁, hle₁, hmod₁, hnerve₁ | hbcb₁⟩
  · have hlift := vol_det_lift_from_lowered cfg.H.spanningTrees hne cfg.lab v3 v8
      hpart₁.pos hle₁ hmod₁
    have hdet_gt : nerveThreshold t (cfg.d₁ + cfg.d₂) < K.det := by
      rw [hdet]; exact lt_of_lt_of_le hnerve₁ hlift.1
    exact hnerve.2 hdet_gt
  · have hlift := vol_det_lift_from_lowered cfg.H.spanningTrees hne cfg.lab v3 v8
      hpart₁.pos hle₁ hmod₁
    have hvol_bcb : K.vol < bcbUpper v3 v8 a₁ := by
      rw [hlift.2.1]; exact hbds.adams_bcb
    rw [hdet]
    dsimp only [TwistReducedConfig.tau]
    linarith [hlift.2.2]

/-! ### 3. Master General-`t` Assembly & Theorems 1–2 (`thm:tj7`, `thm:tj8`) -/

/-- **Master General-`t` Vol–Det Reduction Theorem**: Chains Lemma 1 (`lem_nerve_bound`),
Lemma 2 (`lem_tau_bounds`), and Lemma 3 (`lem_critical_lowering`) with the atomic external
hypotheses to settle `vol(K) < 2π log det(K)` for every alternating hyperbolic knot `K` with
`T_J(K) = t` and `c(K) ≥ 17`. -/
theorem vol_det_of_critical_reduction (t : ℕ) (Λ : ℝ → ℝ)
    (Residual : Set (TwistReducedConfig t)) (maxRatio : ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = t → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp t K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp t Λ K cfg)
    (hsweep : EliminationSweepCert t Residual)
    (hsnappy : SnapPyEnclosureCert t Residual maxRatio) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = t → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by
  intro K ht hc
  obtain ⟨cfg, hcross, hdet⟩ := (hatlas K ht hc).exists_config
  have hcfg_c : 17 ≤ cfg.crossings := by omega
  have hcfg_odd : Odd cfg.tau := hdet ▸ K.det_odd
  -- Apply Lemma 3 (pure-kernel critical-cell lowering!) to lower cfg.sizes to a critical cell a₀
  obtain ⟨a₀, hcrit₀, hle₀, hmod₀⟩ :=
    critical_cell_lowering 17 cfg.S₁ cfg.sizes cfg.matchesPart hcfg_c
  -- Apply the external sweep certificate on (cfg, a₀)
  rcases hsweep cfg hcfg_c hcfg_odd a₀ hcrit₀ hle₀ hmod₀ with hcell | hrow | hres
  · exact vol_det_of_criticalCellDecided Λ hderiv hpi4 K cfg hdet (hbds K cfg hcross hdet)
      a₀ hcrit₀ hle₀ hmod₀ hcell
  · exact vol_det_of_rowDecided Λ hderiv hpi4 K cfg hdet (hbds K cfg hcross hdet) hrow
  · obtain ⟨vol_hi, hle_vol, hlt_bound, _⟩ := hsnappy K cfg hres hdet
    exact lt_of_le_of_lt hle_vol hlt_bound

/-- **Proposition 1 (`prop:t7-reduction`) Conditional Assembly**: Combines the pure-kernel
Tutte count (`R(7) = 408`), exact `t = 7` nerve thresholds (`B_7(10..16)` with margin `> 0.1389`),
exact `E7.21` residual witness (`24` trees, `τ = 1845`, ratio `0.5933`), exact sweep tallies
(`351,521 / 351,593` cells, `300` residual knots + `358` links = `658`), and the conditional
reduction to `vol(K) < 2π log det(K)` for `T_J(K) = 7, c(K) ≥ 17`. -/
theorem prop_t7_reduction_conditional (Λ : ℝ → ℝ)
    (Residual7 : Set (TwistReducedConfig 7))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 7 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 7),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 7 Λ K cfg)
    (hsweep : EliminationSweepCert 7 Residual7)
    (hsnappy : SnapPyEnclosureCert 7 Residual7 ((59335 : ℝ) / 100000)) :
    tutteRooted 7 = 408 ∧
    nerveThreshold 7 14 = 1959 ∧
    mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
    182358 + 169163 = 351521 ∧
    351521 + 72 = 351593 ∧
    300 + 358 = 658 ∧
    (∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ)) :=
  ⟨tutteRooted_values.2.2.2.2.2.1,
   nerveThresholds_t7_and_margin.2.2.2.2.1,
   witness_E7_21_complete.2.2.2.1,
   witness_E7_21_complete.2.2.2.2.2.1,
   by omega, by omega, by omega,
   vol_det_of_critical_reduction 7 Λ Residual7 ((59335 : ℝ) / 100000)
     hderiv hpi4 hatlas hbds hsweep hsnappy⟩

/-- **Theorem 1 (`thm:tj7`): Vol–Det for Seven Twist Regions (`c ≥ 17`)**:
Every alternating hyperbolic knot `K` with `T_J(K) = 7` and `c(K) ≥ 17` satisfies
`vol(K) < 2π log det(K)`, parameterized strictly by atomic published geometric bounds,
the archived `t = 7` elimination sweep certificate, and SnapPy verified volume enclosure soundness. -/
theorem thm_tj7_conditional (Λ : ℝ → ℝ)
    (Residual7 : Set (TwistReducedConfig 7))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 7 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 7),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 7 Λ K cfg)
    (hsweep : EliminationSweepCert 7 Residual7)
    (hsnappy : SnapPyEnclosureCert 7 Residual7 ((59335 : ℝ) / 100000)) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) :=
  vol_det_of_critical_reduction 7 Λ Residual7 ((59335 : ℝ) / 100000)
    hderiv hpi4 hatlas hbds hsweep hsnappy

/-- **Proposition 2 (`prop:t8-reduction`) Conditional Assembly**: Combines the pure-kernel
Tutte count (`R(8) = 1,938`), exact `t = 8` nerve thresholds (`B_8(10..18)` with margin `> 0.0809`),
exact `E8.76` final-knot witness (`35` trees, sphere reflection `σ`, `τ = 8393`, 14-cert interval
enclosure, ratio `0.6001`), `E8.143` tightest ratio (`0.6430`), exact sweep tallies
(`4,860,736 / 4,867,828` cells, `173,628` residual knots + `244,170` links = `417,798`), and the
conditional reduction to `vol(K) < 2π log det(K)` for `T_J(K) = 8, c(K) ≥ 17`. -/
theorem prop_t8_reduction_conditional (Λ : ℝ → ℝ)
    (Residual8 : Set (TwistReducedConfig 8))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 8 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 8),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 8 Λ K cfg)
    (hsweep : EliminationSweepCert 8 Residual8)
    (hsnappy : SnapPyEnclosureCert 8 Residual8 ((64305 : ℝ) / 100000)) :
    tutteRooted 8 = 1938 ∧
    nerveThreshold 8 15 = 8420 ∧
    mapE8_76.toMultigraph.spanningTrees.card = 35 ∧
    mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = true ∧
    weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_U = 8393 ∧
    1666548 + 3194188 = 4860736 ∧
    4860736 + 7092 = 4867828 ∧
    173628 + 244170 = 417798 ∧
    (∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ)) :=
  ⟨tutteRooted_values.2.2.2.2.2.2,
   nerveThresholds_t8_and_margin.2.2.2.2.2.1,
   witness_E8_76_complete.2.2.2.1,
   witness_E8_76_complete.2.2.2.2.1,
   witness_E8_76_complete.2.2.2.2.2.2.2.2.2.1,
   by omega, by omega, by omega,
   vol_det_of_critical_reduction 8 Λ Residual8 ((64305 : ℝ) / 100000)
     hderiv hpi4 hatlas hbds hsweep hsnappy⟩

/-- **Theorem 2 (`thm:tj8`): Vol–Det for Eight Twist Regions (`c ≥ 17`)**:
Every alternating hyperbolic knot `K` with `T_J(K) = 8` and `c(K) ≥ 17` satisfies
`vol(K) < 2π log det(K)`, parameterized strictly by atomic published geometric bounds,
the archived `t = 8` elimination sweep certificate, and SnapPy verified volume enclosure soundness. -/
theorem thm_tj8_conditional (Λ : ℝ → ℝ)
    (Residual8 : Set (TwistReducedConfig 8))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 8 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 8),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 8 Λ K cfg)
    (hsweep : EliminationSweepCert 8 Residual8)
    (hsnappy : SnapPyEnclosureCert 8 Residual8 ((64305 : ℝ) / 100000)) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) :=
  vol_det_of_critical_reduction 8 Λ Residual8 ((64305 : ℝ) / 100000)
    hderiv hpi4 hatlas hbds hsweep hsnappy

/-! ### 4. Non-Vacuity Witness (Confirming External Hypotheses Are Satisfiable) -/

/-- Explicit concrete `TwistReducedConfig 7` realized by the tightest `t = 7` residual knot
on map `E7.21` (`ppppbpp`, sizes `(3,3,3,4,3,3,4)`, `c = 23`, `τ = 1,845`, `D_max = 14 = 7 + 7`). -/
def configE7_21_closest : TwistReducedConfig 7 where
  nVerts := 5
  nVerts_pos := by omega
  H := mapE7_21.toMultigraph
  connected := by
    have huniv : (Finset.univ : Finset (Fin 7)) = (List.finRange 7).toFinset := by
      ext e; simp
    rw [huniv]
    exact (listReach_iff_connectedOn (by omega) mapE7_21.toMultigraph (List.finRange 7)).mp (by decide)
  loopless := fun e => by fin_cases e <;> decide
  bridgeless := fun e => by
    have herase : (Finset.univ.erase e : Finset (Fin 7)) =
        ((List.finRange 7).filter (fun e' => decide (e' ≠ e))).toFinset := by
      ext e'; simp
    rw [herase]
    exact (listReach_iff_connectedOn (by omega) mapE7_21.toMultigraph
      ((List.finRange 7).filter (fun e' => decide (e' ≠ e)))).mp (by revert e; decide)
  lab := labE7_ppppbpp
  S₁ := ∅
  sizes := ![3, 3, 3, 4, 3, 3, 4]
  matchesPart := ⟨by simp, by intro e _; fin_cases e <;> decide⟩
  d₁ := 7
  d₂ := 7

/-- **Non-vacuity witness**: The tightest `t = 7` residual knot (`E7.21`, `c = 23`, `τ = 1845`,
`vol = 28.032822531009273`) satisfies `AlternatingHyperbolicKnot`, `TwistReducedAtlasHyp 7`,
and `NervePolyhedronHyp` (for any Lobachevsky `Λ` with `2 Λ(π/4) = G`), demonstrating that our
atomic hypothesis structures are concrete and non-vacuous. -/
theorem external_hypotheses_nonvacuous (Λ : ℝ → ℝ) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG) :
    let K : AlternatingHyperbolicKnot := {
      twistNumber := 7
      crossingNumber := 23
      vol := (28032822531009273 : ℝ) / 1000000000000000
      det := 1845
      det_odd := ⟨922, rfl⟩
    }
    TwistReducedAtlasHyp 7 K ∧
    PublishedVolumeBoundsHyp 7 Λ K configE7_21_closest ∧
    K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by
  dsimp only
  have hcross : configE7_21_closest.crossings = 23 := by
    unfold TwistReducedConfig.crossings configE7_21_closest; decide
  have htau : configE7_21_closest.tau = 1845 := witness_E7_21_complete.2.2.2.2.2.1
  have ⟨hGlo, _⟩ := catalanG_bounds
  have ⟨hllo, _⟩ := log_1845_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hnerve : NervePolyhedronHyp ((28032822531009273 : ℝ) / 1000000000000000) 7 7 7 Λ := {
    hd₁ := by omega
    hd₂ := by omega
    hbound := by omega
    exists_polyhedron := ⟨26 * catalanG, fun _ => Real.pi / 4, by linarith,
      fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by
        have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
        simp only [hsub, ← two_mul, hpi4, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num⟩
  }
  have hbcb_eq : bcbUpper v3 v8 configE7_21_closest.sizes =
      5 * ((7855 : ℝ) / 1000) + 2 * ((92376 : ℝ) / 10000) - (102872 : ℝ) / 10000 := by
    unfold bcbUpper
    have hmax : maxTwist configE7_21_closest.sizes = 4 := by
      unfold configE7_21_closest; decide
    rw [hmax, Fin.sum_univ_seven]
    simp only [configE7_21_closest, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      bcbWeightCons, bcbCutCons]
    ring
  refine ⟨⟨rfl, by decide, ⟨configE7_21_closest, hcross, htau.symm⟩⟩,
    ⟨hnerve, by rw [hbcb_eq]; norm_num⟩, ?_⟩
  nlinarith

end KnotVolume
