/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume

import KnotVolume.Tactics

/-!
# Statement-Fidelity Sanity Checks and Hypothesis-Satisfiability Witnesses for `KnotVolume`

1. Named hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing theorem of
   `Challenge.lean` (with `TutteCountSeven` and `TutteCountEight` inhabited directly by the
   pure-kernel proofs `tutteCountSeven` and `tutteCountEight`):
   - `lem_nerve_bound_nonvacuous`
   - `paper_lem2_tau_bounds_nonvacuous`
   - `paper_lem3_critical_lowering_nonvacuous`
   - `prop_t7_reduction_nonvacuous`
   - `prop_t8_first_stage_nonvacuous`
   - `thm_tj7_nonvacuous`
   - `paper_thm2_tj8_conditional_nonvacuous`
   - `prop_t7_reduction_unconditional_nonvacuous`
   - `prop_t8_first_stage_unconditional_nonvacuous`
   - `thm_tj7_unconditional_census_nonvacuous`
   - `paper_thm2_tj8_unconditional_census_nonvacuous`
   - `paper_thm2_tj8_composed_nonvacuous` (for every row set `R` in place of `R_knot`)
2. Affirmative and negative definition tests referencing public headline definitions (`PlanarNonsep`,
   `Admissible`, `MatchesRepTable`, `weightedTauNat`, `IsCriticalCell`, `MatchesPart`,
   `nerveThreshold`, `tutteRooted`, `bcbUpper`, `NervePolyhedronHyp`,
   `terminalResidual8`).
-/

public section

namespace KnotVolume
namespace Sanity

open Finset SanityHelpers

/-- Hypothesis-satisfiability witness for `KnotVolume.thm_tj7_unconditional_census`. -/
theorem thm_tj7_unconditional_census_nonvacuous :
    ∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
      (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot)
      (augVol polyVol : Knot → TaitDatum 7 → (Fin 7 → Bool) → ℝ) (Λ : ℝ → ℝ)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : ∀ K, twistNumber K = 7 → ∃ X, Realizes K X)
      (_ : ∀ K X, Realizes K X → PlanarNonsep X.σ)
      (_ : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
      (_ : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
      (_ : ∀ K X, Realizes K X →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
      (_ : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
      (_ : ∀ K X, Realizes K X → det K = X.tau)
      (_ : ∀ K X, Realizes K X → linkComponentCount X = 1)
      (_ : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
      (_ : ∀ K X, Realizes K X → Realizes K X.dual)
      (_ : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
      (_ : ∀ K, vol (mirrorKnot K) = vol K)
      (_ : ∀ K, det (mirrorKnot K) = det K)
      (_ : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        augVol K X diag = 2 * polyVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        ∀ vStar : NerveEdgeId 7,
          ∃ θ : PolyEdge 7 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤
              ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
      (_ : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
      (_ : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ →
        Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 →
        vol K ≤ (s.2.2.2 : ℝ) / 1000000)
      (K : Knot) (_ : twistNumber K = 7) (_ : 17 ≤ crossingNumber K), True := by
  refine ⟨Unit, fun _ => 7, fun _ => 23, fun _ => 1845, fun _ => -1,
    fun _ X => witOrbit X, fun _ => (), fun _ _ _ => 0, fun _ _ _ => 0, lobachevskyFn,
    lobachevskyFn_deriv, lobachevskyFn_pi4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, (), rfl, by decide, trivial⟩
  · intro _ _
    exact ⟨witX0, ⟨0, by decide⟩, 1, fun _ => rfl, rfl⟩
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact relabel_preserves_planarNonsep (by omega) hf (witBase_planar op)
  · intro _ X ⟨op, f, _hf, hX⟩ e
    rw [hX]
    have := witBase_size_ge3 op (f⁻¹ (e, false)).1
    exact le_trans (by omega : 1 ≤ 3) this
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (witBase_adm op)).one_bundle
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (witBase_adm op)).twist_reduced
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_crossings hf, witBase_cross op]
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_tau hf, witBase_tau op]
  · intro _ X ⟨op, f, hf, hX⟩
    have hpl : PlanarNonsep X.σ := by
      rw [hX]; exact relabel_preserves_planarNonsep (by omega) hf (witBase_planar op)
    have htau : X.tau = 1845 := by
      rw [hX, relabel_preserves_tau hf, witBase_tau op]
    exact (odd_tau_iff_linkComponentCount_eq_one (by omega) X hpl).1 (htau ▸ ⟨922, rfl⟩)
  · intro _ _ _ hf hX; exact witOrbit_relabel hf hX
  · intro _ _ hX; exact witOrbit_dual hX
  · intro _ _ hX; exact witOrbit_mirror hX
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _
    refine ⟨fun _ => Real.pi / 4, fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp only [hsub, ← two_mul, lobachevskyFn_pi4, Finset.sum_const, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt catalanG_pos)
  · intro _ X ⟨op, f, _hf, hX⟩
    have hge3 : ∀ e : Fin 7, 3 ≤ X.size e := by
      intro e; rw [hX]; exact witBase_size_ge3 op (f⁻¹ (e, false)).1
    have hle4 : ∀ e : Fin 7, X.size e ≤ 4 := by
      have h4 : (List.finRange 4).all (fun op =>
          (List.finRange 7).all fun e => decide ((witBase op).size e ≤ 4)) = true := by
        decide +kernel
      intro e; rw [hX]
      exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h4 op (List.mem_finRange op))
        (f⁻¹ (e, false)).1 (List.mem_finRange _))
    have hw : ∀ e : Fin 7, (7855 : ℝ) / 1000 ≤ bcbWeightCons v3 v8 (X.size e) := by
      intro e
      have h3 := hge3 e
      have h4 := hle4 e
      interval_cases hsz : X.size e
      · unfold bcbWeightCons; norm_num
      · unfold bcbWeightCons; norm_num
    have hcut : bcbCutCons v3 (maxTwist X.size) ≤ (154972 : ℝ) / 10000 := by
      have hmax_le : maxTwist X.size ≤ 4 := by
        unfold maxTwist
        exact Finset.sup_le fun e _ => hle4 e
      have hmax_ge : 3 ≤ maxTwist X.size := by
        unfold maxTwist
        exact (hge3 0).trans (Finset.le_sup (f := X.size) (Finset.mem_univ (0 : Fin 7)))
      interval_cases hm : maxTwist X.size
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
    have hsum : (7 : ℝ) * ((7855 : ℝ) / 1000) ≤ ∑ e : Fin 7, bcbWeightCons v3 v8 (X.size e) := by
      calc (7 : ℝ) * ((7855 : ℝ) / 1000)
          = ∑ _e : Fin 7, ((7855 : ℝ) / 1000) := by simp
        _ ≤ ∑ e : Fin 7, bcbWeightCons v3 v8 (X.size e) := Finset.sum_le_sum fun e _ => hw e
    unfold bcbUpper
    linarith
  · intro _ _ _ s _ _ _ _
    have : (0 : ℝ) ≤ (s.2.2.2 : ℝ) / 1000000 := by positivity
    linarith

/-- Hypothesis-satisfiability witness for `KnotVolume.thm_tj7` (inhabiting `TutteCountSeven`
via `tutteCountSeven`). -/
theorem thm_tj7_nonvacuous :
    ∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
      (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot)
      (augVol polyVol : Knot → TaitDatum 7 → (Fin 7 → Bool) → ℝ) (Λ : ℝ → ℝ)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : ∀ K, twistNumber K = 7 → ∃ X, Realizes K X)
      (_ : ∀ K X, Realizes K X → PlanarNonsep X.σ)
      (_ : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
      (_ : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
      (_ : ∀ K X, Realizes K X →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
      (_ : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
      (_ : ∀ K X, Realizes K X → det K = X.tau)
      (_ : ∀ K X, Realizes K X → linkComponentCount X = 1)
      (_ : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
      (_ : ∀ K X, Realizes K X → Realizes K X.dual)
      (_ : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
      (_ : ∀ K, vol (mirrorKnot K) = vol K)
      (_ : ∀ K, det (mirrorKnot K) = det K)
      (_ : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        augVol K X diag = 2 * polyVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        ∀ vStar : NerveEdgeId 7,
          ∃ θ : PolyEdge 7 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤
              ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
      (_ : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
      (_ : TutteCountSeven)
      (_ : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ →
        Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 →
        vol K ≤ (s.2.2.2 : ℝ) / 1000000)
      (K : Knot) (_ : twistNumber K = 7) (_ : 17 ≤ crossingNumber K), True := by
  obtain ⟨Knot, tw, cr, dt, vl, Realizes, mirrorKnot, augVol, polyVol, Λ, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, K, ht, hc, _⟩ :=
    thm_tj7_unconditional_census_nonvacuous
  exact ⟨Knot, tw, cr, dt, vl, Realizes, mirrorKnot, augVol, polyVol, Λ, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, tutteCountSeven, h21,
    K, ht, hc, trivial⟩

/-! ### 4. Named Hypothesis-Satisfiability Witnesses for All Binder-Bearing Spec Theorems -/

/-- Hypothesis-satisfiability witness for `KnotVolume.lem_nerve_bound`. -/
theorem lem_nerve_bound_nonvacuous :
    ∃ (t : ℕ) (_ : 2 ≤ t) (vol : ℝ) (σ : Equiv.Perm (Dart t)) (_ : PlanarNonsep σ)
      (diag : Fin t → Bool) (vStar : NerveEdgeId t) (_det : ℕ) (Λ : ℝ → ℝ)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : NervePolyhedronHyp vol σ diag vStar Λ), True := by
  refine ⟨7, by omega, 0, configE7_21_closest.σ, configE7_21_closest.planar,
    configE7_21_closest.diag, configE7_21_closest.nerveEdge, 2000, lobachevskyFn,
    lobachevskyFn_deriv, lobachevskyFn_pi4, ?_, trivial⟩
  have hcard26 : (hemisphereEdges configE7_21_closest.σ configE7_21_closest.diag
      configE7_21_closest.nerveEdge).card = 26 := by
    have h := hemisphereEdges_card (by omega) configE7_21_closest.σ configE7_21_closest.planar
      configE7_21_closest.diag configE7_21_closest.nerveEdge
    have hd : nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).1 +
        nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).2 = 14 := by decide +kernel
    omega
  refine ⟨⟨26 * catalanG, fun _ => Real.pi / 4, ?_, ?_, ?_⟩⟩
  · linarith [catalanG_pos]
  · intro _ _; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp only [hsub, ← two_mul, lobachevskyFn_pi4, Finset.sum_const, nsmul_eq_mul, hcard26]
    norm_num

/-- Hypothesis-satisfiability witness for `KnotVolume.paper_lem2_tau_bounds`. -/
theorem paper_lem2_tau_bounds_nonvacuous :
    ∃ (n t : ℕ) (_ : 0 < n) (H : FinMultigraph n t) (_ : H.ConnectedOn Finset.univ)
      (_ : Fin t → EdgeLabel) (_ : Finset (Fin t)), True := by
  refine ⟨2, 2, by omega, bondGraph 2, ?_, fun _ => .path, ∅, trivial⟩
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨0, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- Hypothesis-satisfiability witness for `KnotVolume.paper_lem3_critical_lowering`. -/
theorem paper_lem3_critical_lowering_nonvacuous :
    ∃ (n m : ℕ) (_ : 0 < n) (H : FinMultigraph n m) (_ : H.ConnectedOn Finset.univ)
      (_ : H.IsLoopless) (_ : H.HasNoBridges) (_ : Fin m → EdgeLabel) (_ : Finset (Fin m))
      (_ : ℝ) (_ : ℝ), True := by
  refine ⟨2, 2, by omega, bondGraph 2, ?_, ?_, ?_, fun _ => .path, ∅, 1, 3, trivial⟩
  · intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  · intro e; fin_cases e <;> decide
  · intro e u v
    fin_cases e <;> fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
    · exact .refl
    · exact .single ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl

/-- Hypothesis-satisfiability witness for `KnotVolume.prop_t7_reduction_unconditional`. -/
theorem prop_t7_reduction_unconditional_nonvacuous :
    ∃ (σ : Equiv.Perm (Dart 7)) (_ : PlanarNonsep σ), True :=
  ⟨Sweep.rep7 14, witBase_planar ⟨0, by decide⟩, trivial⟩

/-- Hypothesis-satisfiability witness for `KnotVolume.prop_t7_reduction` (inhabiting
`TutteCountSeven` via `tutteCountSeven`). -/
theorem prop_t7_reduction_nonvacuous :
    ∃ (_ : TutteCountSeven) (σ : Equiv.Perm (Dart 7)) (_ : PlanarNonsep σ), True :=
  ⟨tutteCountSeven, Sweep.rep7 14, witBase_planar ⟨0, by decide⟩, trivial⟩

/-- Hypothesis-satisfiability witness for `KnotVolume.prop_t8_first_stage_unconditional`. -/
theorem prop_t8_first_stage_unconditional_nonvacuous :
    ∃ (σ : Equiv.Perm (Dart 8)) (_ : PlanarNonsep σ), True :=
  ⟨Sweep.rep8 0, Sweep.census8_pns Sweep.checks8_maps (c := (0, 0, 0)) (by decide) (by decide),
    trivial⟩

/-- Hypothesis-satisfiability witness for `KnotVolume.prop_t8_first_stage` (inhabiting
`TutteCountEight` via `tutteCountEight`). -/
theorem prop_t8_first_stage_nonvacuous :
    ∃ (_ : TutteCountEight) (σ : Equiv.Perm (Dart 8)) (_ : PlanarNonsep σ), True :=
  ⟨tutteCountEight, Sweep.rep8 0,
    Sweep.census8_pns Sweep.checks8_maps (c := (0, 0, 0)) (by decide) (by decide), trivial⟩

/-- Hypothesis-satisfiability witness for `KnotVolume.paper_thm2_tj8_unconditional_census`. -/
theorem paper_thm2_tj8_unconditional_census_nonvacuous :
    ∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
      (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
      (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
      (Residual8 : Set (TaitDatum 8)) (certVolHi : TaitDatum 8 → ℝ)
      (_ : ∀ K X, Realizes K X → ∀ i < 62,
        MatchesRepTable8 i X.σ ∧ 17 ≤ X.crossings ∧ Odd X.tau →
        ∀ a₀ : Fin 8 → ℕ,
          let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
          IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧
            (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
          ∀ p ∈ Sweep.survivorParts8,
            p.1 = i ∧
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
            p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
            ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
              (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) →
              (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
                ∃ vStar : NerveEdgeId 8,
                  let uv := nerveEdgeEndpoints X.σ diag vStar
                  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
                  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
                  nerveThreshold 8 D < X.tau) ∨
              bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
              X ∈ Residual8)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
      (_ : ∀ K X, Realizes K X → PlanarNonsep X.σ)
      (_ : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
      (_ : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
      (_ : ∀ K X, Realizes K X →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
      (_ : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
      (_ : ∀ K X, Realizes K X → det K = X.tau)
      (_ : ∀ K X, Realizes K X → linkComponentCount X = 1)
      (_ : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
      (_ : ∀ K X, Realizes K X → Realizes K X.dual)
      (_ : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
      (_ : ∀ K, vol (mirrorKnot K) = vol K)
      (_ : ∀ K, det (mirrorKnot K) = det K)
      (_ : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        augVol K X diag = 2 * polyVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        ∀ vStar : NerveEdgeId 8,
          ∃ θ : PolyEdge 8 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤
              ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
      (_ : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
      (_ : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X)
      (_ : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ))
      (K : Knot) (_ : twistNumber K = 8) (_ : 17 ≤ crossingNumber K), True := by
  refine ⟨Unit, fun _ => 8, fun _ => 34, fun _ => 8393, fun _ => -1,
    fun _ X => wit8Orbit X, fun _ => (), fun _ _ _ => 0, fun _ _ _ => 0, lobachevskyFn,
    {X : TaitDatum 8 | wit8Orbit X}, fun _ => (3406806413898797 : ℝ) / 100000000000000,
    ?_, lobachevskyFn_deriv, lobachevskyFn_pi4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, (), rfl, by decide,
    trivial⟩
  · intro _ X hX
    intros
    exact Or.inr (Or.inr hX)
  · intro _ _
    exact ⟨wit8X0, ⟨0, by decide⟩, 1, fun _ => rfl, rfl⟩
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact relabel_preserves_planarNonsep (by omega) hf (wit8Base_planar op)
  · intro _ X ⟨op, f, _hf, hX⟩ e
    rw [hX]
    exact le_trans (by omega : 1 ≤ 2) (wit8Base_size_ge2 op (f⁻¹ (e, false)).1)
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (wit8Base_adm op)).one_bundle
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (wit8Base_adm op)).twist_reduced
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_crossings hf, wit8Base_cross op]
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_tau hf, wit8Base_tau op]
  · intro _ X ⟨op, f, hf, hX⟩
    have hpl : PlanarNonsep X.σ := by
      rw [hX]; exact relabel_preserves_planarNonsep (by omega) hf (wit8Base_planar op)
    have htau : X.tau = 8393 := by
      rw [hX, relabel_preserves_tau hf, wit8Base_tau op]
    exact (odd_tau_iff_linkComponentCount_eq_one (by omega) X hpl).1 (htau ▸ ⟨4196, rfl⟩)
  · intro _ _ _ hf hX; exact wit8Orbit_relabel hf hX
  · intro _ _ hX; exact wit8Orbit_dual hX
  · intro _ _ hX; exact wit8Orbit_mirror hX
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _
    refine ⟨fun _ => Real.pi / 4, fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp only [hsub, ← two_mul, lobachevskyFn_pi4, Finset.sum_const, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt catalanG_pos)
  · intro _ X ⟨op, f, _hf, hX⟩
    have hv3 := v3_bounds
    have hge2 : ∀ e : Fin 8, 2 ≤ X.size e := by
      intro e; rw [hX]; exact wit8Base_size_ge2 op (f⁻¹ (e, false)).1
    have hw : ∀ e : Fin 8, (6 : ℝ) ≤ bcbWeightCons v3 v8 (X.size e) := by
      intro e
      have h2 := hge2 e
      rcases hsz : X.size e with _ | _ | _ | _ | _ | k
      · omega
      · omega
      · unfold bcbWeightCons; linarith [hv3.1]
      · unfold bcbWeightCons; norm_num
      · unfold bcbWeightCons; norm_num
      · unfold bcbWeightCons; linarith [hv3.1]
    have hcut : bcbCutCons v3 (maxTwist X.size) ≤ 16 := by
      rcases hm : maxTwist X.size with _ | _ | _ | _ | _ | k
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; linarith [hv3.2]
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
    have hsum : (48 : ℝ) ≤ ∑ e : Fin 8, bcbWeightCons v3 v8 (X.size e) := by
      calc (48 : ℝ) = ∑ _e : Fin 8, (6 : ℝ) := by simp; norm_num
        _ ≤ ∑ e : Fin 8, bcbWeightCons v3 v8 (X.size e) := Finset.sum_le_sum fun e _ => hw e
    unfold bcbUpper
    linarith
  · intro _ _ _ _
    norm_num
  · intro X ⟨op, f, hf, hX⟩
    have htau : X.tau = 8393 := by
      rw [hX, relabel_preserves_tau hf, wit8Base_tau op]
    rw [htau]
    simp only [Nat.cast_ofNat]
    have ⟨hllo8, _⟩ := log_8393_bounds
    have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
    have hprod : (2 : ℝ) * 3.14159265358979323846 * ((564697 : ℝ) / 62500) <
        2 * Real.pi * Real.log (8393 : ℝ) := by
      have h1 : (2 : ℝ) * 3.14159265358979323846 < 2 * Real.pi := by linarith
      exact mul_lt_mul'' h1 hllo8 (by positivity) (by positivity)
    linarith

/-- Hypothesis-satisfiability witness for `KnotVolume.paper_thm2_tj8_composed`: for every finite row
set `R`, hence for the `R_knot` the theorem produces, one model satisfies all its premises, with the
two external volume premises stated on `terminalResidual8 R`. -/
theorem paper_thm2_tj8_composed_nonvacuous (R : Finset (ℕ × ℕ × ℕ × List ℕ)) :
    ∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
      (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
      (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
      (certVolHi : TaitDatum 8 → ℝ)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
      (_ : ∀ K X, Realizes K X → PlanarNonsep X.σ)
      (_ : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
      (_ : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
      (_ : ∀ K X, Realizes K X →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
      (_ : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
      (_ : ∀ K X, Realizes K X → det K = X.tau)
      (_ : ∀ K X, Realizes K X → linkComponentCount X = 1)
      (_ : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
      (_ : ∀ K X, Realizes K X → Realizes K X.dual)
      (_ : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
      (_ : ∀ K, vol (mirrorKnot K) = vol K)
      (_ : ∀ K, det (mirrorKnot K) = det K)
      (_ : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        augVol K X diag = 2 * polyVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        ∀ vStar : NerveEdgeId 8,
          ∃ θ : PolyEdge 8 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤
              ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
      (_ : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
      (_ : ∀ K X, Realizes K X → X ∈ terminalResidual8 R → vol K ≤ certVolHi X)
      (_ : ∀ X, X ∈ terminalResidual8 R →
        certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ))
      (K : Knot) (_ : twistNumber K = 8) (_ : 17 ≤ crossingNumber K), True := by
  refine ⟨Unit, fun _ => 8, fun _ => 34, fun _ => 8393, fun _ => -1,
    fun _ X => wit8Orbit X, fun _ => (), fun _ _ _ => 0, fun _ _ _ => 0, lobachevskyFn,
    fun X => 2 * Real.pi * Real.log (X.tau : ℝ) - 1,
    lobachevskyFn_deriv, lobachevskyFn_pi4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, (), rfl, by decide,
    trivial⟩
  · intro _ _
    exact ⟨wit8X0, ⟨0, by decide⟩, 1, fun _ => rfl, rfl⟩
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact relabel_preserves_planarNonsep (by omega) hf (wit8Base_planar op)
  · intro _ X ⟨op, f, _hf, hX⟩ e
    rw [hX]
    exact le_trans (by omega : 1 ≤ 2) (wit8Base_size_ge2 op (f⁻¹ (e, false)).1)
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (wit8Base_adm op)).one_bundle
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX]
    exact (relabel_preserves_admissible hf (wit8Base_adm op)).twist_reduced
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_crossings hf, wit8Base_cross op]
  · intro _ X ⟨op, f, hf, hX⟩
    rw [hX, relabel_preserves_tau hf, wit8Base_tau op]
  · intro _ X ⟨op, f, hf, hX⟩
    have hpl : PlanarNonsep X.σ := by
      rw [hX]; exact relabel_preserves_planarNonsep (by omega) hf (wit8Base_planar op)
    have htau : X.tau = 8393 := by
      rw [hX, relabel_preserves_tau hf, wit8Base_tau op]
    exact (odd_tau_iff_linkComponentCount_eq_one (by omega) X hpl).1 (htau ▸ ⟨4196, rfl⟩)
  · intro _ _ _ hf hX; exact wit8Orbit_relabel hf hX
  · intro _ _ hX; exact wit8Orbit_dual hX
  · intro _ _ hX; exact wit8Orbit_mirror hX
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _
    refine ⟨fun _ => Real.pi / 4, fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp only [hsub, ← two_mul, lobachevskyFn_pi4, Finset.sum_const, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt catalanG_pos)
  · intro _ X ⟨op, f, _hf, hX⟩
    have hv3 := v3_bounds
    have hge2 : ∀ e : Fin 8, 2 ≤ X.size e := by
      intro e; rw [hX]; exact wit8Base_size_ge2 op (f⁻¹ (e, false)).1
    have hw : ∀ e : Fin 8, (6 : ℝ) ≤ bcbWeightCons v3 v8 (X.size e) := by
      intro e
      have h2 := hge2 e
      rcases hsz : X.size e with _ | _ | _ | _ | _ | k
      · omega
      · omega
      · unfold bcbWeightCons; linarith [hv3.1]
      · unfold bcbWeightCons; norm_num
      · unfold bcbWeightCons; norm_num
      · unfold bcbWeightCons; linarith [hv3.1]
    have hcut : bcbCutCons v3 (maxTwist X.size) ≤ 16 := by
      rcases hm : maxTwist X.size with _ | _ | _ | _ | _ | k
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; linarith [hv3.2]
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
      · unfold bcbCutCons; norm_num
    have hsum : (48 : ℝ) ≤ ∑ e : Fin 8, bcbWeightCons v3 v8 (X.size e) := by
      calc (48 : ℝ) = ∑ _e : Fin 8, (6 : ℝ) := by simp; norm_num
        _ ≤ ∑ e : Fin 8, bcbWeightCons v3 v8 (X.size e) := Finset.sum_le_sum fun e _ => hw e
    unfold bcbUpper
    linarith
  · intro _ X _ _
    have h : 0 ≤ 2 * Real.pi * Real.log (X.tau : ℝ) :=
      mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    change (-1 : ℝ) ≤ 2 * Real.pi * Real.log (X.tau : ℝ) - 1
    linarith
  · intro X _
    exact sub_one_lt _

/-- Hypothesis-satisfiability witness for `KnotVolume.paper_thm2_tj8_conditional` (inhabiting
`TutteCountEight` via `tutteCountEight`). -/
theorem paper_thm2_tj8_conditional_nonvacuous :
    ∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
      (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
      (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
      (Residual8 : Set (TaitDatum 8)) (certVolHi : TaitDatum 8 → ℝ)
      (_ : ∀ K X, Realizes K X → ∀ i < 62,
        MatchesRepTable8 i X.σ ∧ 17 ≤ X.crossings ∧ Odd X.tau →
        ∀ a₀ : Fin 8 → ℕ,
          let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
          IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧
            (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
          ∀ p ∈ Sweep.survivorParts8,
            p.1 = i ∧
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
            p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
            ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
              (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) →
              (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
                ∃ vStar : NerveEdgeId 8,
                  let uv := nerveEdgeEndpoints X.σ diag vStar
                  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
                  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
                  nerveThreshold 8 D < X.tau) ∨
              bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
              X ∈ Residual8)
      (_ : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
      (_ : 2 * Λ (Real.pi / 4) = catalanG)
      (_ : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
      (_ : ∀ K X, Realizes K X → PlanarNonsep X.σ)
      (_ : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
      (_ : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
      (_ : ∀ K X, Realizes K X →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
      (_ : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
      (_ : ∀ K X, Realizes K X → det K = X.tau)
      (_ : ∀ K X, Realizes K X → linkComponentCount X = 1)
      (_ : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
      (_ : ∀ K X, Realizes K X → Realizes K X.dual)
      (_ : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
      (_ : ∀ K, vol (mirrorKnot K) = vol K)
      (_ : ∀ K, det (mirrorKnot K) = det K)
      (_ : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        augVol K X diag = 2 * polyVol K X diag)
      (_ : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
        ∀ vStar : NerveEdgeId 8,
          ∃ θ : PolyEdge 8 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤
              ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
      (_ : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
      (_ : TutteCountEight)
      (_ : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X)
      (_ : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ))
      (K : Knot) (_ : twistNumber K = 8) (_ : 17 ≤ crossingNumber K), True := by
  obtain ⟨Knot, tw, cr, dt, vl, Realizes, mirrorKnot, augVol, polyVol, Λ, Residual8, certVolHi,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, K, ht, hc, _⟩ := paper_thm2_tj8_unconditional_census_nonvacuous
  exact ⟨Knot, tw, cr, dt, vl, Realizes, mirrorKnot, augVol, polyVol, Λ, Residual8, certVolHi,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    tutteCountEight, h21, h22, K, ht, hc, trivial⟩

/-! ### 5. Affirmative and Negative Definition Tests Referencing Spec Identifiers -/

/-- Affirmative test: `bondGraph 7` with `(5, 2, 2, 2, 2, 2, 2)` has `τ = 1024`. -/
theorem sanity_pos_bond7_tau :
    weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 :=
  worked_7bond_check.2.1

/-- Negative test: `bondGraph 7` with `(5, 2, 2, 2, 2, 2, 2)` does not have `τ = 1025`. -/
theorem sanity_neg_bond7_tau :
    weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes ≠ 1025 := by
  rw [worked_7bond_check.2.1]; decide

/-- Affirmative test: `nerveThreshold 7 14 = 1959`. -/
theorem sanity_pos_nerveThreshold_7_14 : nerveThreshold 7 14 = 1959 :=
  nerveThresholds_t7_and_margin.2.2.2.2.1

/-- Negative test: `nerveThreshold 7 14 ≠ 1960`. -/
theorem sanity_neg_nerveThreshold_7_14 : nerveThreshold 7 14 ≠ 1960 := by
  rw [nerveThresholds_t7_and_margin.2.2.2.2.1]; decide

/-- Affirmative test: `tutteRooted 7 = 408`. -/
theorem sanity_pos_tutteRooted_7 : tutteRooted 7 = 408 :=
  tutteRooted_values.2.2.2.2.2.1

/-- Negative test: `tutteRooted 7 ≠ 407`. -/
theorem sanity_neg_tutteRooted_7 : tutteRooted 7 ≠ 407 := by
  rw [tutteRooted_values.2.2.2.2.2.1]; decide

/-- Affirmative test: `Sweep.rep7 14` satisfies `PlanarNonsep` and `MatchesRepTable 14`. -/
theorem sanity_pos_rep14_planar_and_table :
    PlanarNonsep (Sweep.rep7 14) ∧ MatchesRepTable 14 (Sweep.rep7 14) :=
  ⟨witBase_planar ⟨0, by decide⟩, matchesRepTable_rep7 (by decide)⟩

/-- Negative test: the identity permutation on 7 edges is not `PlanarNonsep` and does not match
class map 14. -/
theorem sanity_neg_id_not_planar : ¬ PlanarNonsep (1 : Equiv.Perm (Dart 7)) := by
  unfold PlanarNonsep; decide +kernel

/-- Affirmative test: `(5, 2, 2, 2, 2, 2, 2)` is a critical cell at `c_min = 17` with `S₁ = ∅`. -/
theorem sanity_pos_isCriticalCell : IsCriticalCell 17 (∅ : Finset (Fin 7)) bond7Sizes := by
  refine ⟨⟨by simp, fun e _ => by fin_cases e <;> decide⟩, ?_, Or.inl ?_⟩
  · exact le_of_eq worked_7bond_check.1.symm
  · intro e _; fin_cases e <;> decide

/-- Negative test: `(6, 2, 2, 2, 2, 2, 2)` is not a critical cell at `c_min = 17` with `S₁ = ∅`. -/
theorem sanity_neg_not_isCriticalCell :
    ¬ IsCriticalCell 17 (∅ : Finset (Fin 7)) ![6, 2, 2, 2, 2, 2, 2] := by
  rintro ⟨_, _, hle | heq⟩
  · have h0 := hle 0 (by simp)
    norm_num at h0
  · have : (∑ e : Fin 7, (![6, 2, 2, 2, 2, 2, 2] : Fin 7 → ℕ) e) = 18 := by
      rw [Fin.sum_univ_seven]; norm_num
    omega

/-- Affirmative test: `E7.21` witness datum `witX0` is `Admissible` and `twistReduced`. -/
theorem sanity_pos_witX0_admissible :
    Admissible witX0 ∧ twistReduced witX0.σ witX0.lab (fun e => decide (witX0.size e = 1)) = true :=
  ⟨witBase_adm ⟨0, by decide⟩, (witBase_adm ⟨0, by decide⟩).twist_reduced⟩

/-- Negative test: a datum with size `1` labelled `.path` is not `Admissible`. -/
theorem sanity_neg_one_path_not_admissible :
    ¬ Admissible (⟨Sweep.rep7 14, fun _ => .path, fun _ => 1⟩ : TaitDatum 7) := by
  intro h
  have := h.one_bundle 0 rfl
  cases this

/-! ### 6. Comprehensive Affirmative and Negative Definition Tests Across the Spec Surface -/

/-- Affirmative tests for multigraph, spanning-tree polynomial, Bounds A/B, and BCB definitions. -/
theorem sanity_pos_multigraph_tau_defs :
    (bondGraph 2).adjOn Finset.univ 0 1 ∧
    (bondGraph 2).adjOnBool Finset.univ 0 1 = true ∧
    (1 : Fin 2) ∈ (bondGraph 2).reachSet Finset.univ 0 1 ∧
    (bondGraph 2).isConnectedBool Finset.univ = true ∧
    (bondGraph 2).ConnectedOn Finset.univ ∧
    (bondGraph 2).IsLoopless ∧
    (bondGraph 2).HasNoBridges ∧
    isActiveBool (fun _ : Fin 2 => EdgeLabel.path) {0} 1 = true ∧
    (1 : Fin 2) ∈ activeSet (fun _ : Fin 2 => EdgeLabel.path) {0} ∧
    treeTermNat (fun _ : Fin 2 => EdgeLabel.path) ![2, 3] {0} = 3 ∧
    treeTermReal (fun _ : Fin 1 => EdgeLabel.bundle) (fun _ => (2 : ℝ)) ∅ = 1 ∧
    weightedTauReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => (2 : ℝ)) = 1 ∧
    edgeActiveCount ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) 0 = 0 ∧
    activeCountClass ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) Finset.univ 0 = {∅} ∧
    boundAReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) ∅ (fun _ => (2 : ℝ)) = 1 ∧
    boundBReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) ∅ (fun _ => (2 : ℝ)) = 1 ∧
    coeffActiveNat ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => 2) 0 = 0 ∧
    coeffInactiveNat ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => 2) 0 = 1 ∧
    MatchesPart (∅ : Finset (Fin 1)) (fun _ => 2) ∧
    bcbWeightCons v3 v8 3 = (7855 : ℝ) / 1000 ∧
    bcbCutCons v3 3 = (10087 : ℝ) / 1000 ∧
    bcbWeightPrint v3 v8 3 = (78549 : ℝ) / 10000 ∧
    bcbCutPrint v3 3 = (10088 : ℝ) / 1000 ∧
    maxTwist (fun _ : Fin 2 => (3 : ℕ)) = 3 ∧
    bcbUpper v3 v8 (fun _ : Fin 1 => (3 : ℕ)) = (7855 : ℝ) / 1000 - (10087 : ℝ) / 1000 ∧
    bcbPrinted v3 v8 (fun _ : Fin 1 => (3 : ℕ)) = (78549 : ℝ) / 10000 - (10088 : ℝ) / 1000 ∧
    bond8Sizes 0 = 3 := by
  refine ⟨⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide, by decide,
    ?_, fun e => by fin_cases e <;> decide, ?_,
    by decide, by decide, by decide, ?_, ?_, by decide, by decide, ?_, ?_, by decide, by decide,
    ⟨by simp, fun _ _ => le_rfl⟩, rfl, rfl, rfl, rfl, by decide, ?_, ?_, rfl⟩
  · intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  · intro e u v
    fin_cases e <;> fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
    · exact .refl
    · exact .single ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  · simp [treeTermReal, activeSet, isActiveBool]
  · simp [weightedTauReal, treeTermReal, activeSet, isActiveBool]
  · simp [boundAReal]
  · simp [boundBReal, boundAReal, activeCountClass, activeSet, isActiveBool]
  · have hm : maxTwist (fun _ : Fin 1 => (3 : ℕ)) = 3 := by decide
    simp [bcbUpper, hm, bcbWeightCons, bcbCutCons]
  · have hm : maxTwist (fun _ : Fin 1 => (3 : ℕ)) = 3 := by decide
    simp [bcbPrinted, hm, bcbWeightPrint, bcbCutPrint]

/-- Negative tests for multigraph, spanning-tree polynomial, Bounds A/B, BCB, and config predicates. -/
theorem sanity_neg_multigraph_tau_defs :
    ¬ ((bondGraph 2).adjOn ∅ 0 1 ∨
       (bondGraph 2).adjOnBool ∅ 0 1 = true ∨
       (1 : Fin 2) ∈ (bondGraph 2).reachSet ∅ 0 1 ∨
       (bondGraph 2).isConnectedBool ∅ = true ∨
       (bondGraph 2).ConnectedOn ∅ ∨
       (⟨fun _ => (0, 0)⟩ : FinMultigraph 1 1).IsLoopless ∨
       (bondGraph 1).HasNoBridges ∨
       isActiveBool (fun _ : Fin 2 => EdgeLabel.path) {0} 0 = true ∨
       (0 : Fin 2) ∈ activeSet (fun _ : Fin 2 => EdgeLabel.path) {0} ∨
       treeTermNat (fun _ : Fin 2 => EdgeLabel.path) ![2, 3] {0} = 2 ∨
       treeTermReal (fun _ : Fin 1 => EdgeLabel.bundle) (fun _ => (2 : ℝ)) ∅ = 2 ∨
       weightedTauReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => (2 : ℝ)) = 2 ∨
       edgeActiveCount ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) 0 = 1 ∨
       activeCountClass ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) Finset.univ 0 = ∅ ∨
       boundAReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) ∅ (fun _ => (2 : ℝ)) = 2 ∨
       boundBReal ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) ∅ (fun _ => (2 : ℝ)) = 2 ∨
       coeffActiveNat ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => 2) 0 = 1 ∨
       coeffInactiveNat ({∅} : Finset (Finset (Fin 1))) (fun _ => EdgeLabel.bundle) (fun _ => 2) 0 = 0 ∨
       MatchesPart (∅ : Finset (Fin 1)) (fun _ => 1) ∨
       bcbWeightCons v3 v8 3 = 0 ∨
       bcbCutCons v3 3 = 0 ∨
       bcbWeightPrint v3 v8 3 = 0 ∨
       bcbCutPrint v3 3 = 0 ∨
       maxTwist (fun _ : Fin 2 => (3 : ℕ)) = 4 ∨
       bcbUpper v3 v8 (fun _ : Fin 1 => (3 : ℕ)) = 0 ∨
       bcbPrinted v3 v8 (fun _ : Fin 1 => (3 : ℕ)) = 0 ∨
       bond8Sizes 0 = 2 ∨
       (sanityCfg5 : TwistReducedConfig 5).crossings = 1 ∨
       sanityCfg5.tau = 0 ∨
       sanityCfg5.d₁ = 0 ∨
       sanityCfg5.d₂ = 0 ∨
       RowDecidedInExpansion sanityCfg5 ∨
       CriticalCellDecidedByBounds sanityCfg5 (fun _ => 2)) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h)
  · rcases h with ⟨e, he, _⟩; exact Finset.notMem_empty e he
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · have h01 := h 0 1
    have hEq : ∀ a b, Relation.ReflTransGen ((bondGraph 2).adjOn ∅) a b → a = b := by
      intro a b hr
      induction hr with
      | refl => rfl
      | tail _ hadj _ => rcases hadj with ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
    exact absurd (hEq 0 1 h01) (by decide)
  · exact h 0 rfl
  · have h01 := h 0 0 1
    have hEq : ∀ a b, Relation.ReflTransGen ((bondGraph 1).adjOn (Finset.univ.erase 0)) a b → a = b := by
      intro a b hr
      induction hr with
      | refl => rfl
      | tail _ hadj _ =>
        rcases hadj with ⟨e, he, _⟩
        have : e = 0 := Subsingleton.elim e 0
        subst this
        exact absurd he (Finset.notMem_erase 0 _)
    exact absurd (hEq 0 1 h01) (by decide)
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · simp [treeTermReal, activeSet, isActiveBool] at h
  · simp [weightedTauReal, treeTermReal, activeSet, isActiveBool] at h
  · revert h; decide
  · revert h; decide
  · simp [boundAReal] at h
  · simp [boundBReal, boundAReal, activeCountClass, activeSet, isActiveBool] at h
  · revert h; decide
  · revert h; decide
  · have := h.2 0 (by simp); dsimp at this; omega
  · unfold bcbWeightCons at h; norm_num at h
  · unfold bcbCutCons at h; norm_num at h
  · unfold bcbWeightPrint at h; norm_num at h
  · unfold bcbCutPrint at h; norm_num at h
  · revert h; decide
  · have hm : maxTwist (fun _ : Fin 1 => (3 : ℕ)) = 3 := by decide
    simp [bcbUpper, hm, bcbWeightCons, bcbCutCons] at h; norm_num at h
  · have hm : maxTwist (fun _ : Fin 1 => (3 : ℕ)) = 3 := by decide
    simp [bcbPrinted, hm, bcbWeightPrint, bcbCutPrint] at h; norm_num at h
  · revert h; decide
  · unfold TwistReducedConfig.crossings sanityCfg5 at h; revert h; decide +kernel
  · have := sanityCfg5_tau; omega
  · unfold TwistReducedConfig.d₁ sanityCfg5 at h; revert h; decide +kernel
  · unfold TwistReducedConfig.d₂ sanityCfg5 at h; revert h; decide +kernel
  · exact sanityCfg5_not_row h
  · exact sanityCfg5_not_crit h

/-- Affirmative tests for transcendental constants, nerve polyhedron, and hemisphere-edge defs. -/
theorem sanity_pos_constants_nerve_defs :
    0 < catalanG ∧ 0 < v8 ∧ 0 < v3 ∧ 0 < nerveBound catalanG 7 14 ∧
    (hemisphereEdges configE7_21_closest.σ configE7_21_closest.diag
      configE7_21_closest.nerveEdge).card = 26 ∧
    configE7_21_closest.d₁ = 7 ∧
    configE7_21_closest.d₂ = 7 ∧
    NervePolyhedronHyp 0 configE7_21_closest.σ configE7_21_closest.diag
      configE7_21_closest.nerveEdge lobachevskyFn := by
  have hcard26 : (hemisphereEdges configE7_21_closest.σ configE7_21_closest.diag
      configE7_21_closest.nerveEdge).card = 26 := by
    have h := hemisphereEdges_card (by omega) configE7_21_closest.σ configE7_21_closest.planar
      configE7_21_closest.diag configE7_21_closest.nerveEdge
    have hd : nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).1 +
        nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).2 = 14 := by decide +kernel
    omega
  refine ⟨catalanG_pos, ?_, ?_, ?_, hcard26, by decide +kernel, by decide +kernel, ?_⟩
  · linarith [v8_bounds.1]
  · linarith [v3_bounds.1]
  · unfold nerveBound; push_cast; linarith [catalanG_pos]
  · refine ⟨⟨26 * catalanG, fun _ => Real.pi / 4, ?_, ?_, ?_⟩⟩
    · linarith [catalanG_pos]
    · intro _ _; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      simp only [hsub, ← two_mul, lobachevskyFn_pi4, Finset.sum_const, nsmul_eq_mul, hcard26]
      norm_num

/-- Negative tests for transcendental constants and nerve polyhedron definitions. -/
theorem sanity_neg_constants_nerve_defs :
    ¬ (catalanG < 0 ∨ v8 < 0 ∨ v3 < 0 ∨ nerveBound catalanG 7 14 < 0 ∨
       NervePolyhedronHyp (100 * catalanG) configE7_21_closest.σ configE7_21_closest.diag
         configE7_21_closest.nerveEdge lobachevskyFn) := by
  rintro (h | h | h | h | h)
  · linarith [catalanG_pos]
  · linarith [v8_bounds.1]
  · linarith [v3_bounds.1]
  · unfold nerveBound at h; push_cast at h; linarith [catalanG_pos]
  · have hnerve := lem_nerve_bound (by omega) (100 * catalanG) configE7_21_closest.σ
      configE7_21_closest.planar configE7_21_closest.diag configE7_21_closest.nerveEdge 1
      lobachevskyFn lobachevskyFn_deriv lobachevskyFn_pi4 h
    have hd : nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).1 +
        nerveDeg configE7_21_closest.σ configE7_21_closest.diag
        (nerveEdgeEndpoints configE7_21_closest.σ configE7_21_closest.diag
          configE7_21_closest.nerveEdge).2 = 14 := by decide +kernel
    have hvol := hnerve.2.1
    rw [hd] at hvol
    norm_num at hvol
    linarith [catalanG_pos]

/-- Affirmative tests for rotation systems, sorting/cyclic helpers, and `E7.21`/`E8.76` witnesses. -/
theorem sanity_pos_rotation_witness_defs :
    (⟨fun _ => (0, 0), fun _ => []⟩ : RotationSystem 1 1).edges 0 = (0, 0) ∧
    mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] ∧
    mapE7_21.faceSizes = [3, 3, 4, 4] ∧
    mapE7_21.traceFaces.length = 4 ∧
    RotationSystem.traceFaces.go mapE7_21 [] [] [] = [] ∧
    mapE7_21.traceOrbit (0, false) 0 (0, false) [] = [] ∧
    (mapE7_21.sigmaDart (0, false)).1.val < 7 ∧
    (mapE7_21.faceNext (0, false)).1.val < 7 ∧
    mapE7_21.toMultigraph.endpoints 0 = mapE7_21.edges 0 ∧
    mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = true ∧
    mapE8_76.hasSimpleSphereReflection sigmaE8_76 = true ∧
    mapE8_76.hasSimpleSphereReflection badSigmaE8_76 = false ∧
    cyclicNext? [0, 1] (0 : ℕ) = some 1 ∧
    cyclicNext?.go (0 : ℕ) 0 [] = none ∧
    isCyclicShift [0, 1] [1, 0] = true ∧
    insertSortedNat 2 [1, 3] = [1, 2, 3] ∧
    sortNatList [3, 1, 2] = [1, 2, 3] ∧
    labE7_ppppbpp 4 = .bundle ∧
    labE7_bbppppp 0 = .bundle ∧
    labE8_ppppbbpp 4 = .bundle ∧
    sizesE8_76_U 0 = 4 ∧
    sizesE8_76_W 0 = 6 ∧
    cert14E8_76_scaled.length = 14 ∧
    mirrorIntervalE8_76_scaled.1 < mirrorIntervalE8_76_scaled.2 := by
  refine ⟨rfl, witness_E7_21_complete.1, witness_E7_21_complete.2.1, by decide, rfl, rfl,
    by decide, by decide, rfl, witness_E8_76_complete.2.2.2.2.1, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Negative tests for rotation systems, sorting/cyclic helpers, and `E7.21`/`E8.76` witnesses. -/
theorem sanity_neg_rotation_witness_defs :
    ¬ ((⟨fun _ => (0, 0), fun _ => []⟩ : RotationSystem 1 1).rot 0 = [(0, false)] ∨
       mapE7_21.vertexDegrees = [] ∨
       mapE7_21.faceSizes = [] ∨
       mapE7_21.traceFaces.length = 0 ∨
       RotationSystem.traceFaces.go mapE7_21 [] [] [] = [[]] ∨
       mapE7_21.traceOrbit (0, false) 0 (0, false) [] = [(0, false)] ∨
       (mapE7_21.sigmaDart (0, false)).1.val = 99 ∨
       (mapE7_21.faceNext (0, false)).1.val = 99 ∨
       (mapE7_21.toMultigraph.endpoints 0).1.val = 99 ∨
       mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = false ∨
       mapE8_76.hasSimpleSphereReflection badSigmaE8_76 = true ∨
       cyclicNext? [0, 1] (0 : ℕ) = none ∨
       cyclicNext?.go (0 : ℕ) 0 [] = some 0 ∨
       isCyclicShift [0, 1] [0, 2] = true ∨
       insertSortedNat 2 [1, 3] = [] ∨
       sortNatList [3, 1, 2] = [] ∨
       labE7_ppppbpp 4 = .path ∨
       labE7_bbppppp 0 = .path ∨
       labE8_ppppbbpp 4 = .path ∨
       sizesE8_76_U 0 = 0 ∨
       sizesE8_76_W 0 = 0 ∨
       cert14E8_76_scaled.length = 0 ∨
       mirrorIntervalE8_76_scaled.2 < mirrorIntervalE8_76_scaled.1) := by
  decide

/-- Affirmative tests for plane-map orbit, connectivity, tree, and nerve definitions. -/
theorem sanity_pos_planemaps_core_defs :
    oppositeDart ((0 : Fin 1), false) = (0, true) ∧
    (allDarts 1).length = 2 ∧
    dartCode ((0 : Fin 1), true) = 1 ∧
    alphaPerm 1 (0, false) = (0, true) ∧
    facePerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, true) ∧
    orbitMinAux (⇑(1 : Equiv.Perm (Dart 1))) 0 (0, false) 0 = 0 ∧
    orbitLabel (⇑(1 : Equiv.Perm (Dart 1))) (0, false) = 0 ∧
    vertexOf (1 : Equiv.Perm (Dart 1)) (0, false) = 0 ∧
    faceOf (1 : Equiv.Perm (Dart 1)) (0, false) = 0 ∧
    vertexIds (1 : Equiv.Perm (Dart 1)) = [0, 1] ∧
    faceIds (1 : Equiv.Perm (Dart 1)) = [0] ∧
    numVertices (1 : Equiv.Perm (Dart 1)) = 2 ∧
    numFaces (1 : Equiv.Perm (Dart 1)) = 1 ∧
    vertexDegree (1 : Equiv.Perm (Dart 1)) 0 = 1 ∧
    faceLength (1 : Equiv.Perm (Dart 1)) 0 = 2 ∧
    iterN Nat.succ 2 0 = 2 ∧
    dartReachStep (1 : Equiv.Perm (Dart 1)) 1 = 3 ∧
    isDartConnected (1 : Equiv.Perm (Dart 1)) = true ∧
    vertexReachStep (1 : Equiv.Perm (Dart 1)) (fun _ => true) 1 = 3 ∧
    connectsVertices (1 : Equiv.Perm (Dart 1)) (fun _ => true) [0, 1] = true ∧
    isLoopless (1 : Equiv.Perm (Dart 1)) = true ∧
    hasNoCutVertex (1 : Equiv.Perm (Dart 1)) = true ∧
    isPlanarNonsepB (1 : Equiv.Perm (Dart 1)) = true ∧
    (mapTrees (1 : Equiv.Perm (Dart 1))).card = 1 ∧
    faceNode 1 0 = 2 ∧
    diagonalOf (1 : Equiv.Perm (Dart 1)) true 0 = (0, 1) ∧
    (nerveEdges (1 : Equiv.Perm (Dart 1)) (fun _ => true)).length = 3 ∧
    nerveDeg (1 : Equiv.Perm (Dart 1)) (fun _ => true) 0 = 2 ∧
    nerveEdgeEndpoints (1 : Equiv.Perm (Dart 1)) (fun _ => true) (.inr 0) = (0, 1) ∧
    darkTriVerts (1 : Equiv.Perm (Dart 1)) (fun _ => true) (0, false) 0 = .inr 0 ∧
    polyEdgeWhiteFace (1 : Equiv.Perm (Dart 1)) (fun _ => true) ((0, false), 0) = 2 ∧
    memDarkTri (1 : Equiv.Perm (Dart 1)) (fun _ => true) (.inr 0) (0, false) = true ∧
    (hemisphereEdges permBond5 (fun _ => true) (.inl (0, false))).card = 16 ∧
    edgeStateOf (⟨permBond5, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 5) 0 = .del ∧
    strandCode (((0 : Fin 1), false), true) = 1 ∧
    (allStrands 1).length = 4 ∧
    medialCornerInv (1 : Equiv.Perm (Dart 1)) ((0, false), true) = ((0, false), false) ∧
    medialEdgeInv (fun _ : Fin 1 => EdgeState.cross) ((0, false), false) = ((0, true), false) ∧
    medialPerm (1 : Equiv.Perm (Dart 1)) (fun _ => .del) ((0, false), false) = ((0, false), false) ∧
    strandOrbitMinAux (⇑(1 : Equiv.Perm (Dart 1 × Bool))) 0 ((0, false), false) 0 = 0 ∧
    strandOrbitLabel (⇑(1 : Equiv.Perm (Dart 1 × Bool))) ((0, false), false) = 0 ∧
    medialOrbitCount permBond5 (fun _ => .del) = 4 ∧
    linkComponentCount (⟨permBond5, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 5) = 2 ∧
    linkComponentCount (⟨permBond5, fun _ => .bundle, ![3, 2, 2, 2, 2]⟩ : TaitDatum 5) = 1 := by
  decide +kernel

/-- Negative tests for plane-map orbit, connectivity, tree, and nerve definitions. -/
theorem sanity_neg_planemaps_core_defs :
    ¬ (oppositeDart ((0 : Fin 1), false) = (0, false) ∨
       (allDarts 1).length = 0 ∨
       dartCode ((0 : Fin 1), true) = 0 ∨
       alphaPerm 1 (0, false) = (0, false) ∨
       facePerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, false) ∨
       orbitMinAux (⇑(1 : Equiv.Perm (Dart 1))) 0 (0, false) 0 = 1 ∨
       orbitLabel (⇑(1 : Equiv.Perm (Dart 1))) (0, false) = 1 ∨
       vertexOf (1 : Equiv.Perm (Dart 1)) (0, false) = 1 ∨
       faceOf (1 : Equiv.Perm (Dart 1)) (0, false) = 1 ∨
       vertexIds (1 : Equiv.Perm (Dart 1)) = [] ∨
       faceIds (1 : Equiv.Perm (Dart 1)) = [] ∨
       numVertices (1 : Equiv.Perm (Dart 1)) = 0 ∨
       numFaces (1 : Equiv.Perm (Dart 1)) = 0 ∨
       vertexDegree (1 : Equiv.Perm (Dart 1)) 0 = 0 ∨
       faceLength (1 : Equiv.Perm (Dart 1)) 0 = 0 ∨
       iterN Nat.succ 2 0 = 0 ∨
       dartReachStep (1 : Equiv.Perm (Dart 1)) 1 = 0 ∨
       isDartConnected (1 : Equiv.Perm (Dart 1)) = false ∨
       vertexReachStep (1 : Equiv.Perm (Dart 1)) (fun _ => true) 1 = 0 ∨
       connectsVertices (1 : Equiv.Perm (Dart 1)) (fun _ => true) [0, 1] = false ∨
       isLoopless (1 : Equiv.Perm (Dart 1)) = false ∨
       hasNoCutVertex (1 : Equiv.Perm (Dart 1)) = false ∨
       isPlanarNonsepB (1 : Equiv.Perm (Dart 1)) = false ∨
       (mapTrees (1 : Equiv.Perm (Dart 1))).card = 0 ∨
       faceNode 1 0 = 0 ∨
       diagonalOf (1 : Equiv.Perm (Dart 1)) true 0 = (0, 0) ∨
       (nerveEdges (1 : Equiv.Perm (Dart 1)) (fun _ => true)).length = 0 ∨
       nerveDeg (1 : Equiv.Perm (Dart 1)) (fun _ => true) 0 = 0 ∨
       nerveEdgeEndpoints (1 : Equiv.Perm (Dart 1)) (fun _ => true) (.inr 0) = (0, 0) ∨
       darkTriVerts (1 : Equiv.Perm (Dart 1)) (fun _ => true) (0, false) 0 = .inl (0, false) ∨
       polyEdgeWhiteFace (1 : Equiv.Perm (Dart 1)) (fun _ => true) ((0, false), 0) = 0 ∨
       memDarkTri (1 : Equiv.Perm (Dart 1)) (fun _ => true) (.inr 0) (0, false) = false ∨
       (hemisphereEdges permBond5 (fun _ => true) (.inl (0, false))).card = 0 ∨
       edgeStateOf (⟨permBond5, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 5) 0 = .cross ∨
       strandCode (((0 : Fin 1), false), true) = 0 ∨
       (allStrands 1).length = 0 ∨
       medialCornerInv (1 : Equiv.Perm (Dart 1)) ((0, false), true) = ((0, false), true) ∨
       medialEdgeInv (fun _ : Fin 1 => EdgeState.cross) ((0, false), false) = ((0, false), false) ∨
       medialPerm (1 : Equiv.Perm (Dart 1)) (fun _ => .del) ((0, false), false) = ((0, false), true) ∨
       strandOrbitMinAux (⇑(1 : Equiv.Perm (Dart 1 × Bool))) 0 ((0, false), false) 0 = 1 ∨
       strandOrbitLabel (⇑(1 : Equiv.Perm (Dart 1 × Bool))) ((0, false), false) = 1 ∨
       medialOrbitCount permBond5 (fun _ => .del) = 2 ∨
       linkComponentCount (⟨permBond5, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 5) = 1) := by
  decide +kernel

/-- Affirmative tests for Tait-datum symmetries, admissibility helpers, and `t = 7` census tables. -/
theorem sanity_pos_tait_sweep_defs :
    CommutesAlpha (1 : Equiv.Perm (Dart 1)) ∧
    RootedIso ((1 : Equiv.Perm (Dart 1)), (0, false)) (1, (0, false)) ∧
    dualPerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, true) ∧
    mirrorPerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, false) ∧
    classOp 0 (1 : Equiv.Perm (Dart 1)) (0, false) = (0, false) ∧
    TaitDatum.dualLabel .bundle 2 = .path ∧
    canBundle (fun _ : Fin 1 => EdgeLabel.bundle) (fun _ => false) 0 = true ∧
    canPath (fun _ : Fin 1 => EdgeLabel.path) (fun _ => false) 0 = true ∧
    forcedMerge (1 : Equiv.Perm (Dart 1)) (fun _ => .path) = false ∧
    minimumSize (1 : Equiv.Perm (Dart 1)) (fun _ => .path) 0 = 2 ∧
    twistReduced (1 : Equiv.Perm (Dart 1)) (fun _ => .bundle) (fun _ => false) = true ∧
    CompatibleDiag (⟨1, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 1) (fun _ => true) ∧
    witX0.crossings = 23 ∧
    (witX0.relabel 1).crossings = 23 ∧
    witX0.dual.crossings = 23 ∧
    witX0.mirror.crossings = 23 ∧
    Sweep.rep7Tables.length = 18 ∧
    Sweep.snappy7.length = 300 ∧
    Sweep.labList (fun _ : Fin 1 => EdgeLabel.bundle) = [true] ∧
    (Sweep.rootedPNSSetoid 1).r
      (⟨(1, (0, false)), by unfold PlanarNonsep; decide⟩ : Sweep.RootedPNS 1)
      ⟨(1, (0, false)), by unfold PlanarNonsep; decide⟩ ∧
    0 < Sweep.rootedPNSCount 1 := by
  refine ⟨fun _ => rfl, ⟨1, fun _ => rfl, fun _ => rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, fun _ _ => rfl,
    witBase_cross ⟨0, by decide⟩,
    by rw [relabel_preserves_crossings (fun _ => rfl)]; exact witBase_cross ⟨0, by decide⟩,
    witBase_cross ⟨1, by decide⟩,
    witBase_cross ⟨2, by decide⟩,
    by decide +kernel, by decide +kernel, rfl,
    ⟨1, fun _ => rfl, fun _ => rfl, rfl⟩, ?_⟩
  unfold Sweep.rootedPNSCount
  have : Nonempty (Quotient (Sweep.rootedPNSSetoid 1)) :=
    ⟨Quotient.mk (Sweep.rootedPNSSetoid 1) ⟨(1, (0, false)), by unfold PlanarNonsep; decide⟩⟩
  have : Finite (Quotient (Sweep.rootedPNSSetoid 1)) :=
    Finite.of_surjective (Quotient.mk (Sweep.rootedPNSSetoid 1)) Quotient.mk_surjective
  exact Nat.card_pos

/-- Negative tests for Tait-datum symmetries, admissibility helpers, and `t = 7` census tables. -/
theorem sanity_neg_tait_sweep_defs :
    ¬ (CommutesAlpha (Equiv.swap ((0 : Fin 2), false) (1, false)) ∨
       RootedIso ((1 : Equiv.Perm (Dart 2)), (0, false)) (alphaPerm 2, (0, false)) ∨
       dualPerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, false) ∨
       mirrorPerm (1 : Equiv.Perm (Dart 1)) (0, false) = (0, true) ∨
       classOp 0 (1 : Equiv.Perm (Dart 1)) (0, false) = (0, true) ∨
       TaitDatum.dualLabel .bundle 2 = .bundle ∨
       canBundle (fun _ : Fin 1 => EdgeLabel.bundle) (fun _ => false) 0 = false ∨
       canPath (fun _ : Fin 1 => EdgeLabel.path) (fun _ => false) 0 = false ∨
       forcedMerge (1 : Equiv.Perm (Dart 1)) (fun _ => .path) = true ∨
       minimumSize (1 : Equiv.Perm (Dart 1)) (fun _ => .path) 0 = 1 ∨
       twistReduced (1 : Equiv.Perm (Dart 1)) (fun _ => .bundle) (fun _ => false) = false ∨
       CompatibleDiag (⟨1, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 1) (fun _ => false) ∨
       witX0.crossings = 0 ∨
       witX0.tau = 0 ∨
       (witX0.relabel 1).crossings = 0 ∨
       witX0.dual.crossings = 0 ∨
       witX0.mirror.crossings = 0 ∨
       MatchesRepTable 14 (1 : Equiv.Perm (Dart 7)) ∨
       Sweep.rep7Tables.length = 0 ∨
       Sweep.snappy7.length = 0 ∨
       Sweep.labList (fun _ : Fin 1 => EdgeLabel.bundle) = [false] ∨
       (Sweep.rootedPNSSetoid 7).r
         (⟨(Sweep.rep7 14, (0, false)), witBase_planar ⟨0, by decide⟩⟩ : Sweep.RootedPNS 7)
         ⟨(Sweep.rep7 14, (0, true)), witBase_planar ⟨0, by decide⟩⟩ ∨
       Sweep.rootedPNSCount 1 = 0) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · have := h (0, false); simp [oppositeDart, Equiv.swap_apply_def] at this
  · rcases h with ⟨f, _, hσ, _⟩
    have := hσ (0, false)
    simp only [Equiv.Perm.one_apply, alphaPerm_apply] at this
    have hb : (f (0, false)).2 = !(f (0, false)).2 := congrArg Prod.snd this
    cases (f (0, false)).2 <;> simp at hb
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · have := h 0 (by decide); simp at this
  · have h0 : witX0.crossings = 23 := witBase_cross ⟨0, by decide⟩; omega
  · have h0 : witX0.tau = 1845 := witBase_tau ⟨0, by decide⟩; omega
  · rw [relabel_preserves_crossings (fun _ => rfl)] at h
    have h0 : witX0.crossings = 23 := witBase_cross ⟨0, by decide⟩; omega
  · have h0 : witX0.dual.crossings = 23 := witBase_cross ⟨1, by decide⟩; omega
  · have h0 : witX0.mirror.crossings = 23 := witBase_cross ⟨2, by decide⟩; omega
  · have h0 := h (0, false); revert h0; decide +kernel
  · revert h; decide +kernel
  · revert h; decide +kernel
  · revert h; decide
  · exact rootedPNSSetoid_rep14_not_rel h
  · have hpos : 0 < Sweep.rootedPNSCount 1 := by
      unfold Sweep.rootedPNSCount
      have : Nonempty (Quotient (Sweep.rootedPNSSetoid 1)) :=
        ⟨Quotient.mk (Sweep.rootedPNSSetoid 1) ⟨(1, (0, false)), by unfold PlanarNonsep; decide⟩⟩
      have : Finite (Quotient (Sweep.rootedPNSSetoid 1)) :=
        Finite.of_surjective (Quotient.mk (Sweep.rootedPNSSetoid 1)) Quotient.mk_surjective
      exact Nat.card_pos
    omega

/-- Positive sanity checks on the `t = 8` first-stage definitions, `TwistReducedConfig.toTaitDatum`,
`TwistReducedConfig.crossings`, `RowDecidedInExpansion`, and `CriticalCellDecidedByBounds`. -/
theorem sanity_pos_t8_first_stage_defs :
    MatchesRepTable8 0 (Sweep.rep8 0) ∧
    Sweep.rep8Tables.length = 62 ∧
    Sweep.survivorParts8.length = 717 ∧
    Sweep.survivorCellGroups8.length = 96 ∧
    (Sweep.survivorParts8.map (fun p => (Sweep.survivorCellGroups8.getD p.2.2.2 []).length)).sum =
      7092 ∧
    configE7_21_closest.toTaitDatum.tau = configE7_21_closest.tau ∧
    (TutteCountEight → Sweep.rootedPNSCount 8 = 1938) ∧
    (sanityCfg5 : TwistReducedConfig 5).crossings = 10 ∧
    (∃ cfg : TwistReducedConfig 5, RowDecidedInExpansion cfg) ∧
    CriticalCellDecidedByBounds sanityCfg5 (fun _ => 25) := by
  have hd : sanityCfg5.d₁ + sanityCfg5.d₂ = 12 := by
    unfold TwistReducedConfig.d₁ TwistReducedConfig.d₂ sanityCfg5
    decide +kernel
  have hnt : nerveThreshold 5 (sanityCfg5.d₁ + sanityCfg5.d₂) = 106 := by
    rw [hd]
    exact nerveThresholds_t5.2.2.2
  have htrees : sanityCfg5.H.spanningTrees =
      Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5))) :=
    bondGraph_spanningTrees_eq 5
  refine ⟨matchesRepTable8_rep8 (by decide), by decide +kernel, Sweep.survivorParts8_len,
    Sweep.survivorCellGroups8_len, Sweep.survivorParts8_count,
    configE7_21_closest.toTaitDatum_tau, id, ?_, ?_, ?_⟩
  · unfold TwistReducedConfig.crossings sanityCfg5
    decide +kernel
  · let cfg : TwistReducedConfig 5 :=
      { sanityCfg5 with
        sizes := fun _ => 25
        matchesPart := ⟨by simp [sanityCfg5], fun _ _ => by dsimp only; decide⟩ }
    refine ⟨cfg, fun _ => 25, cfg.matchesPart, fun _ => le_rfl, fun _ => Or.inl rfl, Or.inl ?_⟩
    have hd' : cfg.d₁ + cfg.d₂ = 12 := hd
    rw [hd', nerveThresholds_t5.2.2.2]
    have htau25 : weightedTauNat (bondGraph 5).spanningTrees
        (fun _ : Fin 5 => EdgeLabel.bundle) (fun _ => 25) = 125 := by
      rw [bondGraph_spanningTrees_eq]
      unfold weightedTauNat
      rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
      have hterm : ∀ i : Fin 5,
          treeTermNat (fun _ : Fin 5 => EdgeLabel.bundle) (fun _ => 25) {i} = 25 := by
        intro i
        have ha : activeSet (fun _ : Fin 5 => EdgeLabel.bundle) {i} = {i} := by
          ext j; simp [activeSet, isActiveBool]
        simp [treeTermNat, ha]
      simp [hterm]
    change 106 < weightedTauNat (bondGraph 5).spanningTrees
      (fun _ : Fin 5 => EdgeLabel.bundle) (fun _ => 25)
    omega
  · left
    refine ⟨1, fun _ hx => by simp at hx, fun _ _ _ _ hlt => absurd hlt (lt_irrefl _), Or.inl ?_⟩
    rw [hnt]
    have hcard : sanityCfg5.H.spanningTrees.card = 5 := by
      rw [htrees, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
      simp
    have heac : ∀ e : Fin 5, edgeActiveCount sanityCfg5.H.spanningTrees sanityCfg5.lab e = 1 := by
      intro e
      unfold edgeActiveCount
      rw [htrees]
      have hfilt : (Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5)))).filter
          (fun T => e ∈ activeSet (fun _ : Fin 5 => EdgeLabel.bundle) T) = {{e}} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, hmem⟩
          simp [activeSet, isActiveBool] at hmem
          subst hmem; rfl
        · rintro rfl
          exact ⟨⟨e, rfl⟩, by simp [activeSet, isActiveBool]⟩
      change ((Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5)))).filter
          (fun T => e ∈ activeSet (fun _ : Fin 5 => EdgeLabel.bundle) T)).card = 1
      rw [hfilt]; simp
    have hA : boundAReal sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ
        (fun _ => (25 : ℝ)) = 125 := by
      unfold boundAReal
      have hcompl : sanityCfg5.S₁ᶜ = Finset.univ := by simp [sanityCfg5]
      rw [hcompl, hcard]
      simp only [heac, Nat.cast_ofNat, Nat.cast_one]
      have hprod : (∏ _e : Fin 5, (25 : ℝ) ^ ((1 : ℝ) / 5)) = (25 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25)]
        have hexp : ((1 : ℝ) / 5) * ((5 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
      rw [hprod]
      norm_num
    simp only [Nat.cast_ofNat]
    rw [hA]
    norm_num

/-- Negative sanity checks on the `t = 8` first-stage definitions and `TwistReducedConfig.toTaitDatum`. -/
theorem sanity_neg_t8_first_stage_defs :
    ¬ (MatchesRepTable8 0 1 ∨
       Sweep.rep8Tables.length = 0 ∨
       Sweep.survivorParts8.length = 0 ∨
       Sweep.survivorCellGroups8.length = 0 ∨
       configE7_21_closest.toTaitDatum.tau = 0 ∨
       (TutteCountEight ∧ Sweep.rootedPNSCount 8 = 0)) := by
  rintro (h | h | h | h | h | ⟨h1, h2⟩)
  · have h0 := h (0, false); revert h0; decide +kernel
  · revert h; decide +kernel
  · have hlen := Sweep.survivorParts8_len; omega
  · have hlen := Sweep.survivorCellGroups8_len; omega
  · rw [configE7_21_closest.toTaitDatum_tau] at h
    have h1845 : configE7_21_closest.tau = 1845 := by
      unfold TwistReducedConfig.tau configE7_21_closest
      exact witness_E7_21_complete.2.2.2.2.2.1
    omega
  · unfold TutteCountEight at h1; omega

/-- Positive sanity check on `terminalResidual8`: the datum on class representative `0` with every
twist region a bundle of `2` crossings lies in the residual set cut out by its own row, whose label
mask is `255` and whose ones mask is `0`. -/
theorem sanity_pos_terminalResidual8 :
    (⟨Sweep.rep8 0, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 8) ∈
      terminalResidual8 {(0, 255, 0, [2, 2, 2, 2, 2, 2, 2, 2])} := by
  refine ⟨0, by decide, matchesRepTable8_rep8 (by decide), ?_⟩
  rw [Finset.mem_singleton]
  decide

/-- Negative sanity checks on `terminalResidual8`: the empty row set cuts out no datum, and a row
that differs from the row of the datum only in one twist-region size does not admit the datum. -/
theorem sanity_neg_terminalResidual8 :
    ¬ ((∃ X : TaitDatum 8, X ∈ terminalResidual8 ∅) ∨
       (⟨Sweep.rep8 0, fun _ => .bundle, fun _ => 2⟩ : TaitDatum 8) ∈
         terminalResidual8 {(0, 255, 0, [3, 2, 2, 2, 2, 2, 2, 2])}) := by
  rintro (⟨X, i, _, _, h⟩ | ⟨i, _, _, h⟩)
  · exact absurd h (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at h
    have hsize : List.ofFn (fun _ : Fin 8 => 2) = [3, 2, 2, 2, 2, 2, 2, 2] :=
      congrArg (fun r => r.2.2.2) h
    exact absurd hsize (by decide)

end Sanity
end KnotVolume
