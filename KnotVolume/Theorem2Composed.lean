/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.PaperDraft2
public import KnotVolume.T8Terminal

import KnotVolume.Tactics

/-!
# Theorem 2 composed with the terminal reduction of Proposition 8

`paper_thm2_tj8_unconditional_census` takes the terminal expansion as a premise `h_terminal` over a
free residual set `Residual8`. This module discharges that premise with
`prop_t8_terminal_reduction` and states the remaining external volume premises directly on the
finite row set `R_knot` that Proposition 8 produces (`terminalResidual8`).
-/

@[expose] public section

namespace KnotVolume

open Finset

/-- **Terminal residual predicate cut out by a finite row set**: the 8-edge Tait data `X` on a
recorded class representative `i < 62` whose row `(i, labMask, onesMask, sizes)` lies in `R`, where
`labMask = ∑_{lab e = bundle} 2^e`, `onesMask = ∑_{size e = 1} 2^e` and `sizes = List.ofFn X.size`.
With `R = R_knot` from `prop_t8_terminal_reduction`, this is the residual set on which the external
volume enclosures of `paper_thm2_tj8_composed` are assumed. -/
def terminalResidual8 (R : Finset (ℕ × ℕ × ℕ × List ℕ)) : Set (TaitDatum 8) :=
  {X : TaitDatum 8 | ∃ i < 62, MatchesRepTable8 i X.σ ∧
    (i, (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0),
      (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0), List.ofFn X.size) ∈ R}

/-- **Theorem 2 (`thm:tj8`) composed with Proposition 8 (`prop:t8-terminal`)**: there are finite row
sets `R_all` (`417,798` rows) and `R_knot ⊆ R_all` (`173,628` odd-`τ` rows) satisfying every clause
of `prop_t8_terminal_reduction`, for which the volume--determinant inequality
`vol K < 2π log (det K)` holds for every `K` with `twistNumber K = 8` and `17 ≤ crossingNumber K`,
assuming only the diagram-realization and hyperbolic-geometry premises (`hderiv`..`h_adams`) and
the two external volume premises on `terminalResidual8 R_knot`: the enclosure `hsnappy_enclose`
and the upper-end comparison `hsnappy_bound`. The terminal-expansion premise `h_terminal` and the
free residual set `Residual8` of `paper_thm2_tj8_unconditional_census` are gone. The even-`τ` rows
drop out because `h_knot` makes `τ` odd.

Three things stay outside Lean for the eight-region certificate stage: the geometric validity of
the volume enclosures (`hsnappy_enclose`), the strict numerical comparison of each certified upper
endpoint against `2π log τ` (`hsnappy_bound`, unlike the seven-region table whose 300 recorded
endpoint comparisons are checked inside Lean), and the identification of `R_knot` with the rows of
the archived certificate table (equal cardinality alone does not identify the two sets). -/
theorem paper_thm2_tj8_composed :
    ∃ R_all R_knot : Finset (ℕ × ℕ × ℕ × List ℕ),
      R_all.card = 417798 ∧ R_knot.card = 173628 ∧ R_knot ⊆ R_all ∧
      (∀ r ∈ R_all, ∃ g, (r.1, r.2.1, r.2.2.1, g) ∈ Sweep.survivorParts8 ∧
        r.2.2.2.length = 8 ∧
        ∃ X : TaitDatum 8, MatchesRepTable8 r.1 X.σ ∧
          r.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          r.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          List.ofFn X.size = r.2.2.2 ∧
          (∀ e, 1 ≤ X.size e) ∧ 17 ≤ X.crossings ∧
          (r ∈ R_knot ↔ Odd X.tau)) ∧
      (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
        (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
        17 ≤ X.crossings →
        ∀ a₀ : Fin 8 → ℕ,
          let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
          IsCriticalCell 17 S₁ a₀ → (∀ e, a₀ e ≤ X.size e) →
          (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
          ∀ p ∈ Sweep.survivorParts8,
            p.1 = i →
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) →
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
              ((i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_all ∧
                ((X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
                  (i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_knot))) ∧
      (∀ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
        (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
        (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
        (certVolHi : TaitDatum 8 → ℝ)
        (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
        (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
        (h_diagram : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
        (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ)
        (h_size_pos : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
        (h_one_bundle : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
        (h_twist_reduced : ∀ K X, Realizes K X →
          twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
        (h_crossings : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
        (h_det : ∀ K X, Realizes K X → det K = X.tau)
        (h_knot : ∀ K X, Realizes K X → linkComponentCount X = 1)
        (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
        (h_dual : ∀ K X, Realizes K X → Realizes K X.dual)
        (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
        (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K)
        (h_mirror_det : ∀ K, det (mirrorKnot K) = det K)
        (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
        (h_dehn : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
        (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag → augVol K X diag = 2 * polyVol K X diag)
        (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag → ∀ vStar : NerveEdgeId 8,
          ∃ θ : PolyEdge 8 → ℝ,
            (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
            polyVol K X diag ≤ ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
        (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
        (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ terminalResidual8 R_knot →
          vol K ≤ certVolHi X)
        (hsnappy_bound : ∀ X, X ∈ terminalResidual8 R_knot →
          certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)),
        ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K →
          vol K < 2 * Real.pi * Real.log (det K : ℝ)) := by
  obtain ⟨R_all, R_knot, hcard_all, hcard_knot, hsub, hrows, hred⟩ := prop_t8_terminal_reduction
  refine ⟨R_all, R_knot, hcard_all, hcard_knot, hsub, hrows, hred, ?_⟩
  intro Knot twistNumber crossingNumber det vol Realizes mirrorKnot augVol polyVol Λ certVolHi
    hderiv hpi4 h_diagram h_planar h_size_pos h_one_bundle h_twist_reduced h_crossings h_det h_knot
    h_relabel h_dual h_mirror h_mirror_vol h_mirror_det h_mirror_cross h_dehn h_decomp h_ortho
    h_adams hsnappy_enclose hsnappy_bound
  refine paper_thm2_tj8_unconditional_census twistNumber crossingNumber det vol Realizes mirrorKnot
    augVol polyVol Λ (terminalResidual8 R_knot) certVolHi ?_ hderiv hpi4 h_diagram h_planar
    h_size_pos h_one_bundle h_twist_reduced h_crossings h_det h_knot h_relabel h_dual h_mirror
    h_mirror_vol h_mirror_det h_mirror_cross h_dehn h_decomp h_ortho h_adams hsnappy_enclose
    hsnappy_bound
  intro K X hX i hi hrep a₀ S₁ hcell p hp hpart cell hcellmem hperm
  obtain ⟨hσ, hcross, hodd⟩ := hrep
  obtain ⟨hcrit, hle, hmod⟩ := hcell
  obtain ⟨hp1, hp2, hp3⟩ := hpart
  rcases hred i hi X hσ (h_size_pos K X hX) (h_one_bundle K X hX) (h_twist_reduced K X hX) hcross
      a₀ hcrit hle hmod p hp hp1 hp2 hp3 cell hcellmem hperm with hN | hB | ⟨_, hlink | hR⟩
  · exact Or.inl hN
  · exact Or.inr (Or.inl hB)
  · obtain ⟨m, hm⟩ := hodd
    have heven := hlink.1
    omega
  · refine Or.inr (Or.inr ?_)
    rw [hp2, hp3] at hR
    exact ⟨i, hi, hσ, hR⟩

end KnotVolume
