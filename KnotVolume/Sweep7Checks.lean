/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7
public import KnotVolume.Sweep7Sigs0
public import KnotVolume.Sweep7Sigs1
public import KnotVolume.Sweep7Sigs2
public import KnotVolume.Sweep7Sigs3
public import KnotVolume.Sweep7Reps0
public import KnotVolume.Sweep7Reps1
public import KnotVolume.Sweep7Reps2
public import KnotVolume.Sweep7Reps3
public import KnotVolume.Sweep7Reps4
public import KnotVolume.Sweep7Reps5
public import KnotVolume.Sweep7Reps6
public import KnotVolume.Sweep7Reps7
public import KnotVolume.Sweep7Reps8
public import KnotVolume.Sweep7Reps9

import KnotVolume.Tactics

/-!
# The kernel checks of the t = 7 sweep

Every check of `Checks7`, proved by `decide +kernel`: the BCB floor certificates, the
signatures and their critical cells (assembled from the 32 balanced depth-5 subtrees in
`Sweep7Sigs0`–`Sweep7Sigs3`), the sweep on each of the 18 class maps (`Sweep7Reps0`–`Sweep7Reps9`),
the rows left on each class map (even `τ` or a SnapPy bound below `2π log τ`), the class maps'
planarity and nonseparability, and the census's heap codes.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_floors : checkFloors bcbFloor7 = true := by decide +kernel

theorem checks7_sigs : checkSigs nerveTable7 bcbFloor7 7 sig7Tree = true := by
  refine NTree.all_of_depth 5 sig7Tree checks7_sigs_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks7_sig_00000
  · exact checks7_sig_00001
  · exact checks7_sig_00010
  · exact checks7_sig_00011
  · exact checks7_sig_00100
  · exact checks7_sig_00101
  · exact checks7_sig_00110
  · exact checks7_sig_00111
  · exact checks7_sig_01000
  · exact checks7_sig_01001
  · exact checks7_sig_01010
  · exact checks7_sig_01011
  · exact checks7_sig_01100
  · exact checks7_sig_01101
  · exact checks7_sig_01110
  · exact checks7_sig_01111
  · exact checks7_sig_10000
  · exact checks7_sig_10001
  · exact checks7_sig_10010
  · exact checks7_sig_10011
  · exact checks7_sig_10100
  · exact checks7_sig_10101
  · exact checks7_sig_10110
  · exact checks7_sig_10111
  · exact checks7_sig_11000
  · exact checks7_sig_11001
  · exact checks7_sig_11010
  · exact checks7_sig_11011
  · exact checks7_sig_11100
  · exact checks7_sig_11101
  · exact checks7_sig_11110
  · exact checks7_sig_11111

theorem checks7_rep14 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 14 []) (rep7 14) = true :=
  checkRep_of_bits2 _ _ _ _ _ checks7_rep14_00 checks7_rep14_01 checks7_rep14_10 checks7_rep14_11

theorem checks7_lefts : (List.range 18).all leftsOK = true := by decide +kernel

theorem checks7_maps : classMapsOK = true := by decide +kernel

theorem checks7_census : censusOK = true := by decide +kernel

/-- All the kernel checks of the t = 7 sweep. -/
theorem checks7 : Checks7 where
  floors := checks7_floors
  sigs := checks7_sigs
  reps := by
    intro i hi
    interval_cases i
    · exact checks7_rep0
    · exact checks7_rep1
    · exact checks7_rep2
    · exact checks7_rep3
    · exact checks7_rep4
    · exact checks7_rep5
    · exact checks7_rep6
    · exact checks7_rep7
    · exact checks7_rep8
    · exact checks7_rep9
    · exact checks7_rep10
    · exact checks7_rep11
    · exact checks7_rep12
    · exact checks7_rep13
    · exact checks7_rep14
    · exact checks7_rep15
    · exact checks7_rep16
    · exact checks7_rep17
  lefts := fun i hi => List.all_eq_true.1 checks7_lefts i (List.mem_range.2 hi)
  maps := checks7_maps
  census := checks7_census

/-- **Theorem 1 (`thm:tj7`).** Every alternating hyperbolic knot with 7 twist regions and at
least 17 crossings satisfies `vol(K) < 2π log det(K)`, given the atomic external hypotheses
(knot diagrams, published volume bounds, Tutte's census count, SnapPy's verified volumes). The
elimination sweep is checked by the kernel (`checks7`). -/
theorem thm_tj7 {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot)
    (augVol polyVol : Knot → TaitDatum 7 → (Fin 7 → Bool) → ℝ) (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (h_diagram : ∀ K, twistNumber K = 7 → ∃ X, Realizes K X)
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
    (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
      augVol K X diag = 2 * polyVol K X diag)
    (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
      ∀ vStar : NerveEdgeId 7,
        ∃ θ : PolyEdge 7 → ℝ,
          (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
          polyVol K X diag ≤
            ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
    (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
    (h_tutte : ∀ K X, Realizes K X → rootedPNSCount 7 = 408)
    (h_snappy : ∀ K X, Realizes K X → ∀ s ∈ snappy7, X.σ = rep7 s.1 →
      labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 → vol K ≤ (s.2.2.2 : ℝ) / 1000000) :
    ∀ K, twistNumber K = 7 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) :=
  thm_tj7_of_checks checks7 twistNumber crossingNumber det vol Realizes mirrorKnot augVol polyVol
    Λ hderiv hpi4 h_diagram h_planar h_size_pos h_one_bundle h_twist_reduced h_crossings h_det
    h_knot h_relabel h_dual h_mirror h_mirror_vol h_mirror_det h_mirror_cross h_dehn h_decomp
    h_ortho h_adams h_tutte h_snappy

end Sweep
end KnotVolume
