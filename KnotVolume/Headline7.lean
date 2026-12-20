/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.MapCensus7
public import KnotVolume.SnapPy7

import KnotVolume.Tactics

/-!
# Conditional Theorem 1 (`T_J = 7`) Helper from Kernel Checks and Atomic External Premises

`thm_tj7_of_checks`: conditional on the diagram-realization, hyperbolic-geometry, global
Tutte-count, and external SnapPy volume-enclosure premises below, combines the kernel checks of
the `t = 7` sweep (`Checks7`, proved by `decide +kernel` in `Sweep7Checks`) to derive
`vol K < 2π log (det K)` for every `K` with 7 twist regions and at least 17 crossings:

* knot diagrams (not in Mathlib): a knot with twist number 7 is realized by a 7-edge Tait datum
  (`h_diagram`); every realizing datum is a nonseparable planar map (`h_planar`), with positive
  twist sizes (`h_size_pos`), single crossings labelled `.bundle` (`h_one_bundle`), twist-reduced
  (`h_twist_reduced`, from which `Admissible` is proved combinatorially in Lean via
  `admissible_of_twistReduced`), crossing number `∑ a_e` (`h_crossings`), determinant `τ`
  (`h_det`), and one medial link component (`h_knot`, from which `Odd (det K)` is proved
  combinatorially in Lean via `odd_tau_iff_linkComponentCount_eq_one`); relabelling darts and the
  other checkerboard graph realize the same knot (`h_relabel`, `h_dual`); the mirrored datum
  realizes the mirror image, which has the same volume, determinant and crossing number
  (`h_mirror`, `h_mirror_vol`, `h_mirror_det`, `h_mirror_cross`);
* volume bounds: Dehn filling (`h_dehn`), the decomposition of the augmented link complement
  into two copies of a right-angled polyhedron (`h_decomp`), the atomic orthoscheme bound
  (`h_ortho`) indexed by the combinatorial incidence set `hemisphereEdges` (interpreted externally
  as edges of the geometric polyhedron), Adams's bigon-chain bound (`h_adams`);
* Tutte's global rooted-map count (`h_tutte : ∀ K X, Realizes K X → rootedPNSCount 7 = 408`):
  although a realized datum `(K, X)` triggers the implication, its conclusion
  `rootedPNSCount 7 = 408` is the global count of all rooted nonseparable planar maps with
  7 edges (not merely maps of realized data), and that global count is what supplies
  exhaustiveness of the 18-class list in `census7_complete` (proved unconditionally as
  `KnotVolume.tutteCountSeven` and discharged in `thm_tj7_unconditional_census`);
* the external hypothesis `h_snappy` that each knot's volume is enclosed by the externally reported
  SnapPy rational upper endpoint on the 300 knot rows left by the sweep (the kernel sweep checks
  only the rational endpoint inequalities `U / 10^6 < 2π log τ`).

The elimination sweep itself is no longer a hypothesis.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

/-- The rows left on class map `i` have even `τ` (they are links) or an externally reported SnapPy
rational upper endpoint `U` with `U / 10^6 < 2π log τ` (geometric enclosure validity is assumed
via `h_snappy` in Theorem 1). -/
noncomputable def leftsOK (i : ℕ) : Bool :=
  (lefts7.getD i []).all fun x => x.2.2.all fun row =>
    decide (tauL (rep7 i) x.1 (rowFun row) % 2 = 0) ||
      snappy7.any fun s => s.1 == i && s.2.1 == x.1 && s.2.2.1 == row &&
        floorCert s.2.2.2 (tauL (rep7 i) x.1 (rowFun row))

/-- The kernel checks of the t = 7 sweep. -/
structure Checks7 : Prop where
  floors : checkFloors bcbFloor7 = true
  sigs : checkSigs nerveTable7 bcbFloor7 7 sig7Tree = true
  reps : ∀ i < 18, checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD i []) (rep7 i) = true
  lefts : ∀ i < 18, leftsOK i = true
  maps : classMapsOK = true
  census : censusOK = true

theorem relabel_sigma {X : TaitDatum 7} {f σ' : Equiv.Perm (Dart 7)}
    (hσ : ∀ d, f (X.σ d) = σ' (f d)) : (X.relabel f).σ = σ' :=
  Equiv.ext fun d => by
    show f (X.σ (f⁻¹ d)) = σ' d
    rw [hσ, perm_apply_inv_self]

/-- Every realized datum is brought, by relabelling, duality and mirror image, to a datum on
one of the 18 class maps, realized by the knot or its mirror image. -/
theorem reduce_to_rep {Knot : Type} (crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot)
    (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ)
    (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
    (h_dual : ∀ K X, Realizes K X → Realizes K X.dual)
    (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
    (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K)
    (h_mirror_det : ∀ K, det (mirrorKnot K) = det K)
    (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
    (h_tutte : ∀ K X, Realizes K X → rootedPNSCount 7 = 408) (hmaps : classMapsOK = true)
    (hok : censusOK = true) (K : Knot) (X : TaitDatum 7) (hX : Realizes K X) :
    ∃ i < 18, ∃ K₂ X₂, Realizes K₂ X₂ ∧ X₂.σ = rep7 i ∧ vol K₂ = vol K ∧ det K₂ = det K ∧
      crossingNumber K₂ = crossingNumber K := by
  obtain ⟨c, hc, f, hf, hσ, -⟩ :=
    census7_complete (h_tutte K X hX) hmaps hok X.σ (h_planar K X hX) (0, false)
  have hbd : c.1 < 18 ∧ c.2.1 < 4 := by
    simp only [censusOK, Bool.and_eq_true, beq_iff_eq] at hok
    have := List.all_eq_true.1 hok.1.2 c hc
    simpa using this
  have hσ1 : (X.relabel f).σ = classOp c.2.1 (rep7 c.1) := relabel_sigma hσ
  have key : ∀ op < 4, ∀ X₁ : TaitDatum 7, Realizes K X₁ → X₁.σ = classOp op (rep7 c.1) →
      ∃ K₂ X₂, Realizes K₂ X₂ ∧ X₂.σ = rep7 c.1 ∧ vol K₂ = vol K ∧ det K₂ = det K ∧
        crossingNumber K₂ = crossingNumber K := by
    intro op hop X₁ hX₁ hσ₁
    interval_cases op
    · exact ⟨K, X₁, hX₁, hσ₁, rfl, rfl, rfl⟩
    · refine ⟨K, X₁.dual, h_dual K X₁ hX₁, ?_, rfl, rfl, rfl⟩
      show dualPerm X₁.σ = _
      rw [hσ₁]
      exact dualPerm_dualPerm _
    · refine ⟨mirrorKnot K, X₁.mirror, h_mirror K X₁ hX₁, ?_, h_mirror_vol K, h_mirror_det K,
        h_mirror_cross K⟩
      show mirrorPerm X₁.σ = _
      rw [hσ₁]
      exact mirrorPerm_mirrorPerm _
    · refine ⟨mirrorKnot K, X₁.mirror.dual, h_dual _ _ (h_mirror K X₁ hX₁), ?_, h_mirror_vol K,
        h_mirror_det K, h_mirror_cross K⟩
      show dualPerm (mirrorPerm X₁.σ) = _
      rw [hσ₁]
      show dualPerm (mirrorPerm (mirrorPerm (dualPerm (rep7 c.1)))) = _
      rw [mirrorPerm_mirrorPerm, dualPerm_dualPerm]
  exact ⟨c.1, hbd.1, key c.2.1 hbd.2 _ (h_relabel K X f hf hX) hσ1⟩

/-- **Conditional Theorem 1 (`thm:tj7`) helper from the kernel checks (`Checks7`)**:
Conditional on the disclosed diagram-realization, hyperbolic-geometry, global Tutte-count
(`h_tutte`, triggered by a realized datum and concluding `rootedPNSCount 7 = 408` for all rooted
nonseparable 7-edge planar maps), and external SnapPy volume-enclosure (`h_snappy`) premises,
derives `vol K < 2π log (det K)` for every `K` with `twistNumber K = 7` and
`17 ≤ crossingNumber K`. -/
theorem thm_tj7_of_checks (hchk : Checks7) {Knot : Type}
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
      vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  intro K ht hc
  obtain ⟨X, hX⟩ := h_diagram K ht
  obtain ⟨i, hi, K₂, X₂, hX₂, hσ₂, hvol, hdet, hcn⟩ :=
    reduce_to_rep crossingNumber det vol Realizes mirrorKnot h_planar h_relabel h_dual h_mirror
      h_mirror_vol h_mirror_det h_mirror_cross h_tutte hchk.maps hchk.census K X hX
  rw [← hvol, ← hdet]
  have hc₂ : 17 ≤ X₂.crossings := by
    rw [← h_crossings K₂ X₂ hX₂, hcn]
    exact hc
  have hdet₂ := h_det K₂ X₂ hX₂
  have hplanar₂ : PlanarNonsep X₂.σ := h_planar K₂ X₂ hX₂
  have hadm₂ : Admissible X₂ :=
    admissible_of_twistReduced (by omega) X₂ hplanar₂
      (h_size_pos K₂ X₂ hX₂) (h_one_bundle K₂ X₂ hX₂) (h_twist_reduced K₂ X₂ hX₂)
  have hnt : ∀ p ∈ nerveTable7, nerveThreshold 7 p.1 = p.2 := by
    rintro ⟨D, B⟩ hp
    exact nerveTable7_sound hp
  have hnt0 : ∀ p ∈ nerveTable7, 0 < p.1 := by decide
  rcases checkRep_sound hnt hnt0 hchk.floors hchk.sigs (hchk.reps i hi) X₂ hσ₂
      hadm₂ hc₂ with hN | hB | hL
  · -- the nerve bound
    obtain ⟨diag, hdiag, uv, huv, _, _, _, h4⟩ := hN
    obtain ⟨vStar, hvStar⟩ := exists_nerveEdgeId_of_mem_nerveEdges X₂.σ diag huv
    have hgeo : NervePolyhedronHyp (vol K₂) X₂.σ diag vStar Λ := by
      obtain ⟨θ, hθ, hP⟩ := h_ortho K₂ X₂ diag hX₂ hdiag vStar
      refine ⟨polyVol K₂ X₂ diag, θ, ?_, hθ, hP⟩
      rw [← h_decomp K₂ X₂ diag hX₂ hdiag]
      exact h_dehn K₂ X₂ diag hX₂ hdiag
    have hnerve := lem_nerve_bound (by omega) (vol K₂) X₂.σ hplanar₂ diag vStar (det K₂) Λ
      hderiv hpi4 hgeo
    rw [hvStar] at hnerve
    exact hnerve.2.2 (by rw [hdet₂]; exact h4)
  · -- Adams's bound
    rw [hdet₂]
    exact (h_adams K₂ X₂ hX₂).trans hB
  · -- a row left for SnapPy
    obtain ⟨x, hx, hxl, hxs⟩ := hL
    have hτ : X₂.tau = tauL (rep7 i) x.1 (rowFun (List.ofFn X₂.size)) := by
      show weightedTauNat (mapTrees X₂.σ) X₂.lab X₂.size = _
      rw [rowFun_ofFn, ← weightedTau_eq, hxl, labOf_labList, ← hσ₂]
    have hl := List.all_eq_true.1 (List.all_eq_true.1 (hchk.lefts i hi) x hx) _ hxs
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, ← hτ] at hl
    rcases hl with hev | ⟨s, hs, hsok⟩
    · exfalso
      have hodd : Odd X₂.tau :=
        (odd_tau_iff_linkComponentCount_eq_one (by omega) X₂ hplanar₂).2 (h_knot K₂ X₂ hX₂)
      rw [Nat.odd_iff] at hodd
      omega
    · obtain ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := hsok
      have hv := h_snappy K₂ X₂ hX₂ s hs (by rw [hs1]; exact hσ₂) (by rw [hs2, hxl])
        hs3.symm
      rw [hdet₂]
      exact lt_of_le_of_lt hv (floorCert_sound hs4)

end Sweep
end KnotVolume
