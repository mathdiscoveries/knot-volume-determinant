/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteAndWitnesses

import KnotVolume.Tactics

/-!
# Legacy Configuration-Level Assembly (`TwistReducedConfig`) & Satisfiability Witness

Retains the earlier `draft1` configuration-level assembly over `AlternatingHyperbolicKnot` and
`TwistReducedConfig` (note `TwistReducedConfig` does not itself enforce `twistReduced = true`;
the compared headline knot theorems live in `KnotVolume/HeadlineSpec.lean` /
`KnotVolume/Headline7.lean` (`thm_tj7`, `thm_tj7_unconditional_census`) and
`KnotVolume/PaperDraft2.lean` (`paper_thm2_tj8_conditional`,
`paper_thm2_tj8_unconditional_census`), and the unconditional rooted-map census counts live in
`KnotVolume/TutteCount.lean` (`tutteCountSeven`, `tutteCountEight`)):

1. `TwistReducedConfig` & `TwistReducedAtlasHyp`: abstract configuration-record hypothesis
   assigning a `TwistReducedConfig t` (connected, loopless, bridgeless `t`-edge plane map `H`
   with `det(K) = τ(H, s, a)` and `∑ a_e = c(K)`).
2. `NervePolyhedronHyp` (from `ConstantsAndNerve.lean`, indexed by the combinatorially defined
   `hemisphereEdges` interpreted externally as polyhedron edges) + `PublishedVolumeBoundsHyp`:
   polyhedral orthoscheme bound and Adams's conservative bigon-chain bound (`bcbUpper`).
3. `EliminationSweepCert`: abstract coverage predicate into a supplied residual set
   `Residual : Set (TwistReducedConfig t)` (either Bounds A/B on a lowered critical cell,
   an upward-expansion decision, or membership in `Residual`; finiteness and knot membership of
   `Residual` are not enforced by `EliminationSweepCert` itself and belong to separate
   certificates where established).
4. `SnapPyEnclosureCert`: supplied upper-bound hypothesis `K.vol ≤ vol_hi < 2π log K.det` on
   configurations in `Residual`.

We also construct an explicit configuration-level witness (`external_hypotheses_nonvacuous`) on
the supplied `E7.21` parameter tuple for any `Λ` with `2 * Λ (π / 4) = catalanG`.
-/

@[expose] public section

namespace KnotVolume

open Finset

/-! ### 1. Knot Record and Atomic External Hypotheses -/

/-- Minimal mathematical invariants of an alternating hyperbolic knot `K`. -/
structure AlternatingHyperbolicKnot where
  twistNumber : ℕ
  crossingNumber : ℕ
  vol : ℝ
  det : ℕ
  det_odd : Odd det

/-- Combinatorial configuration record `(H, σ, lab, S₁, sizes, diag, nerveEdge)` packaging a
2-connected (connected, loopless, bridgeless) multigraph `H` with `t` edges, a nonseparable planar
rotation system `σ` (`H.spanningTrees = mapTrees σ`), a compatible diagonal choice `diag`, and a
distinguished nerve edge `nerveEdge : NerveEdgeId t` (whose endpoint degrees `d₁, d₂` are derived
combinatorially from `(σ, diag, nerveEdge)`). Note that this weaker combinatorial record does NOT
itself enforce the `twistReduced = true` condition (parallel edges could still share incompatible
labels/sizes), so configuration-level models built from `TwistReducedConfig` alone do not establish
twist-reducedness; the compared headline knot theorems (`thm_tj7`, `paper_thm2_tj8_conditional`)
separately enforce `twistReduced = true` via `h_twist_reduced`. -/
structure TwistReducedConfig (t : ℕ) where
  nVerts : ℕ
  nVerts_pos : 0 < nVerts
  H : FinMultigraph nVerts t
  connected : H.ConnectedOn Finset.univ
  loopless : H.IsLoopless
  bridgeless : H.HasNoBridges
  σ : Equiv.Perm (Dart t)
  planar : PlanarNonsep σ
  trees_eq : H.spanningTrees = mapTrees σ
  lab : Fin t → EdgeLabel
  S₁ : Finset (Fin t)
  sizes : Fin t → ℕ
  matchesPart : MatchesPart S₁ sizes
  diag : Fin t → Bool
  compatDiag : ∀ e, e ∉ S₁ → diag e = decide (lab e = .bundle)
  nerveEdge : NerveEdgeId t

/-- Every twist-reduced configuration on a nonseparable planar map has at least `2` twist regions
(`t = 0` violates `PlanarNonsep`, and `t = 1` violates loopless + bridgeless). -/
theorem TwistReducedConfig.two_le {t : ℕ} (cfg : TwistReducedConfig t) : 2 ≤ t := by
  have hpos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    subst h0
    have heul := euler_of_planarNonsep cfg.planar
    have hv : numVertices cfg.σ = 0 := by unfold numVertices vertexIds allDarts; simp
    have hf : numFaces cfg.σ = 0 := by unfold numFaces faceIds allDarts; simp
    omega
  by_contra hlt
  have ht1 : t = 1 := by omega
  subst ht1
  have hne := cfg.loopless 0
  have hconn := cfg.bridgeless 0 (cfg.H.endpoints 0).1 (cfg.H.endpoints 0).2
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [herase] at hconn
  have hEq : ∀ a b, Relation.ReflTransGen (cfg.H.adjOn ∅) a b → a = b := by
    intro a b hr
    induction hr with
    | refl => rfl
    | tail _ hadj _ => rcases hadj with ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
  exact hne (hEq _ _ hconn)

/-- Derived degree of the first endpoint of the chosen nerve edge `cfg.nerveEdge`. -/
def TwistReducedConfig.d₁ {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  nerveDeg cfg.σ cfg.diag (nerveEdgeEndpoints cfg.σ cfg.diag cfg.nerveEdge).1

/-- Derived degree of the second endpoint of the chosen nerve edge `cfg.nerveEdge`. -/
def TwistReducedConfig.d₂ {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  nerveDeg cfg.σ cfg.diag (nerveEdgeEndpoints cfg.σ cfg.diag cfg.nerveEdge).2

/-- Determinant `τ(cfg)` of a twist-reduced configuration. -/
def TwistReducedConfig.tau {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  weightedTauNat cfg.H.spanningTrees cfg.lab cfg.sizes

/-- Total crossing number `c(cfg) = ∑ a_e` of a twist-reduced configuration. -/
def TwistReducedConfig.crossings {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  ∑ e : Fin t, cfg.sizes e

/-- Underlying `TaitDatum` of a twist-reduced configuration. -/
def TwistReducedConfig.toTaitDatum {t : ℕ} (cfg : TwistReducedConfig t) : TaitDatum t :=
  ⟨cfg.σ, cfg.lab, cfg.sizes⟩

/-- The determinant `τ` of `cfg.toTaitDatum` equals `cfg.tau`. -/
theorem TwistReducedConfig.toTaitDatum_tau {t : ℕ} (cfg : TwistReducedConfig t) :
    cfg.toTaitDatum.tau = cfg.tau := by
  unfold TaitDatum.tau TwistReducedConfig.tau toTaitDatum
  rw [cfg.trees_eq]

/-- A single-component twist-reduced knot configuration has odd determinant `τ`. -/
theorem TwistReducedConfig.odd_tau_of_linkComponentCount_eq_one {t : ℕ}
    (cfg : TwistReducedConfig t) (hknot : linkComponentCount cfg.toTaitDatum = 1) :
    Odd cfg.tau := by
  have ht : 0 < t := lt_of_lt_of_le (by omega) cfg.two_le
  rw [← cfg.toTaitDatum_tau]
  exact (odd_tau_iff_linkComponentCount_eq_one ht cfg.toTaitDatum cfg.planar).mpr hknot

/-- **Legacy Configuration-Level Hypothesis 1 (`TwistReducedAtlasHyp`)**:
Asserts that `K` has `K.twistNumber = t`, `17 ≤ K.crossingNumber`, and admits a
`TwistReducedConfig t` record `cfg` on a connected, loopless, bridgeless `t`-edge plane map with
`cfg.crossings = K.crossingNumber` and `K.det = cfg.tau`. (Note `TwistReducedConfig` does not
itself enforce `twistReduced = true`.) -/
structure TwistReducedAtlasHyp (t : ℕ) (K : AlternatingHyperbolicKnot) : Prop where
  ht : K.twistNumber = t
  hc : 17 ≤ K.crossingNumber
  exists_config : ∃ cfg : TwistReducedConfig t,
    cfg.crossings = K.crossingNumber ∧ K.det = cfg.tau

/-- **Legacy Configuration-Level Hypothesis 2 (`PublishedVolumeBoundsHyp`)**:
For `K` paired with a configuration record `cfg : TwistReducedConfig t`, supplies both the
polyhedral orthoscheme bound (`NervePolyhedronHyp`, indexed by the combinatorially defined
`hemisphereEdges` interpreted externally as polyhedron edges) and Adams's conservative
bigon-chain bound (`bcbUpper`). -/
structure PublishedVolumeBoundsHyp (t : ℕ) (Λ : ℝ → ℝ)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t) : Prop where
  nerve_polyhedron : NervePolyhedronHyp K.vol cfg.σ cfg.diag cfg.nerveEdge Λ
  adams_bcb : K.vol < bcbUpper v3 v8 cfg.sizes

/-- **Decision predicate for a lowered critical cell via Lemma 2 (Bound A or Bound B)**:
Either Bound A or Bound B (evaluated at an antivarying permutation of `a₀`'s free multiset, or
directly at `a₀`) exceeds the nerve threshold or Adams BCB at `a₀`. -/
def CriticalCellDecidedByBounds {t : ℕ} (cfg : TwistReducedConfig t) (a₀ : Fin t → ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin t),
      {x | σ x ≠ x} ⊆ ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧
      AntivaryOn (fun e => (edgeActiveCount cfg.H.spanningTrees cfg.lab e : ℝ) /
        (cfg.H.spanningTrees.card : ℝ)) (fun e => (a₀ (σ e) : ℝ))
        ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧
      ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) <
          boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ)) ∨
       bcbUpper v3 v8 a₀ <
          ((2 : ℕ) : ℝ) * Real.pi * Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ
            (fun e => (a₀ (σ e) : ℝ))))) ∨
  ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) <
      boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) ∨
   bcbUpper v3 v8 a₀ <
      ((2 : ℕ) : ℝ) * Real.pi * Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ
        (fun e => (a₀ e : ℝ))))

/-- **Decision predicate for an upward-expanded row `a₁` below `cfg.sizes`**:
`a₁` lies between the lowered critical cell and `cfg.sizes` (only entries `≥ 5` increased from
`a₁` to `cfg.sizes`), and exact `τ(a₁)` clears either the nerve threshold or Adams BCB. -/
def RowDecidedInExpansion {t : ℕ} (cfg : TwistReducedConfig t) : Prop :=
  ∃ a₁ : Fin t → ℕ,
    MatchesPart cfg.S₁ a₁ ∧
    (∀ e, a₁ e ≤ cfg.sizes e) ∧
    (∀ e, a₁ e = cfg.sizes e ∨ (5 ≤ a₁ e ∧ a₁ e < cfg.sizes e)) ∧
    (nerveThreshold t (cfg.d₁ + cfg.d₂) < weightedTauNat cfg.H.spanningTrees cfg.lab a₁ ∨
     bcbUpper v3 v8 a₁ < ((2 : ℕ) : ℝ) * Real.pi * Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₁ : ℝ))

/-- **Legacy Configuration-Level Hypothesis 3 (`EliminationSweepCert`)**:
Coverage predicate into a supplied residual set `Residual : Set (TwistReducedConfig t)`.
For any odd-determinant configuration `cfg` with `cfg.crossings ≥ 17` and any critical cell `a₀`
obtained by lowering `cfg.sizes`, either `a₀` is decided by Bounds A/B, or `cfg` is decided
along upward expansion, or `cfg ∈ Residual`. Note that this definition accepts an arbitrary set
`Residual` and enforces neither finiteness nor odd-determinant / knot membership on all members
of `Residual` (taking `Residual = Set.univ` satisfies the predicate via its last branch);
finiteness, knot membership, and concrete sweep certificates are established separately where
proved (see `prop_t7_reduction_unconditional` and `prop_t8_first_stage_unconditional` in
`KnotVolume/HeadlineSpec.lean`). -/
def EliminationSweepCert (t : ℕ) (Residual : Set (TwistReducedConfig t)) : Prop :=
  ∀ cfg : TwistReducedConfig t,
    17 ≤ cfg.crossings → Odd cfg.tau →
    ∀ a₀ : Fin t → ℕ,
      IsCriticalCell 17 cfg.S₁ a₀ →
      (∀ e, a₀ e ≤ cfg.sizes e) →
      (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
      CriticalCellDecidedByBounds cfg a₀ ∨
      RowDecidedInExpansion cfg ∨
      cfg ∈ Residual

/-- **Legacy Configuration-Level Hypothesis 4 (`SnapPyEnclosureCert`)**:
Supplied upper-bound hypothesis asserting that every `(K, cfg)` with `cfg ∈ Residual` and
`K.det = cfg.tau` admits a real upper bound `vol_hi` satisfying
`K.vol ≤ vol_hi < 2π log K.det` and `vol_hi ≤ maxRatio * (2π log K.det)` (does not certify
geometric SnapPy enclosures inside Lean). -/
def SnapPyEnclosureCert (t : ℕ) (Residual : Set (TwistReducedConfig t)) (maxRatio : ℝ) : Prop :=
  ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t),
    cfg ∈ Residual → K.det = cfg.tau →
    ∃ vol_hi : ℝ, K.vol ≤ vol_hi ∧
      vol_hi < 2 * Real.pi * Real.log (K.det : ℝ) ∧
      vol_hi ≤ maxRatio * (2 * Real.pi * Real.log (K.det : ℝ))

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
  simp only [CriticalCellDecidedByBounds, Nat.cast_ofNat] at hdec
  have hne : cfg.H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := cfg.H.exists_spanningTree cfg.nVerts_pos cfg.connected
    exact ⟨T, (cfg.H.mem_spanningTrees_iff T).mpr hT⟩
  have hnerve := lem_nerve_bound cfg.two_le K.vol cfg.σ cfg.planar cfg.diag cfg.nerveEdge K.det Λ
    hderiv hpi4 hbds.nerve_polyhedron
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
    exact hnerve.2.2 hdet_gt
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
    exact hnerve.2.2 hdet_gt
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
  simp only [RowDecidedInExpansion, Nat.cast_ofNat] at hdec
  have hne : cfg.H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := cfg.H.exists_spanningTree cfg.nVerts_pos cfg.connected
    exact ⟨T, (cfg.H.mem_spanningTrees_iff T).mpr hT⟩
  have hnerve := lem_nerve_bound cfg.two_le K.vol cfg.σ cfg.planar cfg.diag cfg.nerveEdge K.det Λ
    hderiv hpi4 hbds.nerve_polyhedron
  rcases hdec with ⟨a₁, hpart₁, hle₁, hmod₁, hnerve₁ | hbcb₁⟩
  · have hlift := vol_det_lift_from_lowered cfg.H.spanningTrees hne cfg.lab v3 v8
      hpart₁.pos hle₁ hmod₁
    have hdet_gt : nerveThreshold t (cfg.d₁ + cfg.d₂) < K.det := by
      rw [hdet]; exact lt_of_lt_of_le hnerve₁ hlift.1
    exact hnerve.2.2 hdet_gt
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

/-- **Legacy `t = 7` Conditional Assembly (`prop_t7_reduction_conditional`)**: Combines
evaluation of Tutte's factorial expression at 7 (`tutteRooted 7 = 408`), the single nerve
threshold at `D = 14` (`nerveThreshold 7 14 = 1959`), the `E7.21` combinatorial graph checks
(`24` spanning trees and `weightedTauNat ... = 1845`), three arithmetic identities on recorded
sweep tallies (`182358 + 169163 = 351521`, `351521 + 72 = 351593`, `300 + 358 = 658`), and the
conditional reduction to `K.vol < 2π log K.det` for `K.twistNumber = 7, 17 ≤ K.crossingNumber`
under the abstract configuration-level hypotheses. For the unconditional 7-edge rooted-map
cardinality proof `rootedPNSCount 7 = 408`, see `tutteCountSeven` (`KnotVolume/TutteCount.lean`);
for the full `t = 7` census and elimination sweep, see `prop_t7_reduction_unconditional`
(`KnotVolume/HeadlineSpec.lean`); and for the full nerve threshold range `B_7(10..16)` with its
integer-distance margin `> 0.1389` and the recorded `E7.21` numerical ratio arithmetic, see
`paper_prop3_kernel_checks` (`KnotVolume/PaperDraft2.lean`). -/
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

/-- **Legacy `t = 7` Configuration-Level Conditional Theorem (`thm_tj7_conditional`)**:
Derives `K.vol < 2π log K.det` for `K.twistNumber = 7, 17 ≤ K.crossingNumber` from the abstract
configuration-level hypotheses (`TwistReducedAtlasHyp 7`, `PublishedVolumeBoundsHyp 7`,
`EliminationSweepCert 7 Residual7`, and `SnapPyEnclosureCert 7 Residual7`). For the compared
headline theorem with pure-kernel 7-edge census and elimination sweep on primitive `TaitDatum 7`,
see `thm_tj7_unconditional_census` (`KnotVolume/HeadlineSpec.lean`). -/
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

/-- **Legacy `t = 8` Conditional Assembly (`prop_t8_reduction_conditional`)**: Combines
evaluation of Tutte's factorial expression at 8 (`tutteRooted 8 = 1,938`), the single nerve
threshold at `D = 15` (`nerveThreshold 8 15 = 8,420`), the `E8.76` combinatorial map checks
(`35` spanning trees, sphere reflection `σ`, and `τ = 8,393`), arithmetic on the externally
reported sweep tallies (`1,666,548 + 3,194,188 = 4,860,736`, `4,860,736 + 7,092 = 4,867,828`,
and `173,628 + 244,170 = 417,798`), and the conditional reduction to `K.vol < 2π log K.det` for
`K.twistNumber = 8, 17 ≤ K.crossingNumber` under the abstract configuration-level hypotheses.
For the unconditional 8-edge rooted-map cardinality proof `rootedPNSCount 8 = 1938`, see
`tutteCountEight` (`KnotVolume/TutteCount.lean`); for the full `t = 8` census and first-stage
grouped sweep, see `prop_t8_first_stage_unconditional` (`KnotVolume/HeadlineSpec.lean`); and for
the full nerve threshold range `B_8(10..17)` with its margin, numerical overlap of the 14
supplied `E8.76` intervals, and arithmetic on the supplied `E8.143` numerals (establishing
neither geometric enclosure validity nor extremality), see `paper_prop3_kernel_checks`
(`KnotVolume/PaperDraft2.lean`). -/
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

/-- **Legacy `t = 8` Configuration-Level Conditional Theorem (`thm_tj8_conditional`)**:
Derives `K.vol < 2π log K.det` for `K.twistNumber = 8, 17 ≤ K.crossingNumber` from the abstract
configuration-level hypotheses (`TwistReducedAtlasHyp 8`, `PublishedVolumeBoundsHyp 8`,
`EliminationSweepCert 8 Residual8`, and `SnapPyEnclosureCert 8 Residual8`). For the compared
headline theorem composing the pure-kernel 8-edge census and first-stage grouped sweep on
primitive `TaitDatum 8`, see `paper_thm2_tj8_unconditional_census`
(`KnotVolume/PaperDraft2.lean`). -/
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

/-! ### 4. Plane-Map Witness Permutations & Hypothesis-Satisfiability Witness -/

/-- Build a computable dart permutation `Equiv.Perm (Dart E)` from explicit forward and inverse
code tables on `Fin (2 * E)`. -/
def dartPermOfTables {E : ℕ} (_hE : 0 < E) (fwd inv : Fin (2 * E) → Fin (2 * E))
    (hl : ∀ i, inv (fwd i) = i) (hr : ∀ i, fwd (inv i) = i) : Equiv.Perm (Dart E) :=
  let toFin : Dart E → Fin (2 * E) := fun d => ⟨dartCode d, dartCode_lt_two_mul d⟩
  let ofFin : Fin (2 * E) → Dart E := fun k =>
    (⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, k.val % 2 == 1)
  have hof_to : ∀ d : Dart E, ofFin (toFin d) = d := by
    rintro ⟨e, b⟩
    cases b
    · apply Prod.ext
      · apply Fin.ext; dsimp only [toFin, ofFin, dartCode, Bool.toNat_false]; omega
      · simp [toFin, ofFin, dartCode]
    · apply Prod.ext
      · apply Fin.ext; dsimp only [toFin, ofFin, dartCode, Bool.toNat_true]; omega
      · simp [toFin, ofFin, dartCode]
  have hto_of : ∀ k : Fin (2 * E), toFin (ofFin k) = k := by
    intro k
    apply Fin.ext
    dsimp only [toFin, ofFin, dartCode]
    by_cases hmod : k.val % 2 = 1
    · simp only [hmod, beq_self_eq_true, Bool.toNat_true]; omega
    · have h0 : (k.val % 2 == 1) = false := by
        rw [beq_eq_false_iff_ne]; exact hmod
      simp only [h0, Bool.toNat_false]; omega
  { toFun := fun d => ofFin (fwd (toFin d))
    invFun := fun d => ofFin (inv (toFin d))
    left_inv := fun d => by simp [hto_of, hl, hof_to]
    right_inv := fun d => by simp [hto_of, hr, hof_to] }

/-- If `vmap : Fin n → ℕ` is a bijection onto `vertexIds σ` preserving the edge endpoints of
`H : FinMultigraph n m`, then `H.spanningTrees = mapTrees σ`. -/
theorem spanningTrees_eq_mapTrees_of_iso {n m : ℕ} (H : FinMultigraph n m)
    (σ : Equiv.Perm (Dart m)) (vmap : Fin n → ℕ)
    (hinj : Function.Injective vmap)
    (hmem : ∀ v : Fin n, vmap v ∈ vertexIds σ)
    (hsurj : ∀ u ∈ vertexIds σ, ∃ v : Fin n, vmap v = u)
    (hnum : numVertices σ = n)
    (hvs : ∀ u ∈ vertexIds σ, u < 2 * m)
    (hend : ∀ e : Fin m,
      (vmap (H.endpoints e).1 = vertexOf σ (e, false) ∧
        vmap (H.endpoints e).2 = vertexOf σ (e, true)) ∨
      (vmap (H.endpoints e).1 = vertexOf σ (e, true) ∧
        vmap (H.endpoints e).2 = vertexOf σ (e, false))) :
    H.spanningTrees = mapTrees σ := by
  ext T
  rw [H.mem_spanningTrees_iff]
  unfold FinMultigraph.IsSpanningTree mapTrees
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hnum, connectsVertices_iff_rt σ _ (vertexIds σ) hvs]
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun u hu v hv => ?_⟩
    obtain ⟨u', rfl⟩ := hsurj u hu
    obtain ⟨v', rfl⟩ := hsurj v hv
    have hrt := hconn u' v'
    suffices ∀ a b : Fin n, Relation.ReflTransGen (H.adjOn T) a b →
        Relation.ReflTransGen (MapVAdj σ (fun e => decide (e ∈ T))) (vmap a) (vmap b) from
      this u' v' hrt
    intro a b hab
    induction hab with
    | refl => exact .refl
    | @tail b c _ hadj ih =>
      refine ih.tail ?_
      rcases hadj with ⟨e, heT, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
      · refine ⟨e, decide_eq_true heT, ?_⟩
        rcases hend e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hb ▸ h1, hc ▸ h2⟩
        · exact Or.inr ⟨hb ▸ h1, hc ▸ h2⟩
      · refine ⟨e, decide_eq_true heT, ?_⟩
        rcases hend e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hc ▸ h2, hb ▸ h1⟩
        · exact Or.inl ⟨hc ▸ h2, hb ▸ h1⟩
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun u' v' => ?_⟩
    have hrt := hconn (vmap u') (hmem u') (vmap v') (hmem v')
    suffices ∀ x y, Relation.ReflTransGen (MapVAdj σ (fun e => decide (e ∈ T))) x y →
        ∀ a b : Fin n, vmap a = x → vmap b = y → Relation.ReflTransGen (H.adjOn T) a b from
      this (vmap u') (vmap v') hrt u' v' rfl rfl
    intro x y hxy
    induction hxy with
    | refl => intro a b ha hb; rw [hinj (ha.trans hb.symm)]
    | @tail y z _ hadj ih =>
      intro a c ha hc
      rcases hadj with ⟨e, heT, ⟨hy, hz⟩ | ⟨hy, hz⟩⟩
      · have heT' : e ∈ T := of_decide_eq_true heT
        rcases hend e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hb : vmap (H.endpoints e).1 = y := h1.trans hy.symm
          have hceq : c = (H.endpoints e).2 := hinj (hc.trans (hz.trans h2.symm))
          rw [hceq]
          exact (ih a (H.endpoints e).1 ha hb).tail ⟨e, heT', Or.inl ⟨rfl, rfl⟩⟩
        · have hb : vmap (H.endpoints e).2 = y := h2.trans hy.symm
          have hceq : c = (H.endpoints e).1 := hinj (hc.trans (hz.trans h1.symm))
          rw [hceq]
          exact (ih a (H.endpoints e).2 ha hb).tail ⟨e, heT', Or.inr ⟨rfl, rfl⟩⟩
      · have heT' : e ∈ T := of_decide_eq_true heT
        rcases hend e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hb : vmap (H.endpoints e).2 = y := h2.trans hy.symm
          have hceq : c = (H.endpoints e).1 := hinj (hc.trans (hz.trans h1.symm))
          rw [hceq]
          exact (ih a (H.endpoints e).2 ha hb).tail ⟨e, heT', Or.inr ⟨rfl, rfl⟩⟩
        · have hb : vmap (H.endpoints e).1 = y := h1.trans hy.symm
          have hceq : c = (H.endpoints e).2 := hinj (hc.trans (hz.trans h2.symm))
          rw [hceq]
          exact (ih a (H.endpoints e).1 ha hb).tail ⟨e, heT', Or.inl ⟨rfl, rfl⟩⟩

/-- Exact planar rotation system `Equiv.Perm (Dart 7)` for residual map `E7.21`. -/
def permE7_21 : Equiv.Perm (Dart 7) :=
  dartPermOfTables (by omega)
    ![2, 8, 10, 12, 7, 3, 13, 11, 1, 6, 0, 4, 5, 9]
    ![10, 8, 0, 5, 11, 12, 9, 4, 1, 13, 2, 7, 3, 6]
    (by decide) (by decide)

/-- Exact planar rotation system `Equiv.Perm (Dart 8)` for residual map `E8.76`. -/
def permE8_76 : Equiv.Perm (Dart 8) :=
  dartPermOfTables (by omega)
    ![2, 10, 12, 14, 7, 3, 9, 13, 15, 6, 1, 8, 0, 4, 5, 11]
    ![12, 10, 0, 5, 13, 14, 9, 4, 11, 6, 1, 15, 2, 7, 3, 8]
    (by decide) (by decide)

/-- Explicit concrete `TwistReducedConfig 7` corresponding to the externally reported closest
`t = 7` residual knot on map `E7.21` (`ppppbpp`, sizes `(3,3,3,4,3,3,4)`, `c = 23`, `τ = 1,845`,
nerve edge `.inr 0` with derived endpoint degrees `d₁ = 7, d₂ = 7, D = 14`; extremality is
externally reported, not proved in Lean). -/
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
  σ := permE7_21
  planar := by unfold PlanarNonsep; decide +kernel
  trees_eq := spanningTrees_eq_mapTrees_of_iso mapE7_21.toMultigraph permE7_21 ![0, 3, 4, 6, 1]
    (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  lab := labE7_ppppbpp
  S₁ := ∅
  sizes := ![3, 3, 3, 4, 3, 3, 4]
  matchesPart := ⟨by simp, by intro e _; fin_cases e <;> decide⟩
  diag := fun e => decide (labE7_ppppbpp e = .bundle)
  compatDiag := fun _ _ => rfl
  nerveEdge := .inr 0

/-- **Configuration-level hypothesis witness (`external_hypotheses_nonvacuous`)**: The concrete
`E7.21` parameter tuple (`c = 23`, `τ = 1845`, supplied numeral `vol = 28.032822531009273`,
corresponding to the externally reported closest `t = 7` residual knot) satisfies
`TwistReducedAtlasHyp 7 K`, `PublishedVolumeBoundsHyp 7 Λ K configE7_21_closest`, and
`K.vol < 2π log K.det` for any `Λ : ℝ → ℝ` with `2 * Λ (π / 4) = catalanG` (abstract
satisfiability of those configuration-level structures only; does not supply `HasDerivAt Λ`,
geometric enclosure certification, or extremality; see `KnotVolume/RelabelInv.lean` for
`lobachevskyFn` and `KnotVolume/Sanity.lean` for witnesses of the compared headline theorems). -/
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
  have hnerve : NervePolyhedronHyp ((28032822531009273 : ℝ) / 1000000000000000)
      configE7_21_closest.σ configE7_21_closest.diag configE7_21_closest.nerveEdge Λ := {
    exists_polyhedron := ⟨26 * catalanG, fun _ => Real.pi / 4, by linarith,
      fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by
        have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
        simp only [hsub, ← two_mul, hpi4, Finset.sum_const, nsmul_eq_mul, hcard26]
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
