/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep7Checks
public import KnotVolume.Sweep8Checks
public import KnotVolume.TutteCount

import KnotVolume.Tactics

/-!
# Headline Pure-Kernel Statements for `t = 7` and `t = 8`

Exposes the compared census, elimination-sweep, and conditional knot-inequality theorems with a
compact, transparent definition surface:
* `TutteCountSeven` / `TutteCountEight`: Tutte's global rooted nonseparable planar map counts
  `rootedPNSCount 7 = 408` and `rootedPNSCount 8 = 1938` (proved unconditionally in
  `KnotVolume.TutteCount` and exposed as `tutteCountSeven` and `tutteCountEight`);
* `MatchesRepTable i σ` / `MatchesRepTable8 i σ`: the rotation system `σ` matches the `i`-th
  class-map dart table in `Sweep.rep7Tables` / `Sweep.rep8Tables`;
* `prop_t7_reduction` / `prop_t7_reduction_unconditional`: pure-kernel completeness of the
  18-class census and complete pure-kernel elimination of all twist-reduced 7-edge Tait data
  with `c ≥ 17` down to the 300 recorded rational upper endpoints in `Sweep.snappy7`;
* `prop_t8_first_stage` / `prop_t8_first_stage_unconditional`: pure-kernel completeness of the
  62-class census and grouped first-stage coverage into the 717-part / 7,092-cell survivor table
  (`Sweep.survivorParts8` / `Sweep.survivorCellGroups8`);
* `thm_tj7` / `thm_tj7_unconditional_census`: **conditional** `t = 7` knot-inequality assembly —
  assuming the disclosed diagram-realization and hyperbolic-geometry premises (`h_diagram`..`h_adams`),
  the external SnapPy volume-enclosure premise `h_snappy` on the 300 recorded `Sweep.snappy7`
  entries, and (in `thm_tj7`) `TutteCountSeven` (discharged unconditionally in
  `thm_tj7_unconditional_census` via `tutteCountSeven`), every `K` with `twistNumber K = 7` and
  `17 ≤ crossingNumber K` satisfies `vol K < 2π log (det K)` (the 7-edge census and elimination
  sweep `Sweep.checks7` are discharged in the Lean 4 kernel; the geometric inequality itself
  remains conditional on those disclosed premises).
-/

@[expose] public section

namespace KnotVolume

/-- Tutte's rooted nonseparable planar map count at 7 edges: `R(7) = 2(18)! / (7! · 13!) = 408`. -/
def TutteCountSeven : Prop := Sweep.rootedPNSCount 7 = 408

/-- A 7-edge rotation system `σ` matches the `i`-th class-map dart table of `Sweep.rep7Tables`. -/
def MatchesRepTable (i : ℕ) (σ : Equiv.Perm (Dart 7)) : Prop :=
  ∀ d : Dart 7, dartCode (σ d) = (Sweep.rep7Tables.getD i []).getD (dartCode d) 0

private theorem dartCode_dartOfCode {E : ℕ} (hE : 0 < E) {n : ℕ} (hn : n < 2 * E) :
    dartCode (Sweep.dartOfCode hE n) = n := by
  unfold dartCode Sweep.dartOfCode
  have hdiv : n / 2 < E := by omega
  simp only [Nat.mod_eq_of_lt hdiv]
  by_cases hmod : n % 2 = 1
  · simp only [hmod, decide_true, Bool.toNat_true]
    omega
  · simp only [hmod, decide_false, Bool.toNat_false]
    omega

private theorem rep7Tables_ok :
    (List.range 18).all (fun i => Sweep.tableOK Sweep.seven_pos (Sweep.rep7Tables.getD i [])) =
      true := by
  decide +kernel

private theorem rep7Tables_lt14 :
    (List.range 18).all (fun i => (Sweep.rep7Tables.getD i []).all (· < 14)) = true := by
  decide +kernel

private theorem rep7Tables_len14 :
    (List.range 18).all (fun i => (Sweep.rep7Tables.getD i []).length == 14) = true := by
  decide +kernel

private theorem snappy7_idx_lt18 :
    Sweep.snappy7.all (fun s => decide (s.1 < 18)) = true := by
  decide +kernel

theorem matchesRepTable_rep7 {i : ℕ} (hi : i < 18) : MatchesRepTable i (Sweep.rep7 i) := by
  intro d
  have hok : Sweep.tableOK Sweep.seven_pos (Sweep.rep7Tables.getD i []) = true :=
    List.all_eq_true.1 rep7Tables_ok i (List.mem_range.2 hi)
  have hlt_all : (Sweep.rep7Tables.getD i []).all (· < 14) = true :=
    List.all_eq_true.1 rep7Tables_lt14 i (List.mem_range.2 hi)
  have hlen : (Sweep.rep7Tables.getD i []).length = 14 := by
    have := List.all_eq_true.1 rep7Tables_len14 i (List.mem_range.2 hi)
    simpa using this
  have hd_lt : dartCode d < (Sweep.rep7Tables.getD i []).length := by
    rw [hlen]
    rcases d with ⟨e, b⟩
    unfold dartCode
    cases b <;> simp <;> omega
  have hget_lt : (Sweep.rep7Tables.getD i []).getD (dartCode d) 0 < 2 * 7 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd_lt, Option.getD_some]
    have hmem := List.getElem_mem hd_lt
    have := List.all_eq_true.1 hlt_all _ hmem
    simpa using this
  unfold Sweep.rep7
  simp only [hok, ↓reduceDIte]
  show dartCode (Sweep.tableFun Sweep.seven_pos (Sweep.rep7Tables.getD i []) d) = _
  unfold Sweep.tableFun
  exact dartCode_dartOfCode Sweep.seven_pos hget_lt

theorem matchesRepTable_iff_eq_rep7 {i : ℕ} (hi : i < 18) (σ : Equiv.Perm (Dart 7)) :
    MatchesRepTable i σ ↔ σ = Sweep.rep7 i := by
  constructor
  · intro h
    refine Equiv.ext fun d => ?_
    apply dartCode_injective
    rw [h d, matchesRepTable_rep7 hi d]
  · intro h
    rw [h]
    exact matchesRepTable_rep7 hi

/-- **Proposition 6 (`prop:t7-reduction`, 100% pure-kernel elimination sweep)**:
Given Tutte's rooted map count `TutteCountSeven` (`rootedPNSCount 7 = 408`):
1. Every 7-edge nonseparable planar map `σ` is isomorphic (via a dart permutation commuting with
   `α`, together with duality and mirror reflection) to one of the 18 class maps in
   `Sweep.rep7Tables`;
2. Every twist-reduced 7-edge Tait datum `X` on any of those 18 class maps with positive twist
   sizes, single crossings labelled `.bundle`, and at least 17 crossings is eliminated in the Lean 4
   kernel by the nerve bound (with combinatorial hemisphere-edge incidence set cardinality `6 * 7 - 2 - D`),
   Adams's bigon-chain bound, multi-component link parity (`X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1`),
   or one of the 300 residual knot entries of `Sweep.snappy7` whose externally reported rational
   upper endpoint `s.2.2.2 / 10^6` is strictly below `2π log τ(X)` (numerical endpoint comparison
   only; geometric SnapPy enclosure validity is assumed via `h_snappy` in Theorem 1). -/
theorem prop_t7_reduction (h_tutte : TutteCountSeven) (σ : Equiv.Perm (Dart 7))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 18, ∃ op < 4, ∃ f : Equiv.Perm (Dart 7),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 7), MatchesRepTable i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 18, ∀ X : TaitDatum 7, MatchesRepTable i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 7 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 7,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 7 - 2 - D ∧
          nerveThreshold 7 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      (X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
      ∃ s ∈ Sweep.snappy7,
        s.1 = i ∧ Sweep.labList X.lab = s.2.1 ∧ List.ofFn X.size = s.2.2.1 ∧
        (s.2.2.2 : ℝ) / 1000000 < 2 * Real.pi * Real.log (X.tau : ℝ)) := by
  have hchk := Sweep.checks7
  constructor
  · obtain ⟨c, hc, f, hf, hσ, -⟩ :=
      Sweep.census7_complete h_tutte hchk.maps hchk.census σ h_planar (0, false)
    have hbd : c.1 < 18 ∧ c.2.1 < 4 := by
      have hok := hchk.census
      simp only [Sweep.censusOK, Bool.and_eq_true, beq_iff_eq] at hok
      have := List.all_eq_true.1 hok.1.2 c hc
      simpa using this
    refine ⟨c.1, hbd.1, c.2.1, hbd.2, f, hf, Sweep.rep7 c.1, matchesRepTable_rep7 hbd.1, ?_⟩
    refine Equiv.ext fun d => ?_
    show f (σ (f⁻¹ d)) = classOp c.2.1 (Sweep.rep7 c.1) d
    rw [hσ, Sweep.perm_apply_inv_self]
    rfl
  · intro i hi X hσ hpos h1 htr hcross
    have hσeq : X.σ = Sweep.rep7 i := (matchesRepTable_iff_eq_rep7 hi X.σ).1 hσ
    have hplanarX : PlanarNonsep X.σ := by
      rw [hσeq]
      exact Sweep.census_pns hchk.maps (c := (i, 0, 0)) hi (by simp)
    have hadm : Admissible X :=
      admissible_of_twistReduced (by omega) X hplanarX hpos h1 htr
    have hnt : ∀ p ∈ Sweep.nerveTable7, nerveThreshold 7 p.1 = p.2 := by
      rintro ⟨D, B⟩ hp
      exact Sweep.nerveTable7_sound hp
    have hnt0 : ∀ p ∈ Sweep.nerveTable7, 0 < p.1 := by decide
    rcases Sweep.checkRep_sound hnt hnt0 hchk.floors hchk.sigs (hchk.reps i hi) X hσeq hadm
        hcross with hN | hB | hL
    · obtain ⟨diag, hdiag, uv, huv, _, _, _, h4⟩ := hN
      obtain ⟨vStar, hvStar⟩ := exists_nerveEdgeId_of_mem_nerveEdges X.σ diag huv
      have hcard := hemisphereEdges_card (by omega) X.σ hplanarX diag vStar
      refine Or.inl ⟨diag, hdiag, vStar, hcard, ?_⟩
      rw [hvStar]
      exact h4
    · exact Or.inr (Or.inl hB)
    · obtain ⟨x, hx, hxl, hxs⟩ := hL
      have hτ : X.tau = Sweep.tauL (Sweep.rep7 i) x.1 (Sweep.rowFun (List.ofFn X.size)) := by
        show weightedTauNat (mapTrees X.σ) X.lab X.size = _
        rw [Sweep.rowFun_ofFn, ← Sweep.weightedTau_eq, hxl, Sweep.labOf_labList, ← hσeq]
      have hl := List.all_eq_true.1 (List.all_eq_true.1 (hchk.lefts i hi) x hx) _ hxs
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, ← hτ] at hl
      rcases hl with hev | ⟨s, hs, hsok⟩
      · refine Or.inr (Or.inr (Or.inl ⟨hev, fun h1comp => ?_⟩))
        have hodd : Odd X.tau :=
          (odd_tau_iff_linkComponentCount_eq_one (by omega) X hplanarX).2 h1comp
        rw [Nat.odd_iff] at hodd
        omega
      · obtain ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := hsok
        refine Or.inr (Or.inr (Or.inr ⟨s, hs, hs1, ?_, hs3.symm, Sweep.floorCert_sound hs4⟩))
        rw [hs2, hxl]

/-- **Theorem 1 (`thm:tj7`, conditional assembly with kernel-checked elimination sweep)**:
Conditional on the disclosed diagram-realization premises (`h_diagram`..`h_mirror_cross`),
hyperbolic-geometry premises (`h_dehn`, `h_decomp`, atomic orthoscheme bound `h_ortho` over
`hemisphereEdges`, Adams's bigon-chain bound `h_adams`), Tutte's 7-edge global rooted map count
`TutteCountSeven`, and the external SnapPy volume-enclosure premise `h_snappy` on the 300
recorded entries of `Sweep.snappy7`, every `K` with `twistNumber K = 7` and `17 ≤ crossingNumber K`
satisfies `vol K < 2π log (det K)`. Inside the Lean 4 kernel, `Admissible`, `Odd (det K)`, the
hemisphere-edge incidence count `6 * 7 - 2 - D`, and the entire 7-twist elimination sweep
(`Sweep.checks7`) are proved unconditionally. -/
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
    (h_tutte : TutteCountSeven)
    (h_snappy : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ →
      Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 →
      vol K ≤ (s.2.2.2 : ℝ) / 1000000) :
    ∀ K, twistNumber K = 7 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  refine Sweep.thm_tj7 twistNumber crossingNumber det vol Realizes mirrorKnot augVol polyVol
    Λ hderiv hpi4 h_diagram h_planar h_size_pos h_one_bundle h_twist_reduced h_crossings h_det
    h_knot h_relabel h_dual h_mirror h_mirror_vol h_mirror_det h_mirror_cross h_dehn h_decomp
    h_ortho h_adams (fun _ _ _ => h_tutte) ?_
  intro K X hX s hs hσ hlab hsz
  have hs1 : s.1 < 18 := by
    have := List.all_eq_true.1 snappy7_idx_lt18 s hs
    simpa using this
  exact h_snappy K X hX s hs ((matchesRepTable_iff_eq_rep7 hs1 X.σ).2 hσ) hlab hsz

/-! ### Headline Pure-Kernel Statement for `t = 8` (`prop_t8_first_stage`) -/

/-- Tutte's rooted nonseparable planar map count at 8 edges:
`R(8) = 2(21)! / (8! · 15!) = 1938`. -/
def TutteCountEight : Prop := Sweep.rootedPNSCount 8 = 1938

/-- An 8-edge rotation system `σ` matches the `i`-th class-map dart table of `Sweep.rep8Tables`. -/
def MatchesRepTable8 (i : ℕ) (σ : Equiv.Perm (Dart 8)) : Prop :=
  ∀ d : Dart 8, dartCode (σ d) = (Sweep.rep8Tables.getD i []).getD (dartCode d) 0

private theorem rep8Tables_ok :
    (List.range 62).all (fun i => Sweep.tableOK Sweep.eight_pos (Sweep.rep8Tables.getD i [])) =
      true := by
  decide +kernel

private theorem rep8Tables_lt16 :
    (List.range 62).all (fun i => (Sweep.rep8Tables.getD i []).all (· < 16)) = true := by
  decide +kernel

private theorem rep8Tables_len16 :
    (List.range 62).all (fun i => (Sweep.rep8Tables.getD i []).length == 16) = true := by
  decide +kernel

theorem matchesRepTable8_rep8 {i : ℕ} (hi : i < 62) : MatchesRepTable8 i (Sweep.rep8 i) := by
  intro d
  have hok : Sweep.tableOK Sweep.eight_pos (Sweep.rep8Tables.getD i []) = true :=
    List.all_eq_true.1 rep8Tables_ok i (List.mem_range.2 hi)
  have hlt_all : (Sweep.rep8Tables.getD i []).all (· < 16) = true :=
    List.all_eq_true.1 rep8Tables_lt16 i (List.mem_range.2 hi)
  have hlen : (Sweep.rep8Tables.getD i []).length = 16 := by
    have := List.all_eq_true.1 rep8Tables_len16 i (List.mem_range.2 hi)
    simpa using this
  have hd_lt : dartCode d < (Sweep.rep8Tables.getD i []).length := by
    rw [hlen]
    rcases d with ⟨e, b⟩
    unfold dartCode
    cases b <;> simp <;> omega
  have hget_lt : (Sweep.rep8Tables.getD i []).getD (dartCode d) 0 < 2 * 8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd_lt, Option.getD_some]
    have hmem := List.getElem_mem hd_lt
    have := List.all_eq_true.1 hlt_all _ hmem
    simpa using this
  unfold Sweep.rep8
  simp only [hok, ↓reduceDIte]
  show dartCode (Sweep.tableFun Sweep.eight_pos (Sweep.rep8Tables.getD i []) d) = _
  unfold Sweep.tableFun
  exact dartCode_dartOfCode Sweep.eight_pos hget_lt

theorem matchesRepTable8_iff_eq_rep8 {i : ℕ} (hi : i < 62) (σ : Equiv.Perm (Dart 8)) :
    MatchesRepTable8 i σ ↔ σ = Sweep.rep8 i := by
  constructor
  · intro h
    refine Equiv.ext fun d => ?_
    apply dartCode_injective
    rw [h d, matchesRepTable8_rep8 hi d]
  · intro h
    rw [h]
    exact matchesRepTable8_rep8 hi

/-- **Proposition 7 First Stage (`prop:t8-first-stage`, 100% pure-kernel census + grouped sweep)**:
Given Tutte's rooted map count `TutteCountEight` (`rootedPNSCount 8 = 1938`):
1. Every 8-edge nonseparable planar map `σ` is isomorphic (via a dart permutation commuting with
   `α`, together with duality and mirror reflection) to one of the 62 class maps in
   `Sweep.rep8Tables`;
2. Every twist-reduced 8-edge Tait datum `X` on any of those 62 class maps with positive twist
   sizes, single crossings labelled `.bundle`, and at least 17 crossings is eliminated in the Lean 4
   kernel by the nerve bound (with combinatorial hemisphere-edge incidence set cardinality `6 * 8 - 2 - D`),
   by Adams's bigon-chain bound, or lowers to a critical cell `a₀` whose part `(i, lab, S₁)` and
   free-size multiset appear in the recorded 717-part / 7,092-cell survivor table in
   `Sweep.survivorParts8` and `Sweep.survivorCellGroups8` (a coverage guarantee; 7,092 is the
   table size and an upper bound on undecided cells). -/
theorem prop_t8_first_stage (h_tutte : TutteCountEight) (σ : Equiv.Perm (Dart 8))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 62, ∃ op < 4, ∃ f : Equiv.Perm (Dart 8),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 8), MatchesRepTable8 i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 8,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
          nerveThreshold 8 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      ∃ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ X.size e) ∧
        (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) ∧
        ∃ p ∈ Sweep.survivorParts8,
          p.1 = i ∧
          p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          ∃ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀)) := by
  have hchk := Sweep.checks8
  constructor
  · obtain ⟨c, hc, f, hf, hσ, -⟩ :=
      Sweep.census8_complete h_tutte hchk.maps hchk.census σ h_planar (0, false)
    have hbd : c.1 < 62 ∧ c.2.1 < 4 := by
      have hok := hchk.census
      simp only [Sweep.census8OK, Bool.and_eq_true, beq_iff_eq] at hok
      have := List.all_eq_true.1 hok.1.2 c hc
      simpa using this
    refine ⟨c.1, hbd.1, c.2.1, hbd.2, f, hf, Sweep.rep8 c.1, matchesRepTable8_rep8 hbd.1, ?_⟩
    refine Equiv.ext fun d => ?_
    show f (σ (f⁻¹ d)) = classOp c.2.1 (Sweep.rep8 c.1) d
    rw [hσ, Sweep.perm_apply_inv_self]
    rfl
  · intro i hi X hσ hpos h1 htr hcross
    have hσeq : X.σ = Sweep.rep8 i := (matchesRepTable8_iff_eq_rep8 hi X.σ).1 hσ
    have hplanarX : PlanarNonsep X.σ := by
      rw [hσeq]
      exact Sweep.census8_pns hchk.maps (c := (i, 0, 0)) hi (by simp)
    have hadm : Admissible X :=
      admissible_of_twistReduced (by omega) X hplanarX hpos h1 htr
    have hnt : ∀ p ∈ Sweep.nerveTable8, nerveThreshold 8 p.1 = p.2 := by
      rintro ⟨D, B⟩ hp
      exact Sweep.nerveTable8_sound hp
    have hnt0 : ∀ p ∈ Sweep.nerveTable8, 0 < p.1 := by decide
    rcases Sweep.checkRepFirstStage_sound hnt hnt0 hchk.floors hchk.sigs (hchk.reps i hi) X hσeq
        hadm hcross with hN | hB | hS
    · obtain ⟨diag, hdiag, uv, huv, _, _, _, h4⟩ := hN
      obtain ⟨vStar, hvStar⟩ := exists_nerveEdgeId_of_mem_nerveEdges X.σ diag huv
      have hcard := hemisphereEdges_card (by omega) X.σ hplanarX diag vStar
      refine Or.inl ⟨diag, hdiag, vStar, hcard, ?_⟩
      rw [hvStar]
      exact h4
    · exact Or.inr (Or.inl hB)
    · obtain ⟨a₀, hcrit, hle, hmod, p, hp_mem, hp1, hp2, cell, hcell_mem, hperm⟩ := hS
      have hmem8 : (i, p.1, p.2.1, p.2.2) ∈ Sweep.survivorParts8 := by
        have h := List.all_eq_true.1 (List.all_eq_true.1 hchk.survMem i (List.mem_range.2 hi))
          p hp_mem
        exact List.contains_iff_mem.1 h
      exact Or.inr (Or.inr ⟨a₀, hcrit, hle, hmod, (i, p.1, p.2.1, p.2.2), hmem8, rfl, hp1, hp2,
        cell, hcell_mem, hperm⟩)

/-! ### Unconditional Tutte Counts and Tutte-Free Headline Theorems -/

/-- Pure-kernel proof of Tutte's rooted nonseparable planar map count at 7 edges:
`rootedPNSCount 7 = 408`. -/
theorem tutteCountSeven : TutteCountSeven :=
  Tutte.rootedPNSCount_seven

/-- Pure-kernel proof of Tutte's rooted nonseparable planar map count at 8 edges:
`rootedPNSCount 8 = 1938`. -/
theorem tutteCountEight : TutteCountEight :=
  Tutte.rootedPNSCount_eight

/-- Unconditional Proposition 6 (`prop:t7-reduction`): discharges `TutteCountSeven` inside the
Lean 4 kernel via `tutteCountSeven`. -/
theorem prop_t7_reduction_unconditional (σ : Equiv.Perm (Dart 7))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 18, ∃ op < 4, ∃ f : Equiv.Perm (Dart 7),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 7), MatchesRepTable i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 18, ∀ X : TaitDatum 7, MatchesRepTable i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 7 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 7,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 7 - 2 - D ∧
          nerveThreshold 7 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      (X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
      ∃ s ∈ Sweep.snappy7,
        s.1 = i ∧ Sweep.labList X.lab = s.2.1 ∧ List.ofFn X.size = s.2.2.1 ∧
        (s.2.2.2 : ℝ) / 1000000 < 2 * Real.pi * Real.log (X.tau : ℝ)) :=
  prop_t7_reduction tutteCountSeven σ h_planar

/-- Unconditional Proposition 7 (`prop:t8-first-stage`): discharges `TutteCountEight` inside the
Lean 4 kernel via `tutteCountEight`. -/
theorem prop_t8_first_stage_unconditional (σ : Equiv.Perm (Dart 8))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 62, ∃ op < 4, ∃ f : Equiv.Perm (Dart 8),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 8), MatchesRepTable8 i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 8,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
          nerveThreshold 8 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      ∃ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ X.size e) ∧
        (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) ∧
        ∃ p ∈ Sweep.survivorParts8,
          p.1 = i ∧
          p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          ∃ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀)) :=
  prop_t8_first_stage tutteCountEight σ h_planar

/-- **Conditional Theorem 1 (`thm:tj7`) with unconditional 7-edge rooted-map census**:
Discharges `TutteCountSeven` inside the Lean 4 kernel via `tutteCountSeven`; assuming the
disclosed diagram-realization and hyperbolic-geometry premises (`h_diagram`..`h_adams`) and the
external SnapPy volume-enclosure premise `h_snappy` on the 300 recorded `Sweep.snappy7` entries,
derives `vol K < 2π log (det K)` for every `K` with `twistNumber K = 7` and
`17 ≤ crossingNumber K`. -/
theorem thm_tj7_unconditional_census {Knot : Type}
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
    (h_snappy : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ →
      Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 →
      vol K ≤ (s.2.2.2 : ℝ) / 1000000) :
    ∀ K, twistNumber K = 7 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) :=
  thm_tj7 twistNumber crossingNumber det vol Realizes mirrorKnot augVol polyVol Λ hderiv hpi4
    h_diagram h_planar h_size_pos h_one_bundle h_twist_reduced h_crossings h_det h_knot h_relabel
    h_dual h_mirror h_mirror_vol h_mirror_det h_mirror_cross h_dehn h_decomp h_ortho h_adams
    tutteCountSeven h_snappy

end KnotVolume
