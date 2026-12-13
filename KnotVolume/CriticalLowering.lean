/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TauBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice

import Mathlib.Tactic

/-!
# Main Lemma 3 (`lem:critical-lowering`): Monotonicity, Critical-Cell Lowering, and Finite Termination

Unconditional pure-kernel Lean 4 formalization (ZERO external axioms) of Lemma 3 of the
manuscript:

1. **Multi-affinity and strict coordinate monotonicity of `τ(a)`** (`weightedTauNat_update_eq`,
   `weightedTauNat_update_succ_ge`, `weightedTauNat_add_diff_le`), specialized directly to every
   connected, loopless, bridgeless multigraph via `FinMultigraph.exists_tree_active`.
2. **Saturation of Adams's BCB for twist sizes `≥ 5`** (`bcbUpper_update_ge_five`,
   `bcbUpper_eq_of_ge_five_mod`) and invariance of the nerve bound on a fixed part `(H, s, S₁)`.
3. **Critical-cell lowering (`critical_cell_lowering`)**: Every configuration matching a part
   `(H, s, S₁)` with `∑ a_e ≥ c_min` (in particular `c_min = 17`) lowers by decrementing
   coordinates `≥ 6` to a critical cell `a₀` (either all free entries `≤ 5` with `∑ a₀ ≥ c_min`,
   or `∑ a₀ = c_min`), without increasing `τ`, changing the nerve bound, or decreasing Adams BCB.
4. **Finite termination of upward expansion (`upward_expansion_bound`, `upward_expansion_finite`)**:
   Every upward branch from an undecided configuration crosses any real threshold `B` in at most
   `⌈exp(B / (2π))⌉ + 1` crossing increments, so only finitely many configurations above `a₀`
   remain undecided.
-/

@[expose] public section

namespace KnotVolume

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### 1. Multi-Affinity and Strict Monotonicity of `τ(a)` -/

/-- Coefficient of `a_e` in the multi-affine expansion of `τ(a)` along coordinate `e`. -/
def coeffActiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ :=
  ∑ T ∈ trees.filter (fun T => e ∈ activeSet s T), ∏ e' ∈ (activeSet s T).erase e, a e'

/-- Constant term (independent of `a_e`) in the multi-affine expansion of `τ(a)` along `e`. -/
def coeffInactiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ :=
  ∑ T ∈ trees.filter (fun T => e ∉ activeSet s T), ∏ e' ∈ activeSet s T, a e'

/-- **Multi-affinity of `τ(a)`**: Updating coordinate `e` to `x` evaluates an exact affine
linear function `coeffActiveNat * x + coeffInactiveNat`. -/
theorem weightedTauNat_update_eq (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E) (x : ℕ) :
    weightedTauNat trees s (Function.update a e x) =
    coeffActiveNat trees s a e * x + coeffInactiveNat trees s a e := by
  unfold weightedTauNat coeffActiveNat coeffInactiveNat
  rw [← Finset.sum_filter_add_sum_filter_not trees (fun T => e ∈ activeSet s T)]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have he : e ∈ activeSet s T := (mem_filter.mp hT).2
    unfold treeTermNat
    rw [← Finset.mul_prod_erase (activeSet s T) (Function.update a e x) he,
      Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun e' he' => ?_
    exact Function.update_of_ne (mem_erase.mp he').1 x a
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hne : e ∉ activeSet s T := (mem_filter.mp hT).2
    unfold treeTermNat
    refine Finset.prod_congr rfl fun e' he' => ?_
    have hne' : e' ≠ e := fun heq => hne (heq ▸ he')
    exact Function.update_of_ne hne' x a

/-- Whenever edge `e` is active in at least one tree and all weights are `≥ 1`, the linear
coefficient of `a_e` in `τ(a)` is at least `1`. -/
theorem coeffActiveNat_pos (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E)
    (hact : ∃ T ∈ trees, e ∈ activeSet s T)
    (ha_pos : ∀ e', 1 ≤ a e') :
    1 ≤ coeffActiveNat trees s a e := by
  rcases hact with ⟨T₀, hT₀, heT₀⟩
  unfold coeffActiveNat
  have hmem : T₀ ∈ trees.filter (fun T => e ∈ activeSet s T) := mem_filter.mpr ⟨hT₀, heT₀⟩
  have hterm : 1 ≤ ∏ e' ∈ (activeSet s T₀).erase e, a e' :=
    Finset.one_le_prod fun e' _ => ha_pos e'
  exact hterm.trans (Finset.single_le_sum (f := fun T => ∏ e' ∈ (activeSet s T).erase e, a e')
    (fun _ _ => Nat.zero_le _) hmem)

/-- Incrementing coordinate `e` by `1` increases `τ(a)` by at least `1`. -/
theorem weightedTauNat_update_succ_ge (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E)
    (hact : ∃ T ∈ trees, e ∈ activeSet s T)
    (ha_pos : ∀ e', 1 ≤ a e') :
    weightedTauNat trees s a + 1 ≤ weightedTauNat trees s (Function.update a e (a e + 1)) := by
  have h0 := weightedTauNat_update_eq trees s a e (a e)
  rw [Function.update_eq_self] at h0
  have h1 := weightedTauNat_update_eq trees s a e (a e + 1)
  have hc := coeffActiveNat_pos trees s a e hact ha_pos
  rw [h0, h1, mul_add, mul_one]
  omega

/-- Coordinate-wise weak monotonicity of `τ(a)`. -/
theorem weightedTauNat_mono (trees : Finset (Finset E)) (s : E → EdgeLabel)
    {a b : E → ℕ} (hle : ∀ e, a e ≤ b e) :
    weightedTauNat trees s a ≤ weightedTauNat trees s b := by
  unfold weightedTauNat treeTermNat
  exact Finset.sum_le_sum fun T _ => Finset.prod_le_prod fun e _ => hle e

/-- Quantitative linear growth of `τ(a)` under coordinate-wise increase: if every edge is
active in at least one spanning tree and `1 ≤ a ≤ b`, then `τ(b) ≥ τ(a) + ∑_e (b_e - a_e)`. -/
theorem weightedTauNat_add_diff_le (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    {a b : E → ℕ} (ha_pos : ∀ e, 1 ≤ a e) (hle : ∀ e, a e ≤ b e) :
    weightedTauNat trees s a + ∑ e : E, (b e - a e) ≤ weightedTauNat trees s b := by
  generalize hd : ∑ e : E, (b e - a e) = d
  induction d generalizing a with
  | zero =>
    have heq : a = b := by
      funext e
      have h0 : b e - a e = 0 :=
        (Finset.sum_eq_zero_iff.mp hd) e (mem_univ e)
      have := hle e
      omega
    subst heq
    simp
  | succ d ih =>
    have hex : ∃ e : E, a e < b e := by
      by_contra h
      push Not at h
      have h0 : ∑ e : E, (b e - a e) = 0 :=
        Finset.sum_eq_zero fun e _ => Nat.sub_eq_zero_of_le (h e)
      omega
    rcases hex with ⟨e₀, he₀⟩
    let a' := Function.update a e₀ (a e₀ + 1)
    have ha'_pos : ∀ e, 1 ≤ a' e := by
      intro e
      by_cases h : e = e₀
      · subst h; simp [a']
      · simp [a', Function.update_of_ne h, ha_pos e]
    have ha'_le : ∀ e, a' e ≤ b e := by
      intro e
      by_cases h : e = e₀
      · subst h; simp only [a', Function.update_self]; omega
      · simp [a', Function.update_of_ne h, hle e]
    have hstep : weightedTauNat trees s a + 1 ≤ weightedTauNat trees s a' :=
      weightedTauNat_update_succ_ge trees s a e₀ (hact e₀) ha_pos
    have hsum' : ∑ e : E, (b e - a' e) = d := by
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun e => b e - a e) (mem_univ e₀)
      have hsplit2 := Finset.add_sum_erase Finset.univ (fun e => b e - a' e) (mem_univ e₀)
      have hrest : ∑ e ∈ Finset.univ.erase e₀, (b e - a' e) =
          ∑ e ∈ Finset.univ.erase e₀, (b e - a e) := by
        refine Finset.sum_congr rfl fun e he => ?_
        simp [a', Function.update_of_ne (mem_erase.mp he).1]
      have hself : b e₀ - a' e₀ + 1 = b e₀ - a e₀ := by
        simp only [a', Function.update_self]; omega
      omega
    have hrec := ih ha'_pos ha'_le hsum'
    omega

/-- Strict monotonicity of `τ(a)` on any connected, loopless, bridgeless multigraph `H`. -/
theorem FinMultigraph.weightedTauNat_add_diff_le {n m : ℕ} (hn : 0 < n)
    (H : FinMultigraph n m) (hconn : H.ConnectedOn Finset.univ)
    (hloop : H.IsLoopless) (hnb : H.HasNoBridges) (s : Fin m → EdgeLabel)
    {a b : Fin m → ℕ} (ha_pos : ∀ e, 1 ≤ a e) (hle : ∀ e, a e ≤ b e) :
    weightedTauNat H.spanningTrees s a + ∑ e : Fin m, (b e - a e) ≤
    weightedTauNat H.spanningTrees s b :=
  KnotVolume.weightedTauNat_add_diff_le H.spanningTrees s
    (fun e => H.exists_tree_active hn hconn hloop hnb s e) ha_pos hle

/-- Positivity of `τ(a)` when `trees` is nonempty and all weights are `≥ 1`. -/
theorem weightedTauNat_pos (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (a : E → ℕ) (ha_pos : ∀ e, 1 ≤ a e) :
    1 ≤ weightedTauNat trees s a := by
  rcases hne with ⟨T₀, hT₀⟩
  have hterm : 1 ≤ treeTermNat s a T₀ := Finset.one_le_prod fun e _ => ha_pos e
  exact hterm.trans (Finset.single_le_sum (f := treeTermNat s a) (fun _ _ => Nat.zero_le _) hT₀)

/-! ### 2. Saturation of Adams's Bigon-Chain Bound for Twist Sizes `≥ 5` -/

theorem bcbWeightCons_eq_of_ge_five (v3 v8 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbWeightCons v3 v8 k = 10 * v3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [bcbWeightCons]

theorem bcbCutCons_eq_of_ge_five (v3 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbCutCons v3 k = (12110 : ℝ) / 1000 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [bcbCutCons]

theorem bcbWeightPrint_eq_of_ge_five (v3 v8 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbWeightPrint v3 v8 k = 10 * v3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [bcbWeightPrint]

theorem bcbCutPrint_eq_of_ge_five (v3 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbCutPrint v3 k = (12111 : ℝ) / 1000 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [bcbCutPrint]

omit [DecidableEq E] in
theorem le_maxTwist (a : E → ℕ) (e : E) : a e ≤ maxTwist a :=
  Finset.le_sup (f := a) (mem_univ e)

omit [DecidableEq E] in
/-- **Exact BCB saturation**: Modifying any set of coordinates that remain `≥ 5` both before
and after leaves the conservative Adams BCB (`bcbUpper`) identically unchanged. -/
theorem bcbUpper_eq_of_ge_five_mod (v3 v8 : ℝ) (a b : E → ℕ)
    (hmod : ∀ e : E, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) :
    bcbUpper v3 v8 b = bcbUpper v3 v8 a := by
  unfold bcbUpper
  have hsum : ∑ e : E, bcbWeightCons v3 v8 (b e) = ∑ e : E, bcbWeightCons v3 v8 (a e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hmod e with heq | ⟨ha5, hb5⟩
    · rw [heq]
    · rw [bcbWeightCons_eq_of_ge_five v3 v8 hb5, bcbWeightCons_eq_of_ge_five v3 v8 ha5]
  have hcut : bcbCutCons v3 (maxTwist b) = bcbCutCons v3 (maxTwist a) := by
    by_cases hdiff : ∃ e : E, b e ≠ a e
    · rcases hdiff with ⟨e₀, hne⟩
      rcases hmod e₀ with heq | ⟨ha5, hb5⟩
      · exact absurd heq hne
      · have hma : 5 ≤ maxTwist a := ha5.trans (le_maxTwist a e₀)
        have hmb : 5 ≤ maxTwist b := hb5.trans (le_maxTwist b e₀)
        rw [bcbCutCons_eq_of_ge_five v3 hmb, bcbCutCons_eq_of_ge_five v3 hma]
    · push Not at hdiff
      have heq : b = a := funext hdiff
      rw [heq]
  rw [hsum, hcut]

omit [DecidableEq E] in
/-- Same exact saturation invariance for printed-digit Adams BCB (`bcbPrinted`). -/
theorem bcbPrinted_eq_of_ge_five_mod (v3 v8 : ℝ) (a b : E → ℕ)
    (hmod : ∀ e : E, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) :
    bcbPrinted v3 v8 b = bcbPrinted v3 v8 a := by
  unfold bcbPrinted
  have hsum : ∑ e : E, bcbWeightPrint v3 v8 (b e) = ∑ e : E, bcbWeightPrint v3 v8 (a e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hmod e with heq | ⟨ha5, hb5⟩
    · rw [heq]
    · rw [bcbWeightPrint_eq_of_ge_five v3 v8 hb5, bcbWeightPrint_eq_of_ge_five v3 v8 ha5]
  have hcut : bcbCutPrint v3 (maxTwist b) = bcbCutPrint v3 (maxTwist a) := by
    by_cases hdiff : ∃ e : E, b e ≠ a e
    · rcases hdiff with ⟨e₀, hne⟩
      rcases hmod e₀ with heq | ⟨ha5, hb5⟩
      · exact absurd heq hne
      · have hma : 5 ≤ maxTwist a := ha5.trans (le_maxTwist a e₀)
        have hmb : 5 ≤ maxTwist b := hb5.trans (le_maxTwist b e₀)
        rw [bcbCutPrint_eq_of_ge_five v3 hmb, bcbCutPrint_eq_of_ge_five v3 hma]
    · push Not at hdiff
      have heq : b = a := funext hdiff
      rw [heq]
  rw [hsum, hcut]

/-- Updating a single coordinate `a_e ≥ 5` to any `x ≥ 5` leaves `bcbUpper` unchanged. -/
theorem bcbUpper_update_ge_five (v3 v8 : ℝ) (a : E → ℕ) (e : E) (x : ℕ)
    (ha5 : 5 ≤ a e) (hx5 : 5 ≤ x) :
    bcbUpper v3 v8 (Function.update a e x) = bcbUpper v3 v8 a := by
  apply bcbUpper_eq_of_ge_five_mod
  intro e'
  by_cases h : e' = e
  · subst h; exact Or.inr ⟨ha5, by simpa using hx5⟩
  · exact Or.inl (Function.update_of_ne h x a)

/-! ### 3. Critical-Cell Lowering (Lemma 3, Part 1) -/

/-- A twist-size vector `a` matches a part with single-crossing set `S₁` if `a_e = 1` on `S₁`
and `a_e ≥ 2` on the free-edge set `F = S₁ᶜ`. -/
def MatchesPart (S₁ : Finset E) (a : E → ℕ) : Prop :=
  (∀ e ∈ S₁, a e = 1) ∧ (∀ e ∈ S₁ᶜ, 2 ≤ a e)

theorem MatchesPart.pos {S₁ : Finset E} {a : E → ℕ} (h : MatchesPart S₁ a) (e : E) :
    1 ≤ a e := by
  by_cases he : e ∈ S₁
  · rw [h.1 e he]
  · have := h.2 e (mem_compl.mpr he)
    omega

/-- A **critical cell** at crossing threshold `cMin` (e.g. `cMin = 17`) on part `S₁`:
`a` matches `S₁`, has `∑ a_e ≥ cMin`, and either every free entry lies in `{2, 3, 4, 5}`
or `∑ a_e = cMin` (with at least one entry `≥ 6` if not all `≤ 5`). -/
def IsCriticalCell (cMin : ℕ) (S₁ : Finset E) (a : E → ℕ) : Prop :=
  MatchesPart S₁ a ∧ cMin ≤ ∑ e : E, a e ∧ ((∀ e ∈ S₁ᶜ, a e ≤ 5) ∨ ∑ e : E, a e = cMin)

/-- **Lemma 3, Part (1) (Critical-cell lowering)**: Every configuration `a` matching part `S₁`
with crossing count `∑ a_e ≥ cMin` lowers by finitely many decrements of entries `≥ 6` to a
critical cell `a₀` matching the SAME part `S₁`, with `a₀ ≤ a`, `τ(a₀) ≤ τ(a)`, and identical
Adams BCB (`bcbUpper a₀ = bcbUpper a`, `bcbPrinted a₀ = bcbPrinted a`). -/
theorem critical_cell_lowering (cMin : ℕ) (S₁ : Finset E) (a : E → ℕ)
    (hpart : MatchesPart S₁ a) (hc : cMin ≤ ∑ e : E, a e) :
    ∃ a₀ : E → ℕ,
      IsCriticalCell cMin S₁ a₀ ∧
      (∀ e : E, a₀ e ≤ a e) ∧
      (∀ e : E, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) := by
  generalize hsum : ∑ e : E, a e = c
  induction c using Nat.strong_induction_on generalizing a with
  | h c ih =>
    by_cases hcrit : (∀ e ∈ S₁ᶜ, a e ≤ 5) ∨ c = cMin
    · refine ⟨a, ⟨hpart, by omega, by rwa [hsum]⟩, fun _ => le_rfl, fun _ => Or.inl rfl⟩
    · push Not at hcrit
      rcases hcrit with ⟨⟨e₀, he₀F, he₀6⟩, hc_ne⟩
      have hc_gt : cMin < c := by omega
      let a' := Function.update a e₀ (a e₀ - 1)
      have ha'_part : MatchesPart S₁ a' := by
        constructor
        · intro e he
          have hne : e ≠ e₀ := fun heq => (mem_compl.mp he₀F) (heq ▸ he)
          simp [a', Function.update_of_ne hne, hpart.1 e he]
        · intro e he
          by_cases h : e = e₀
          · subst h; simp only [a', Function.update_self]; omega
          · simp [a', Function.update_of_ne h, hpart.2 e he]
      have hsum' : ∑ e : E, a' e = c - 1 := by
        have h1 := Finset.add_sum_erase Finset.univ a (mem_univ e₀)
        have h2 := Finset.add_sum_erase Finset.univ a' (mem_univ e₀)
        have hrest : ∑ e ∈ Finset.univ.erase e₀, a' e =
            ∑ e ∈ Finset.univ.erase e₀, a e := by
          refine Finset.sum_congr rfl fun e he => ?_
          simp [a', Function.update_of_ne (mem_erase.mp he).1]
        have hself : a' e₀ = a e₀ - 1 := by simp [a']
        omega
      have hc'_ge : cMin ≤ ∑ e : E, a' e := by omega
      obtain ⟨a₀, hcrit₀, hle₀, hmod₀⟩ := ih (c - 1) (by omega) a' ha'_part hc'_ge hsum'
      refine ⟨a₀, hcrit₀, ?_, ?_⟩
      · intro e
        by_cases h : e = e₀
        · subst h
          have := hle₀ e
          simp only [a', Function.update_self] at this
          omega
        · have := hle₀ e
          simpa [a', Function.update_of_ne h] using this
      · intro e
        by_cases h : e = e₀
        · subst h
          rcases hmod₀ e with heq | ⟨h5, hlt⟩
          · simp only [a', Function.update_self] at heq
            exact Or.inr ⟨by omega, by omega⟩
          · simp only [a', Function.update_self] at hlt
            exact Or.inr ⟨h5, by omega⟩
        · rcases hmod₀ e with heq | ⟨h5, hlt⟩
          · simp only [a', Function.update_of_ne h] at heq
            exact Or.inl heq
          · simp only [a', Function.update_of_ne h] at hlt
            exact Or.inr ⟨h5, hlt⟩

/-- Lifting any nerve-bound or Adams-BCB decision from a lowered critical cell `a₀` back to
every configuration `a` descending to `a₀`. -/
theorem vol_det_lift_from_lowered (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (v3 v8 : ℝ)
    {a₀ a : E → ℕ} (ha₀_pos : ∀ e, 1 ≤ a₀ e)
    (hle : ∀ e, a₀ e ≤ a e)
    (hmod : ∀ e, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) :
    weightedTauNat trees s a₀ ≤ weightedTauNat trees s a ∧
    bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a ∧
    2 * Real.pi * Real.log (weightedTauNat trees s a₀ : ℝ) ≤
      2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) := by
  have htau : weightedTauNat trees s a₀ ≤ weightedTauNat trees s a :=
    weightedTauNat_mono trees s hle
  have htau_pos : (0 : ℝ) < (weightedTauNat trees s a₀ : ℝ) :=
    Nat.cast_pos.mpr (weightedTauNat_pos trees hne s a₀ ha₀_pos)
  have hbcb : bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a := by
    apply bcbUpper_eq_of_ge_five_mod
    intro e
    rcases hmod e with heq | ⟨h5, hlt⟩
    · exact Or.inl heq
    · exact Or.inr ⟨by omega, h5⟩
  have hlog : 2 * Real.pi * Real.log (weightedTauNat trees s a₀ : ℝ) ≤
      2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log htau_pos (Nat.cast_le.mpr htau)
  exact ⟨htau, hbcb, hlog⟩

/-! ### 4. Finite Termination of Upward Row Expansion (Lemma 3, Part 2) -/

/-- Explicit finite crossing-number cutoff for upward expansion: once the sum of increments
`∑_e (a_e - a₀_e)` reaches `⌈exp(B / (2π))⌉ + 1`, we strictly have `B < 2π log τ(a)`. -/
theorem upward_expansion_bound (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    (a₀ : E → ℕ) (ha₀_pos : ∀ e, 1 ≤ a₀ e) (B : ℝ) :
    ∀ a : E → ℕ, (∀ e, a₀ e ≤ a e) →
      Nat.ceil (Real.exp (B / (2 * Real.pi))) + 1 ≤ ∑ e : E, (a e - a₀ e) →
      B < 2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) := by
  intro a hle hbig
  have hgrowth := weightedTauNat_add_diff_le trees s hact ha₀_pos hle
  have htau0_pos : 1 ≤ weightedTauNat trees s a₀ := weightedTauNat_pos trees hne s a₀ ha₀_pos
  have hexp_lt : Real.exp (B / (2 * Real.pi)) < (weightedTauNat trees s a : ℝ) := by
    have hceil : Real.exp (B / (2 * Real.pi)) ≤ (Nat.ceil (Real.exp (B / (2 * Real.pi))) : ℝ) :=
      Nat.le_ceil _
    have hnat : Nat.ceil (Real.exp (B / (2 * Real.pi))) < weightedTauNat trees s a := by omega
    have hcast : (Nat.ceil (Real.exp (B / (2 * Real.pi))) : ℝ) < (weightedTauNat trees s a : ℝ) :=
      Nat.cast_lt.mpr hnat
    linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog : B / (2 * Real.pi) < Real.log (weightedTauNat trees s a : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (B / (2 * Real.pi))])]
    exact hexp_lt
  exact (div_lt_iff₀' h2pi).mp hlog

/-- **Lemma 3, Part (2) (Finite termination)**: For any starting configuration `a₀` and any real
threshold `B` (e.g. `min (nerveBound G t D) (bcbUpper v3 v8 a₀)`), only finitely many
upward-expanded configurations `a ≥ a₀` fail `B < 2π log τ(a)`. -/
theorem upward_expansion_finite (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    (a₀ : E → ℕ) (ha₀_pos : ∀ e, 1 ≤ a₀ e) (B : ℝ) :
    Set.Finite {a : E → ℕ | (∀ e, a₀ e ≤ a e) ∧
      2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) ≤ B} := by
  let M : ℕ := Nat.ceil (Real.exp (B / (2 * Real.pi))) + 1
  have hsub : {a : E → ℕ | (∀ e, a₀ e ≤ a e) ∧
        2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) ≤ B} ⊆
      {a : E → ℕ | ∀ e : E, a e ∈ Finset.Icc (a₀ e) (a₀ e + M)} := by
    intro a ⟨hle, hnot⟩ e
    rw [Finset.mem_Icc]
    refine ⟨hle e, ?_⟩
    have hlt_M : ∑ e' : E, (a e' - a₀ e') < M := by
      by_contra hge
      push Not at hge
      have hgt := upward_expansion_bound trees hne s hact a₀ ha₀_pos B a hle hge
      linarith
    have he_le : a e - a₀ e ≤ ∑ e' : E, (a e' - a₀ e') :=
      Finset.single_le_sum (f := fun e' => a e' - a₀ e') (fun _ _ => Nat.zero_le _) (mem_univ e)
    have := hle e
    omega
  refine Set.Finite.subset ?_ hsub
  have hfin : Set.Finite (Set.pi Set.univ fun e : E => ((Finset.Icc (a₀ e) (a₀ e + M) : Finset ℕ) : Set ℕ)) :=
    Set.Finite.pi fun e => (Finset.Icc (a₀ e) (a₀ e + M)).finite_toSet
  exact hfin.subset fun a ha e _ => ha e

/-- **Bundled Main Lemma 3 (`lem:critical-lowering`)**: Combines critical-cell lowering at
`cMin = 17`, invariance of Adams BCB on entries `≥ 5`, strict monotonicity of `τ`, and finite
termination of upward expansion for every connected, loopless, bridgeless multigraph `H`. -/
theorem lem_critical_lowering {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (hnb : H.HasNoBridges)
    (s : Fin m → EdgeLabel) (S₁ : Finset (Fin m)) (v3 v8 : ℝ) :
    (∀ a : Fin m → ℕ, MatchesPart S₁ a → 17 ≤ ∑ e : Fin m, a e →
      ∃ a₀ : Fin m → ℕ,
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ a e) ∧
        weightedTauNat H.spanningTrees s a₀ ≤ weightedTauNat H.spanningTrees s a ∧
        bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a) ∧
    (∀ a₀ : Fin m → ℕ, MatchesPart S₁ a₀ → ∀ B : ℝ,
      Set.Finite {a : Fin m → ℕ | (∀ e, a₀ e ≤ a e) ∧
        2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ≤ B}) := by
  have hne : H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := H.exists_spanningTree hn hconn
    exact ⟨T, (H.mem_spanningTrees_iff T).mpr hT⟩
  have hact : ∀ e : Fin m, ∃ T ∈ H.spanningTrees, e ∈ activeSet s T :=
    fun e => H.exists_tree_active hn hconn hloop hnb s e
  constructor
  · intro a hpart hc
    obtain ⟨a₀, hcrit₀, hle₀, hmod₀⟩ := critical_cell_lowering 17 S₁ a hpart hc
    obtain ⟨htau, hbcb, _⟩ :=
      vol_det_lift_from_lowered H.spanningTrees hne s v3 v8 hcrit₀.1.pos hle₀ hmod₀
    exact ⟨a₀, hcrit₀, hle₀, htau, hbcb⟩
  · intro a₀ hpart₀ B
    exact upward_expansion_finite H.spanningTrees hne s hact a₀ hpart₀.pos B

end KnotVolume
