/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.DefsAndMaps
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Main Lemma 2 (`lem:tau-bounds`): Weighted Spanning-Tree Determinant Lower Bounds

Unconditional pure-kernel Lean 4 formalization (ZERO external axioms) of Lemma 2 of the
manuscript:

1. **Bound A (`boundA_le_tau`)**: AM–GM across all `N = |𝒯(H)|` spanning trees:
   `τ(a) ≥ N · ∏_{e ∈ F} a_e^{m_e / N}`.
2. **Bound B (`boundB_le_tau`)**: AM–GM inside each active-count class `𝒯_k = {T ∈ 𝒯(H) : |A(T) ∩ F| = k}`:
   `τ(a) ≥ ∑_{k : p_k > 0} p_k · ∏_{e ∈ F} a_e^{m_{k,e} / p_k}`.
3. **Placement minimization (`placement_minimization`)**: For any fixed multiset of positive free
   sizes and any exponents `β : E → ℝ`, the product `∏_{e ∈ F} a_e^{β_e}` is minimized over all
   permutations of `F` when `a` and `β` antivary (sizes sorted decreasing against exponents
   increasing).
4. **Exact integer `p`-th root corollaries (`boundA_nat_root_le_tau`, `boundB_nat_root_le_tau`)**:
   Bridging directly to the exact integer arithmetic used by the cell-elimination sweep.
-/

@[expose] public section

namespace KnotVolume

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Number of trees `T ∈ trees` in which edge `e` is active (`m_e`). -/
def edgeActiveCount (trees : Finset (Finset E)) (s : E → EdgeLabel) (e : E) : ℕ :=
  (trees.filter (fun T => e ∈ activeSet s T)).card

/-- Active-count class `𝒯_k = {T ∈ trees : |A(T) ∩ F| = k}` for free-edge set `F = S₁ᶜ`. -/
def activeCountClass (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E)
    (k : ℕ) : Finset (Finset E) :=
  trees.filter (fun T => (activeSet s T ∩ F).card = k)

/-- Bound A real expression `N · ∏_{e ∈ F} a_e^{m_e / N}`. -/
noncomputable def boundAReal (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (F : Finset E) (a : E → ℝ) : ℝ :=
  (trees.card : ℝ) * ∏ e ∈ F, (a e) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ))

/-- Bound B real expression `∑_{k ∈ activeCounts} p_k · ∏_{e ∈ F} a_e^{m_{k,e} / p_k}`. -/
noncomputable def boundBReal (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (F : Finset E) (a : E → ℝ) : ℝ :=
  ∑ k ∈ trees.image (fun T => (activeSet s T ∩ F).card),
    boundAReal (activeCountClass trees s F k) s F a

/-- Double-counting identity for finite products over trees and free edges:
`∏_{T ∈ trees} ∏_{e ∈ A(T) ∩ F} a_e = ∏_{e ∈ F} a_e^{m_e}`. -/
theorem prod_trees_active_free_eq {α : Type*} [CommMonoid α]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E) (a : E → α) :
    ∏ T ∈ trees, ∏ e ∈ activeSet s T ∩ F, a e =
    ∏ e ∈ F, (a e) ^ (edgeActiveCount trees s e) := by
  calc
    ∏ T ∈ trees, ∏ e ∈ activeSet s T ∩ F, a e
        = ∏ T ∈ trees, ∏ e ∈ F, if e ∈ activeSet s T then a e else 1 := by
          refine Finset.prod_congr rfl fun T _ => ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ => rfl)
          ext e
          simp [and_comm]
    _ = ∏ e ∈ F, ∏ T ∈ trees, if e ∈ activeSet s T then a e else 1 := Finset.prod_comm
    _ = ∏ e ∈ F, (a e) ^ (edgeActiveCount trees s e) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          rw [← Finset.prod_filter, Finset.prod_const, edgeActiveCount]

/-- Helper: `(∏_{T ∈ trees} t_T)^{1 / N} = ∏_{e ∈ F} a_e^{m_e / N}` for nonnegative `a` on `F`. -/
theorem rpow_prod_trees_eq (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    (∏ T ∈ trees, treeTermReal s a T) ^ ((trees.card : ℝ)⁻¹) =
    ∏ e ∈ S₁ᶜ, (a e) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ)) := by
  have hprod : ∏ T ∈ trees, treeTermReal s a T =
      ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount trees s e) := by
    calc
      ∏ T ∈ trees, treeTermReal s a T
          = ∏ T ∈ trees, ∏ e ∈ activeSet s T ∩ S₁ᶜ, a e :=
            Finset.prod_congr rfl fun T _ => treeTermReal_eq_prod_free s S₁ a hS₁ T
      _ = ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount trees s e) :=
            prod_trees_active_free_eq trees s S₁ᶜ a
  rw [hprod, ← Real.finsetProd_rpow _ _ (fun e he => pow_nonneg (hF e he) _)]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hF e he), div_eq_mul_inv]

/-- **Lemma 2, Part (1) (Bound A)**: For any nonempty set of spanning trees `trees`,
`τ(a) ≥ N · ∏_{e ∈ F} a_e^{m_e / N}` where `N = |trees|` and `F = S₁ᶜ`. -/
theorem boundA_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s a := by
  have hNpos : (0 : ℝ) < (trees.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hNne : (trees.card : ℝ) ≠ 0 := ne_of_gt hNpos
  have hterm_nonneg : ∀ T ∈ trees, 0 ≤ treeTermReal s a T := by
    intro T _
    rw [treeTermReal_eq_prod_free s S₁ a hS₁ T]
    exact Finset.prod_nonneg fun e he => hF e (mem_inter.mp he).2
  have hw_nonneg : ∀ T ∈ trees, (0 : ℝ) ≤ (trees.card : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hNpos)
  have hw_sum : ∑ _T ∈ trees, (trees.card : ℝ)⁻¹ = 1 := by
    simp [hNne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted trees
    (fun _ => (trees.card : ℝ)⁻¹) (treeTermReal s a) hw_nonneg hw_sum hterm_nonneg
  have hlhs : ∏ T ∈ trees, (treeTermReal s a T) ^ ((trees.card : ℝ)⁻¹) =
      (∏ T ∈ trees, treeTermReal s a T) ^ ((trees.card : ℝ)⁻¹) :=
    Real.finsetProd_rpow trees (treeTermReal s a) hterm_nonneg _
  have hrhs : ∑ T ∈ trees, (trees.card : ℝ)⁻¹ * treeTermReal s a T =
      (trees.card : ℝ)⁻¹ * weightedTauReal trees s a := by
    rw [← Finset.mul_sum, weightedTauReal]
  rw [hlhs, hrhs, rpow_prod_trees_eq trees s S₁ a hS₁ hF] at hamgm
  unfold boundAReal
  have := mul_le_mul_of_nonneg_left hamgm (le_of_lt hNpos)
  rwa [← mul_assoc, mul_inv_cancel₀ hNne, one_mul] at this

/-- **Lemma 2, Part (2) (Bound B)**: Partitioning `trees` into active-count classes `𝒯_k`
and applying AM–GM within each nonempty class yields `τ(a) ≥ ∑_k p_k · ∏_{e ∈ F} a_e^{m_{k,e} / p_k}`. -/
theorem boundB_le_tau (trees : Finset (Finset E))
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    boundBReal trees s S₁ᶜ a ≤ weightedTauReal trees s a := by
  unfold boundBReal weightedTauReal
  have hpart : ∑ T ∈ trees, treeTermReal s a T =
      ∑ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
        ∑ T ∈ activeCountClass trees s S₁ᶜ k, treeTermReal s a T := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun T hT => mem_image_of_mem _ hT) (treeTermReal s a)
  rw [hpart]
  refine Finset.sum_le_sum fun k hk => ?_
  rcases mem_image.mp hk with ⟨T₀, hT₀, rfl⟩
  have hne : (activeCountClass trees s S₁ᶜ (activeSet s T₀ ∩ S₁ᶜ).card).Nonempty :=
    ⟨T₀, mem_filter.mpr ⟨hT₀, rfl⟩⟩
  exact boundA_le_tau (activeCountClass trees s S₁ᶜ (activeSet s T₀ ∩ S₁ᶜ).card)
    hne s S₁ a hS₁ hF

omit [Fintype E] in
/-- **Lemma 2, Part (3) (Placement minimization)**: For any fixed multiset of positive free sizes
`a` on `F` and any exponents `β`, sorting `a` in decreasing order against `β` in increasing order
(`∀ x ∈ F, ∀ y ∈ F, a x < a y → β y ≤ β x`, i.e., `AntivaryOn β a F`) minimizes
`∏_{e ∈ F} a_e^{β_e}` over all permutations `σ` supported on `F`. -/
theorem placement_minimization (F : Finset E) (a β : E → ℝ)
    (ha_pos : ∀ e ∈ F, 0 < a e)
    (hanti : AntivaryOn β a (F : Set E))
    (σ : Equiv.Perm E) (hσ : {x | σ x ≠ x} ⊆ (F : Set E)) :
    ∏ e ∈ F, (a e) ^ (β e) ≤ ∏ e ∈ F, (a (σ e)) ^ (β e) := by
  have hσ_mem : ∀ e ∈ F, σ e ∈ F := by
    intro e he
    by_cases hfix : σ e = e
    · rwa [hfix]
    · exact hσ (by simpa [Set.mem_ofPred_eq] using hfix)
  have hlog_anti : AntivaryOn β (fun e => Real.log (a e)) (F : Set E) := by
    intro x hx y hy hlt
    have hax : a x < a y := (Real.log_lt_log_iff (ha_pos x hx) (ha_pos y hy)).mp hlt
    exact hanti hx hy hax
  have hsum : ∑ e ∈ F, β e * Real.log (a e) ≤ ∑ e ∈ F, β e * Real.log (a (σ e)) := by
    simpa [smul_eq_mul] using hlog_anti.sum_smul_le_sum_smul_comp_perm hσ
  have hexp : Real.exp (∑ e ∈ F, β e * Real.log (a e)) ≤
      Real.exp (∑ e ∈ F, β e * Real.log (a (σ e))) :=
    Real.exp_le_exp.mpr hsum
  rw [Real.exp_sum, Real.exp_sum] at hexp
  have hlhs : ∏ e ∈ F, Real.exp (β e * Real.log (a e)) = ∏ e ∈ F, (a e) ^ (β e) := by
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Real.rpow_def_of_pos (ha_pos e he), mul_comm]
  have hrhs : ∏ e ∈ F, Real.exp (β e * Real.log (a (σ e))) = ∏ e ∈ F, (a (σ e)) ^ (β e) := by
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Real.rpow_def_of_pos (ha_pos (σ e) (hσ_mem e he)), mul_comm]
  rwa [hlhs, hrhs] at hexp

/-- Corollary: Bound A evaluated at an antivarying assignment `a` on `F = S₁ᶜ` is a lower bound
on `weightedTauReal trees s (a ∘ σ)` for EVERY permutation `σ` of the free edges `F`. -/
theorem boundA_min_placement_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF_pos : ∀ e ∈ S₁ᶜ, 0 < a e)
    (hanti : AntivaryOn (fun e => (edgeActiveCount trees s e : ℝ) / (trees.card : ℝ)) a
      ((S₁ᶜ : Finset E) : Set E))
    (σ : Equiv.Perm E) (hσ : {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset E) : Set E)) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s (a ∘ σ) := by
  have hσ_fix_S₁ : ∀ e ∈ S₁, σ e = e := by
    intro e he
    by_contra hne_fix
    have hmem : e ∈ (S₁ᶜ : Finset E) := hσ (by simpa [Set.mem_ofPred_eq] using hne_fix)
    exact (mem_compl.mp hmem) he
  have hσ_mem_F : ∀ e ∈ S₁ᶜ, σ e ∈ S₁ᶜ := by
    intro e he
    by_cases hfix : σ e = e
    · rwa [hfix]
    · exact hσ (by simpa [Set.mem_ofPred_eq] using hfix)
  have h1 : boundAReal trees s S₁ᶜ a ≤ boundAReal trees s S₁ᶜ (a ∘ σ) := by
    unfold boundAReal
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact placement_minimization S₁ᶜ a
      (fun e => (edgeActiveCount trees s e : ℝ) / (trees.card : ℝ))
      hF_pos hanti σ hσ
  have h2 : boundAReal trees s S₁ᶜ (a ∘ σ) ≤ weightedTauReal trees s (a ∘ σ) :=
    boundA_le_tau trees hne s S₁ (a ∘ σ)
      (fun e he => by simp [hσ_fix_S₁ e he, hS₁ e he])
      (fun e he => le_of_lt (hF_pos (σ e) (hσ_mem_F e he)))
  exact h1.trans h2

/-- Exact integer `N`-th root version of Bound A (matching the exact integer `p`-th root
arithmetic used by the cell-elimination sweep): if `r ^ N ≤ ∏_{e ∈ F} a_e^{m_e}`, then
`N * r ≤ τ(a)`. -/
theorem boundA_nat_root_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℕ) (r : ℕ)
    (hS₁ : ∀ e ∈ S₁, a e = 1)
    (hroot : r ^ trees.card ≤ ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount trees s e)) :
    trees.card * r ≤ weightedTauNat trees s a := by
  have hNpos : (0 : ℝ) < (trees.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hNne : (trees.card : ℝ) ≠ 0 := ne_of_gt hNpos
  have hboundA := boundA_le_tau trees hne s S₁ (fun e => (a e : ℝ))
    (fun e he => by simp [hS₁ e he]) (fun e _ => Nat.cast_nonneg _)
  rw [← weightedTauNat_cast] at hboundA
  have hrootR : ((r : ℝ) ^ trees.card) ≤
      ∏ e ∈ S₁ᶜ, (a e : ℝ) ^ (edgeActiveCount trees s e) := by
    exact_mod_cast hroot
  have hrpow : (r : ℝ) ≤
      (∏ e ∈ S₁ᶜ, (a e : ℝ) ^ (edgeActiveCount trees s e)) ^ ((trees.card : ℝ)⁻¹) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg r) _) hrootR
      (inv_nonneg.mpr (le_of_lt hNpos))
    rw [← Real.rpow_natCast (r : ℝ), ← Real.rpow_mul (Nat.cast_nonneg r),
      mul_inv_cancel₀ hNne, Real.rpow_one] at h1
    exact h1
  have hprod_eq : (∏ e ∈ S₁ᶜ, (a e : ℝ) ^ (edgeActiveCount trees s e)) ^ ((trees.card : ℝ)⁻¹) =
      ∏ e ∈ S₁ᶜ, (a e : ℝ) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ)) := by
    rw [← Real.finsetProd_rpow _ _ (fun e _ => pow_nonneg (Nat.cast_nonneg _) _)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
  have hmul : (trees.card : ℝ) * (r : ℝ) ≤ boundAReal trees s S₁ᶜ (fun e => (a e : ℝ)) := by
    unfold boundAReal
    rw [← hprod_eq]
    exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hNpos)
  exact_mod_cast (hmul.trans hboundA)

/-- Exact integer `p_k`-th root version of Bound B: if for each active-count class `k`
we have `r_k ^ p_k ≤ ∏_{e ∈ F} a_e^{m_{k,e}}`, then `∑_k p_k * r_k ≤ τ(a)`. -/
theorem boundB_nat_root_le_tau (trees : Finset (Finset E))
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℕ) (r : ℕ → ℕ)
    (hS₁ : ∀ e ∈ S₁, a e = 1)
    (hroot : ∀ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
      (r k) ^ (activeCountClass trees s S₁ᶜ k).card ≤
      ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount (activeCountClass trees s S₁ᶜ k) s e)) :
    ∑ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
      (activeCountClass trees s S₁ᶜ k).card * r k ≤ weightedTauNat trees s a := by
  unfold weightedTauNat
  have hpart : ∑ T ∈ trees, treeTermNat s a T =
      ∑ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
        ∑ T ∈ activeCountClass trees s S₁ᶜ k, treeTermNat s a T := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun T hT => mem_image_of_mem _ hT) (treeTermNat s a)
  rw [hpart]
  refine Finset.sum_le_sum fun k hk => ?_
  rcases mem_image.mp hk with ⟨T₀, hT₀, rfl⟩
  have hne : (activeCountClass trees s S₁ᶜ (activeSet s T₀ ∩ S₁ᶜ).card).Nonempty :=
    ⟨T₀, mem_filter.mpr ⟨hT₀, rfl⟩⟩
  exact boundA_nat_root_le_tau (activeCountClass trees s S₁ᶜ (activeSet s T₀ ∩ S₁ᶜ).card)
    hne s S₁ a (r (activeSet s T₀ ∩ S₁ᶜ).card) hS₁ (hroot _ hk)

/-- **Bundled Main Lemma 2 (`lem:tau-bounds`)**: Combines Bound A, Bound B, and placement
minimization for any nonempty spanning-tree family `trees` and twist-reduced part `(s, S₁)`. -/
theorem lem_tau_bounds (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF_pos : ∀ e ∈ S₁ᶜ, 0 < a e) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s a ∧
    boundBReal trees s S₁ᶜ a ≤ weightedTauReal trees s a ∧
    (∀ β : E → ℝ, AntivaryOn β a ((S₁ᶜ : Finset E) : Set E) →
      ∀ σ : Equiv.Perm E, {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset E) : Set E) →
      ∏ e ∈ S₁ᶜ, (a e) ^ (β e) ≤ ∏ e ∈ S₁ᶜ, (a (σ e)) ^ (β e)) :=
  ⟨boundA_le_tau trees hne s S₁ a hS₁ (fun e he => le_of_lt (hF_pos e he)),
   boundB_le_tau trees s S₁ a hS₁ (fun e he => le_of_lt (hF_pos e he)),
   fun β hanti σ hσ => placement_minimization S₁ᶜ a β hF_pos hanti σ hσ⟩

end KnotVolume
