/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.ConstantsAndNerve
public import KnotVolume.MainTheorems
public import KnotVolume.MapCensus7
public import KnotVolume.Sweep7
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import KnotVolume.Tactics

/-!
# Relabelling Invariance and Constructive Model Witnesses for `KnotVolume`

Proves that `PlanarNonsep`, `Admissible`, `TaitDatum.crossings`, and `TaitDatum.tau` are
invariant under dart relabellings commuting with `α`, constructs a concrete Lobachevsky
antiderivative `lobachevskyFn` on `(0, π/2)`, and builds the concrete `E7.21` orbit model used
by `KnotVolume/Sanity.lean`.
-/

@[expose] public section

namespace KnotVolume
namespace SanityHelpers

open Finset

/-! ### 1. Constructive Lobachevsky Function Witness (`hderiv` + `hpi4`) -/

noncomputable def lobachevskyFn (x : ℝ) : ℝ :=
  catalanG / 2 + ∫ t in (Real.pi / 4)..x, (-Real.log (2 * Real.sin t))

theorem lobachevskyFn_pi4 : 2 * lobachevskyFn (Real.pi / 4) = catalanG := by
  unfold lobachevskyFn
  rw [intervalIntegral.integral_same]
  ring

theorem lobachevskyFn_deriv :
    ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt lobachevskyFn (-Real.log (2 * Real.sin u)) u := by
  intro u hu
  have hcontOn : ContinuousOn (fun t => -Real.log (2 * Real.sin t)) (Set.uIcc (Real.pi / 4) u) := by
    intro t ht
    have ht_lo : 0 < t := by
      have h1 := ht.1
      simp only [min_le_iff] at h1
      rcases h1 with h1 | h1 <;> linarith [Real.pi_pos, hu.1]
    have ht_hi : t < Real.pi := by
      have h2 := ht.2
      simp only [le_max_iff] at h2
      rcases h2 with h2 | h2 <;> linarith [Real.pi_pos, hu.2]
    have hsin : 2 * Real.sin t ≠ 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi ht_lo ht_hi
      linarith
    exact ((Real.continuous_sin.continuousAt.const_mul 2).log hsin).neg.continuousWithinAt
  have hint : IntervalIntegrable (fun t => -Real.log (2 * Real.sin t))
      MeasureTheory.volume (Real.pi / 4) u :=
    hcontOn.intervalIntegrable
  have hcontIoo : ContinuousOn (fun t => -Real.log (2 * Real.sin t)) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro t ht
    have hsin : 2 * Real.sin t ≠ 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2])
      linarith
    exact ((Real.continuous_sin.continuousAt.const_mul 2).log hsin).neg.continuousWithinAt
  have hcontAt : ContinuousAt (fun t => -Real.log (2 * Real.sin t)) u :=
    hcontIoo.continuousAt (isOpen_Ioo.mem_nhds hu)
  have hmeas : StronglyMeasurableAtFilter
      (fun t => -Real.log (2 * Real.sin t)) (nhds u) MeasureTheory.volume :=
    ⟨Set.Ioo 0 (Real.pi / 2), isOpen_Ioo.mem_nhds hu,
      hcontIoo.aestronglyMeasurable measurableSet_Ioo⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hfull : HasDerivAt lobachevskyFn (0 + -Real.log (2 * Real.sin u)) u :=
    ((hasDerivAt_const u (catalanG / 2)).add hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  rwa [zero_add] at hfull

/-! ### 2. Generic Finite-Set Stabilization Lemma -/

private theorem finset_iter_stabilizes {α : Type*} [DecidableEq α] (U : Finset α)
    (step : Finset α → Finset α)
    (hmono : ∀ S, S ⊆ step S)
    (hsub : ∀ S, S ⊆ U → step S ⊆ U)
    (S₀ : Finset α) (hS₀ : S₀ ⊆ U) :
    step (step^[U.card] S₀) = step^[U.card] S₀ := by
  have hinc : ∀ k, step^[k] S₀ ⊆ step^[k + 1] S₀ := by
    intro k
    rw [Function.iterate_succ_apply']
    exact hmono _
  have hle_U : ∀ k, step^[k] S₀ ⊆ U := by
    intro k
    induction k with
    | zero => exact hS₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
  have hstay : ∀ k, step^[k + 1] S₀ = step^[k] S₀ → ∀ m ≥ k, step^[m] S₀ = step^[k] S₀ := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right _ _)]
      rw [Function.iterate_succ_apply'] at hk
      exact hk
  by_contra hne
  have hstrict : ∀ k ≤ U.card, (step^[k] S₀).card + 1 ≤ (step^[k + 1] S₀).card := by
    intro k hk
    have hneq : step^[k] S₀ ≠ step^[k + 1] S₀ := by
      intro heq
      apply hne
      have h1 := hstay k heq.symm U.card hk
      have h2 := hstay k heq.symm (U.card + 1) (Nat.le_succ_of_le hk)
      rw [Function.iterate_succ_apply'] at h2
      exact h2.trans h1.symm
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hinc k, hneq⟩)
  have hgrow : ∀ k ≤ U.card + 1, S₀.card + k ≤ (step^[k] S₀).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstrict k (Nat.le_of_succ_le_succ hk)
      omega
  have hbig := hgrow (U.card + 1) le_rfl
  have hcap := Finset.card_le_card (hle_U (U.card + 1))
  omega

private theorem iterN_nat_eq_iterate (g : ℕ → ℕ) : ∀ (n x : ℕ), iterN g n x = g^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    show iterN g n (g x) = g^[n + 1] x
    rw [iterN_nat_eq_iterate g n (g x), Function.iterate_succ_apply]

/-! ### 3. Relabelling Invariance of `PlaneMaps` Definitions -/

section RelabelInv

variable {E : ℕ}

private theorem orbitMinAux_le (g : Dart E → Dart E) :
    ∀ (n : ℕ) (d : Dart E) (acc : ℕ), orbitMinAux g n d acc ≤ acc
  | 0, _, _ => le_rfl
  | n + 1, d, acc => (orbitMinAux_le g n (g d) (min acc (dartCode d))).trans (min_le_left _ _)

private theorem orbitMinAux_le_iter (g : Dart E → Dart E) :
    ∀ (n k : ℕ) (d : Dart E) (acc : ℕ), k < n →
      orbitMinAux g n d acc ≤ dartCode (g^[k] d)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, d, acc, _ =>
      (orbitMinAux_le g n (g d) (min acc (dartCode d))).trans (min_le_right _ _)
  | n + 1, k + 1, d, acc, hk => by
      have h := orbitMinAux_le_iter g n k (g d) (min acc (dartCode d)) (Nat.lt_of_succ_lt_succ hk)
      show orbitMinAux g n (g d) (min acc (dartCode d)) ≤ dartCode (g^[k + 1] d)
      simpa [Function.iterate_succ_apply] using h

private theorem orbitMinAux_mem (g : Dart E → Dart E) :
    ∀ (n : ℕ) (d : Dart E) (acc : ℕ),
      orbitMinAux g n d acc = acc ∨ ∃ k < n, orbitMinAux g n d acc = dartCode (g^[k] d)
  | 0, _, _ => Or.inl rfl
  | n + 1, d, acc => by
      rcases orbitMinAux_mem g n (g d) (min acc (dartCode d)) with h | ⟨k, hk, h⟩
      · rcases min_choice acc (dartCode d) with hm | hm
        · exact Or.inl (h.trans hm)
        · exact Or.inr ⟨0, Nat.zero_lt_succ n, h.trans hm⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by
          show orbitMinAux g n (g d) (min acc (dartCode d)) = dartCode (g^[k + 1] d)
          simpa [Function.iterate_succ_apply] using h⟩

private theorem perm_iter_lt_card (g : Equiv.Perm (Dart E)) (d : Dart E) (k : ℕ) :
    ∃ m < 2 * E, g^[m] d = g^[k] d := by
  have hcard : Fintype.card (Dart E) = 2 * E := by
    simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 2 * E
    · exact ⟨k, hk, rfl⟩
    · have hle : Fintype.card (Dart E) < Fintype.card (Fin (2 * E + 1)) := by
        rw [hcard, Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (2 * E + 1) => g^[r.val] d) hle
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      have hstep : g^[j.val - i.val] d = d := by
        have hcomp : g^[i.val] (g^[j.val - i.val] d) = g^[i.val] d := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq.symm
        exact (g.bijective.iterate i.val).injective hcomp
      have hkle : j.val - i.val ≤ k := by omega
      have hred : g^[k - (j.val - i.val)] d = g^[k] d := by
        calc g^[k - (j.val - i.val)] d
            = g^[k - (j.val - i.val)] (g^[j.val - i.val] d) := by rw [hstep]
          _ = g^[k] d := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkle]
      obtain ⟨m, hm, hmeq⟩ := ih (k - (j.val - i.val)) (by omega)
      exact ⟨m, hm, hmeq.trans hred⟩

private theorem orbitLabel_eq_iff_same_orbit (g : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    orbitLabel g d₁ = orbitLabel g d₂ ↔ ∃ k : ℕ, g^[k] d₁ = d₂ := by
  have hle_all : ∀ a k, orbitLabel g a ≤ dartCode (g^[k] a) := by
    intro a k
    obtain ⟨m, hm, hmeq⟩ := perm_iter_lt_card g a k
    rw [← hmeq]
    exact orbitMinAux_le_iter g (2 * E) m a (dartCode a) hm
  have hex : ∀ a, ∃ k, orbitLabel g a = dartCode (g^[k] a) := by
    intro a
    rcases orbitMinAux_mem g (2 * E) a (dartCode a) with h | ⟨k, _, h⟩
    · exact ⟨0, h⟩
    · exact ⟨k, h⟩
  have hsame : ∀ a b, (∃ k, g^[k] a = b) → ∃ m, g^[m] b = a := by
    intro a b ⟨k, hk⟩
    have hfin : ∃ p > 0, g^[p] a = a := by
      have hcard : Fintype.card (Dart E) < Fintype.card (Fin (2 * E + 1)) := by
        simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (2 * E + 1) => g^[r.val] a) hcard
      by_cases hlt : i.val < j.val
      · refine ⟨j.val - i.val, by omega, ?_⟩
        exact (g.bijective.iterate i.val).injective (by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)
      · refine ⟨i.val - j.val, by omega, ?_⟩
        exact (g.bijective.iterate j.val).injective (by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]; exact heq)
    obtain ⟨p, hp, hpa⟩ := hfin
    have hmul : ∀ q, g^[q * p] a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
    refine ⟨(k + 1) * p - k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith)]
    exact hmul (k + 1)
  constructor
  · intro heq
    obtain ⟨k₁, hk₁⟩ := hex d₁
    obtain ⟨k₂, hk₂⟩ := hex d₂
    have hdt : g^[k₁] d₁ = g^[k₂] d₂ := dartCode_injective (by omega)
    obtain ⟨m, hm⟩ := hsame d₂ (g^[k₂] d₂) ⟨k₂, rfl⟩
    refine ⟨m + k₁, ?_⟩
    rw [Function.iterate_add_apply, hdt, hm]
  · intro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hsame d₁ d₂ ⟨k, hk⟩
    apply le_antisymm
    · obtain ⟨k₂, hk₂⟩ := hex d₂
      rw [hk₂, ← hk, ← Function.iterate_add_apply]
      exact hle_all d₁ (k₂ + k)
    · obtain ⟨k₁, hk₁⟩ := hex d₁
      rw [hk₁, ← hm, ← Function.iterate_add_apply]
      exact hle_all d₂ (k₁ + m)

private theorem conj_iterate (f g : Equiv.Perm (Dart E)) (k : ℕ) (d : Dart E) :
    (f * g * f⁻¹)^[k] (f d) = f (g^[k] d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [Equiv.Perm.mul_apply]

private theorem orbitLabel_conj_eq_iff (f g : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    orbitLabel (f * g * f⁻¹) (f d₁) = orbitLabel (f * g * f⁻¹) (f d₂) ↔
      orbitLabel g d₁ = orbitLabel g d₂ := by
  rw [orbitLabel_eq_iff_same_orbit, orbitLabel_eq_iff_same_orbit]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, f.injective (by rw [← conj_iterate]; exact hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [conj_iterate, hk]⟩

private theorem vertexOf_conj_eq_iff (f σ : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    vertexOf (f * σ * f⁻¹) (f d₁) = vertexOf (f * σ * f⁻¹) (f d₂) ↔
      vertexOf σ d₁ = vertexOf σ d₂ :=
  orbitLabel_conj_eq_iff f σ d₁ d₂

private theorem facePerm_conj {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (σ : Equiv.Perm (Dart E)) :
    facePerm (f * σ * f⁻¹) = f * facePerm σ * f⁻¹ := by
  refine Equiv.ext fun d => ?_
  simp only [facePerm, Equiv.Perm.mul_apply, alphaPerm_apply]
  have hinv : f⁻¹ (oppositeDart d) = oppositeDart (f⁻¹ d) := by
    apply f.injective
    rw [Sweep.perm_apply_inv_self, hf, Sweep.perm_apply_inv_self]
  rw [hinv]

private theorem allDarts_nodup : (allDarts E).Nodup := by
  unfold allDarts
  refine List.nodup_flatMap.2 ⟨fun e _ => by simp, ?_⟩
  refine (List.nodup_finRange E).pairwise_of_forall_ne (fun e₁ _ e₂ _ hne d hd1 hd2 => ?_)
  simp at hd1 hd2
  rcases hd1 with rfl | rfl <;> rcases hd2 with h | h <;> exact hne (congrArg Prod.fst h)

private theorem orbit_card_eq_conj (f g : Equiv.Perm (Dart E)) (d₀ : Dart E) :
    ((allDarts E).filter fun d =>
        orbitLabel (f * g * f⁻¹) d == orbitLabel (f * g * f⁻¹) (f d₀)).length =
      ((allDarts E).filter fun d => orbitLabel g d == orbitLabel g d₀).length := by
  have h1 : ∀ (h : Equiv.Perm (Dart E)) (a : Dart E),
      ((allDarts E).filter fun d => orbitLabel h d == orbitLabel h a).length =
        (Finset.univ.filter fun d : Dart E => orbitLabel h d = orbitLabel h a).card := by
    intro h a
    rw [← List.toFinset_card_of_nodup (allDarts_nodup.filter _)]
    congr 1
    ext d
    simp [mem_allDarts]
  rw [h1, h1]
  refine Finset.card_bij (fun d _ => f⁻¹ d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [← orbitLabel_conj_eq_iff f g, Sweep.perm_apply_inv_self]
    exact hd
  · intro d₁ _ d₂ _ h
    exact f⁻¹.injective h
  · intro d hd
    refine ⟨f d, ?_, Sweep.perm_inv_apply_self f d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact (orbitLabel_conj_eq_iff f g d d₀).2 hd

private theorem numOrbits_eq_conj (f g : Equiv.Perm (Dart E)) :
    ((allDarts E).filter fun d => orbitLabel (f * g * f⁻¹) d == dartCode d).length =
      ((allDarts E).filter fun d => orbitLabel g d == dartCode d).length := by
  have hrep : ∀ (h : Equiv.Perm (Dart E)),
      ((allDarts E).filter fun d => orbitLabel h d == dartCode d).length =
        (Finset.univ.image (fun d : Dart E => orbitLabel h d)).card := by
    intro h
    rw [← List.toFinset_card_of_nodup (allDarts_nodup.filter _)]
    refine Finset.card_bij (fun d _ => orbitLabel h d) ?_ ?_ ?_
    · intro d _; exact Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hd₁ hd₂
      exact dartCode_injective (by omega)
    · intro x hx
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hx
      rcases orbitMinAux_mem (⇑h) (2 * E) d (dartCode d) with hm | ⟨k, _, hm⟩
      · refine ⟨d, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq]
        exact ⟨mem_allDarts d, hm⟩
      · refine ⟨h^[k] d, ?_, ?_⟩
        · have heq : orbitLabel h (h^[k] d) = orbitLabel h d :=
            ((orbitLabel_eq_iff_same_orbit h d (h^[k] d)).2 ⟨k, rfl⟩).symm
          simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq]
          exact ⟨mem_allDarts _, heq.trans hm⟩
        · exact ((orbitLabel_eq_iff_same_orbit h d (h^[k] d)).2 ⟨k, rfl⟩).symm
  rw [hrep, hrep]
  refine Finset.card_bij (fun x _ =>
      if h : ∃ d : Dart E, orbitLabel (f * g * f⁻¹) d = x then orbitLabel g (f⁻¹ h.choose) else 0)
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hx
    have hex : ∃ d', orbitLabel (f * g * f⁻¹) d' = orbitLabel (f * g * f⁻¹) d := ⟨d, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact Finset.mem_image.2 ⟨f⁻¹ hex.choose, Finset.mem_univ _, rfl⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.1 hx₂
    have h1 : ∃ d', orbitLabel (f * g * f⁻¹) d' = orbitLabel (f * g * f⁻¹) d₁ := ⟨d₁, rfl⟩
    have h2 : ∃ d', orbitLabel (f * g * f⁻¹) d' = orbitLabel (f * g * f⁻¹) d₂ := ⟨d₂, rfl⟩
    simp only [h1, h2, ↓reduceDIte] at heq
    have h3 := (orbitLabel_conj_eq_iff f g (f⁻¹ h1.choose) (f⁻¹ h2.choose)).2 heq
    rw [Sweep.perm_apply_inv_self, Sweep.perm_apply_inv_self, h1.choose_spec, h2.choose_spec] at h3
    exact h3
  · intro y hy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨orbitLabel (f * g * f⁻¹) (f d), Finset.mem_image.2 ⟨f d, Finset.mem_univ _, rfl⟩, ?_⟩
    have hex : ∃ d', orbitLabel (f * g * f⁻¹) d' = orbitLabel (f * g * f⁻¹) (f d) := ⟨f d, rfl⟩
    simp only [hex, ↓reduceDIte]
    have h3 := hex.choose_spec
    rw [← Sweep.perm_apply_inv_self f hex.choose] at h3
    exact (orbitLabel_conj_eq_iff f g (f⁻¹ hex.choose) d).1 h3

private theorem testBit_one_succ (k : ℕ) : (1 : ℕ).testBit (k + 1) = false :=
  Nat.testBit_eq_false_of_lt (by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega)

private theorem testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · simp only [decide_eq_true h, Bool.true_and]
    cases hsub : b - a with
    | zero =>
      have : a = b := by omega
      simp [this]
    | succ k =>
      have : a ≠ b := by omega
      simp [this, testBit_one_succ]
  · have : a ≠ b := by omega
    simp [h, this]

private theorem dartCode_lt (d : Dart E) : dartCode d < 2 * E := by
  rcases d with ⟨e, b⟩
  unfold dartCode
  cases b
  · simp
  · simp; omega

private theorem dartReachStep_testBit (σ : Equiv.Perm (Dart E)) (m k : ℕ) :
    (dartReachStep σ m).testBit k = true ↔
      m.testBit k = true ∨
        ∃ d : Dart E, m.testBit (dartCode d) = true ∧
          (k = dartCode (σ d) ∨ k = dartCode (oppositeDart d)) := by
  unfold dartReachStep
  suffices ∀ (l : List (Dart E)) (acc : ℕ),
      (l.foldl (fun acc d =>
        if m.testBit (dartCode d) then
          acc ||| 1 <<< dartCode (σ d) ||| 1 <<< dartCode (oppositeDart d)
        else acc) acc).testBit k = true ↔
        acc.testBit k = true ∨
          ∃ d ∈ l, m.testBit (dartCode d) = true ∧
            (k = dartCode (σ d) ∨ k = dartCode (oppositeDart d)) by
    simpa [mem_allDarts] using this (allDarts E) m
  intro l
  induction l with
  | nil => intro acc; simp
  | cons d l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hm : m.testBit (dartCode d) = true
    · simp only [hm, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft,
        decide_eq_true_eq]
      constructor
      · rintro (((h | h) | h) | ⟨d', hd', hm', hk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, Or.inl rfl, hm, Or.inl h.symm⟩
        · exact Or.inr ⟨d, Or.inl rfl, hm, Or.inr h.symm⟩
        · exact Or.inr ⟨d', Or.inr hd', hm', hk⟩
      · rintro (h | ⟨d', rfl | hd', hm', hk⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases hk with rfl | rfl
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨d', hd', hm', hk⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨d', hd', hm', hk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d', Or.inr hd', hm', hk⟩
      · rintro (h | ⟨d', rfl | hd', hm', hk⟩)
        · exact Or.inl h
        · exact absurd hm' hm
        · exact Or.inr ⟨d', hd', hm', hk⟩

private inductive DartStep (σ : Equiv.Perm (Dart E)) : Dart E → Dart E → Prop where
  | sigma (d : Dart E) : DartStep σ d (σ d)
  | alpha (d : Dart E) : DartStep σ d (oppositeDart d)

private theorem dartStep_symm (σ : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E)
    (h : DartStep σ d₁ d₂) : Relation.ReflTransGen (DartStep σ) d₂ d₁ := by
  cases h with
  | sigma =>
    have hfin : ∃ p > 0, σ^[p] d₁ = d₁ := by
      have hcard : Fintype.card (Dart E) < Fintype.card (Fin (2 * E + 1)) := by
        simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (2 * E + 1) => σ^[r.val] d₁) hcard
      by_cases hlt : i.val < j.val
      · refine ⟨j.val - i.val, by omega, ?_⟩
        exact (σ.bijective.iterate i.val).injective (by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)
      · refine ⟨i.val - j.val, by omega, ?_⟩
        exact (σ.bijective.iterate j.val).injective (by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]; exact heq)
    obtain ⟨p, hp, hpd⟩ := hfin
    have hiter : ∀ k a, Relation.ReflTransGen (DartStep σ) a (σ^[k] a) := by
      intro k
      induction k with
      | zero => intro a; exact .refl
      | succ k ih =>
        intro a
        rw [Function.iterate_succ_apply']
        exact .tail (ih a) (DartStep.sigma _)
    have hback : σ^[p - 1] (σ d₁) = d₁ := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      exact hpd
    nth_rw 2 [← hback]
    exact hiter (p - 1) (σ d₁)
  | alpha =>
    refine Relation.ReflTransGen.single ?_
    have : d₁ = oppositeDart (oppositeDart d₁) := by rcases d₁ with ⟨e, b⟩; simp [oppositeDart]
    nth_rw 2 [this]
    exact DartStep.alpha (oppositeDart d₁)

private def dartMaskSet (m : ℕ) : Finset (Dart E) :=
  Finset.univ.filter fun d => m.testBit (dartCode d) = true

private def dartStepFinset (σ : Equiv.Perm (Dart E)) (S : Finset (Dart E)) : Finset (Dart E) :=
  S ∪ S.image σ ∪ S.image oppositeDart

private theorem dartMaskSet_step (σ : Equiv.Perm (Dart E)) (m : ℕ) :
    dartMaskSet (dartReachStep σ m) = dartStepFinset σ (dartMaskSet m) := by
  ext d
  simp only [dartMaskSet, dartStepFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image, dartReachStep_testBit]
  constructor
  · rintro (h | ⟨d', hd', hst | hst⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨d', hd', (dartCode_injective hst).symm⟩)
    · exact Or.inr ⟨d', hd', (dartCode_injective hst).symm⟩
  · rintro ((h | ⟨d', hd', rfl⟩) | ⟨d', hd', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d', hd', Or.inl rfl⟩
    · exact Or.inr ⟨d', hd', Or.inr rfl⟩

private theorem dartMaskSet_iter (σ : Equiv.Perm (Dart E)) (m : ℕ) :
    ∀ n, dartMaskSet (iterN (dartReachStep σ) n m) = (dartStepFinset σ)^[n] (dartMaskSet m)
  | 0 => rfl
  | n + 1 => by
    rw [iterN_nat_eq_iterate, Function.iterate_succ_apply', ← iterN_nat_eq_iterate,
      dartMaskSet_step, dartMaskSet_iter σ m n, Function.iterate_succ_apply']

private theorem isDartConnected_iff (hE : 0 < E) (σ : Equiv.Perm (Dart E)) :
    isDartConnected σ = true ↔ ∀ d₁ d₂ : Dart E, Relation.ReflTransGen (DartStep σ) d₁ d₂ := by
  let d0 : Dart E := (⟨0, hE⟩, false)
  have hcode0 : dartCode d0 = 0 := by simp [d0, dartCode]
  have hmask1 : dartMaskSet (E := E) 1 = {d0} := by
    ext d
    simp only [dartMaskSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : dartCode d = 0 := by
        cases hc : dartCode d with
        | zero => rfl
        | succ k => rw [hc, testBit_one_succ] at h; exact absurd h (by decide)
      exact dartCode_injective (h0.trans hcode0.symm)
    · rintro rfl; simp [hcode0]
  have hcardU : (Finset.univ : Finset (Dart E)).card = 2 * E := by
    simp [Dart, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hstab : dartStepFinset σ ((dartStepFinset σ)^[2 * E] {d0}) =
      (dartStepFinset σ)^[2 * E] {d0} := by
    rw [← hcardU]
    exact finset_iter_stabilizes Finset.univ (dartStepFinset σ)
      (fun S x hx => Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hx))))
      (fun _ _ => Finset.subset_univ _) {d0} (Finset.subset_univ _)
  have hmem_iff : ∀ d : Dart E,
      d ∈ (dartStepFinset σ)^[2 * E] {d0} ↔ Relation.ReflTransGen (DartStep σ) d0 d := by
    intro d
    constructor
    · suffices ∀ n, ∀ x ∈ (dartStepFinset σ)^[n] {d0}, Relation.ReflTransGen (DartStep σ) d0 x from
        this (2 * E) d
      intro n
      induction n with
      | zero => intro x hx; simp at hx; subst hx; exact .refl
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [dartStepFinset, Finset.mem_union, Finset.mem_image] at hx
        rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
        · exact ih x hx
        · exact .tail (ih y hy) (DartStep.sigma y)
        · exact .tail (ih y hy) (DartStep.alpha y)
    · intro hrt
      induction hrt with
      | refl =>
        suffices ∀ n, d0 ∈ (dartStepFinset σ)^[n] {d0} from this (2 * E)
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl ih)))
      | @tail y _ _ hst ih =>
        rw [← hstab]
        cases hst with
        | sigma => exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨y, ih, rfl⟩))))
        | alpha => exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨y, ih, rfl⟩))
  have hbound : ∀ n m, (∀ k ≥ 2 * E, m.testBit k = false) →
      ∀ k ≥ 2 * E, (iterN (dartReachStep σ) n m).testBit k = false := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro m hm k hk
      apply ih
      intro j hj
      by_contra hne
      have ht : (dartReachStep σ m).testBit j = true := by
        cases h : (dartReachStep σ m).testBit j <;> simp_all
      rcases (dartReachStep_testBit σ m j).1 ht with h | ⟨d, _, hd | hd⟩
      · exact absurd h (by rw [hm j hj]; decide)
      · have := dartCode_lt (σ d); omega
      · have := dartCode_lt (oppositeDart d); omega
      exact hk
  have hm1 : ∀ k ≥ 2 * E, (1 : ℕ).testBit k = false := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    cases k with
    | zero => exact absurd rfl hk0
    | succ j => exact testBit_one_succ j
  have hfull_eq : ∀ m : ℕ, (∀ k ≥ 2 * E, m.testBit k = false) →
      (m = 2 ^ (2 * E) - 1 ↔ dartMaskSet (E := E) m = Finset.univ) := by
    intro m hm
    constructor
    · rintro rfl
      ext d
      simp only [dartMaskSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (dartCode_lt d)
    · intro huniv
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 2 * E
      · let d : Dart E := Sweep.dartOfCode hE k
        have hdk : dartCode d = k := by
          unfold d dartCode Sweep.dartOfCode
          have hdiv : k / 2 < E := by omega
          simp only [Nat.mod_eq_of_lt hdiv]
          by_cases hm' : k % 2 = 1
          · simp only [hm', decide_true, Bool.toNat_true]; omega
          · simp only [hm', decide_false, Bool.toNat_false]; omega
        have hd_mem : d ∈ dartMaskSet (E := E) m := by rw [huniv]; exact Finset.mem_univ d
        simp only [dartMaskSet, Finset.mem_filter, Finset.mem_univ, true_and, hdk] at hd_mem
        rw [hd_mem, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
      · rw [hm k (by omega)]
        have hlt : 2 ^ (2 * E) - 1 < 2 ^ k :=
          lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
            (Nat.pow_le_pow_right (by omega) (by omega))
        exact (Nat.testBit_eq_false_of_lt hlt).symm
  unfold isDartConnected
  simp only [beq_iff_eq]
  rw [hfull_eq _ (hbound (2 * E) 1 hm1), dartMaskSet_iter, hmask1]
  constructor
  · intro huniv d₁ d₂
    have h01 : Relation.ReflTransGen (DartStep σ) d0 d₁ :=
      (hmem_iff d₁).1 (by rw [huniv]; exact Finset.mem_univ _)
    have h02 : Relation.ReflTransGen (DartStep σ) d0 d₂ :=
      (hmem_iff d₂).1 (by rw [huniv]; exact Finset.mem_univ _)
    have h10 : Relation.ReflTransGen (DartStep σ) d₁ d0 := by
      induction h01 with
      | refl => exact .refl
      | tail _ hst ih => exact .trans (dartStep_symm σ _ _ hst) ih
    exact h10.trans h02
  · intro hall
    ext d
    simp only [Finset.mem_univ, iff_true]
    exact (hmem_iff d).2 (hall d0 d)

private theorem isDartConnected_conj (hE : 0 < E) {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (σ : Equiv.Perm (Dart E)) :
    isDartConnected (f * σ * f⁻¹) = isDartConnected σ := by
  have hstep : ∀ d₁ d₂, DartStep σ d₁ d₂ → DartStep (f * σ * f⁻¹) (f d₁) (f d₂) := by
    intro d₁ d₂ h
    cases h with
    | sigma =>
      have : f (σ d₁) = (f * σ * f⁻¹) (f d₁) := by
        simp [Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
      rw [this]; exact DartStep.sigma (f d₁)
    | alpha =>
      rw [hf d₁]; exact DartStep.alpha (f d₁)
  have hrt : ∀ d₁ d₂, Relation.ReflTransGen (DartStep σ) d₁ d₂ →
      Relation.ReflTransGen (DartStep (f * σ * f⁻¹)) (f d₁) (f d₂) := by
    intro d₁ d₂ h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact .tail ih (hstep _ _ hst)
  have hinv_f : CommutesAlpha f⁻¹ := by
    intro d; apply f.injective; rw [Sweep.perm_apply_inv_self, hf, Sweep.perm_apply_inv_self]
  have hrt_inv : ∀ d₁ d₂, Relation.ReflTransGen (DartStep (f * σ * f⁻¹)) d₁ d₂ →
      Relation.ReflTransGen (DartStep σ) (f⁻¹ d₁) (f⁻¹ d₂) := by
    intro d₁ d₂ h
    induction h with
    | refl => exact .refl
    | @tail y _ _ hst ih =>
      apply Relation.ReflTransGen.tail ih
      cases hst with
      | sigma =>
        have : f⁻¹ ((f * σ * f⁻¹) y) = σ (f⁻¹ y) := by
          simp [Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
        rw [this]; exact DartStep.sigma (f⁻¹ y)
      | alpha =>
        rw [hinv_f y]; exact DartStep.alpha (f⁻¹ y)
  cases hL : isDartConnected (f * σ * f⁻¹) <;> cases hR : isDartConnected σ
  · rfl
  · exfalso
    have := (isDartConnected_iff hE σ).1 hR
    have hT : isDartConnected (f * σ * f⁻¹) = true := (isDartConnected_iff hE _).2 fun d₁ d₂ => by
      have h := hrt (f⁻¹ d₁) (f⁻¹ d₂) (this _ _)
      simpa [Sweep.perm_apply_inv_self] using h
    exact Bool.false_ne_true (hL.symm.trans hT)
  · exfalso
    have := (isDartConnected_iff hE _).1 hL
    have hT : isDartConnected σ = true := (isDartConnected_iff hE σ).2 fun d₁ d₂ => by
      have h := hrt_inv (f d₁) (f d₂) (this _ _)
      simpa [Sweep.perm_inv_apply_self] using h
    exact Bool.false_ne_true (hR.symm.trans hT)
  · rfl

private def edgePerm {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) : Equiv.Perm (Fin E) where
  toFun e := (f (e, false)).1
  invFun e := (f⁻¹ (e, false)).1
  left_inv e := by
    dsimp only
    have h0 : f⁻¹ (f (e, false)) = (e, false) := Sweep.perm_inv_apply_self f (e, false)
    obtain ⟨e', b, hfe⟩ : ∃ e' b, f (e, false) = (e', b) := ⟨(f (e, false)).1, (f (e, false)).2, rfl⟩
    rw [hfe] at h0 ⊢
    dsimp only
    cases b
    · exact congrArg Prod.fst h0
    · have h1 : f⁻¹ (e', false) = oppositeDart (f⁻¹ (e', true)) := by
        apply f.injective
        rw [Sweep.perm_apply_inv_self, hf, Sweep.perm_apply_inv_self]
        rfl
      rw [h1, h0]; rfl
  right_inv e := by
    dsimp only
    have h0 : f (f⁻¹ (e, false)) = (e, false) := Sweep.perm_apply_inv_self f (e, false)
    obtain ⟨e', b, hfe⟩ : ∃ e' b, f⁻¹ (e, false) = (e', b) := ⟨(f⁻¹ (e, false)).1, (f⁻¹ (e, false)).2, rfl⟩
    rw [hfe] at h0 ⊢
    dsimp only
    cases b
    · exact congrArg Prod.fst h0
    · have h1 : f (e', false) = oppositeDart (f (e', true)) := by
        rw [← hf (e', true)]; rfl
      rw [h1, h0]; rfl

private theorem edgePerm_fst {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) (d : Dart E) :
    (f d).1 = edgePerm hf d.1 := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · change (f (oppositeDart (e, false))).1 = (f (e, false)).1
    rw [hf]; rfl

private theorem edgePerm_symm_fst {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) (d : Dart E) :
    (f⁻¹ d).1 = (edgePerm hf)⁻¹ d.1 := by
  have hinv : CommutesAlpha f⁻¹ := fun d =>
    f.injective (by rw [Sweep.perm_apply_inv_self, hf, Sweep.perm_apply_inv_self])
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · change (f⁻¹ (oppositeDart (e, false))).1 = (f⁻¹ (e, false)).1
    rw [hinv]; rfl

private theorem edgePerm_pair {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) (e : Fin E) :
    (f (e, false) = (edgePerm hf e, false) ∧ f (e, true) = (edgePerm hf e, true)) ∨
    (f (e, false) = (edgePerm hf e, true) ∧ f (e, true) = (edgePerm hf e, false)) := by
  have hf0 : (f (e, false)).1 = edgePerm hf e := edgePerm_fst hf (e, false)
  obtain ⟨e', b, h0⟩ : ∃ e' b, f (e, false) = (e', b) := ⟨(f (e, false)).1, (f (e, false)).2, rfl⟩
  have he' : e' = edgePerm hf e := by rw [← hf0, h0]
  subst he'
  have h1 : f (e, true) = (edgePerm hf e, !b) := by
    change f (oppositeDart (e, false)) = _; rw [hf, h0]; rfl
  cases b
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩

private theorem edgePerm_pair_inv {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) (e' : Fin E) :
    (f ((edgePerm hf)⁻¹ e', false) = (e', false) ∧ f ((edgePerm hf)⁻¹ e', true) = (e', true)) ∨
    (f ((edgePerm hf)⁻¹ e', false) = (e', true) ∧ f ((edgePerm hf)⁻¹ e', true) = (e', false)) := by
  simpa [Sweep.perm_apply_inv_self (edgePerm hf) e'] using edgePerm_pair hf ((edgePerm hf)⁻¹ e')

private theorem vertexReachStep_testBit (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m v : ℕ) :
    (vertexReachStep σ ok m).testBit v = true ↔
      m.testBit v = true ∨
        ∃ e : Fin E, ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) ∧
          (v = vertexOf σ (e, false) ∨ v = vertexOf σ (e, true)) := by
  unfold vertexReachStep
  suffices ∀ (l : List (Fin E)) (acc : ℕ),
      (l.foldl (fun acc e =>
        if ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true))) then
          acc ||| 1 <<< vertexOf σ (e, false) ||| 1 <<< vertexOf σ (e, true)
        else acc) acc).testBit v = true ↔
        acc.testBit v = true ∨
          ∃ e ∈ l, ok e = true ∧
            (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) ∧
            (v = vertexOf σ (e, false) ∨ v = vertexOf σ (e, true)) by
    simpa [List.mem_finRange] using this (List.finRange E) m
  intro l
  induction l with
  | nil => intro acc; simp
  | cons e l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hcond : (ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true)))) = true
    · have hcond' : ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) := by
        simpa [Bool.and_eq_true, Bool.or_eq_true] using hcond
      simp only [hcond, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft,
        decide_eq_true_eq]
      constructor
      · rintro (((h | h) | h) | ⟨e', he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inl h.symm⟩
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inr h.symm⟩
        · exact Or.inr ⟨e', Or.inr he', ho', hm', hv'⟩
      · rintro (h | ⟨e', rfl | he', ho', hm', hv'⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases hv' with rfl | rfl
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨e', he', ho', hm', hv'⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨e', he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e', Or.inr he', ho', hm', hv'⟩
      · rintro (h | ⟨e', rfl | he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exfalso
          apply hcond
          simp [Bool.or_eq_true, ho', hm']
        · exact Or.inr ⟨e', he', ho', hm', hv'⟩

private def VAdj (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (u v : ℕ) : Prop :=
  ∃ e : Fin E, ok e = true ∧
    (u = vertexOf σ (e, false) ∧ v = vertexOf σ (e, true) ∨
     u = vertexOf σ (e, true) ∧ v = vertexOf σ (e, false))

private instance (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (u v : ℕ) :
    Decidable (VAdj σ ok u v) :=
  inferInstanceAs (Decidable (∃ e : Fin E, ok e = true ∧
    (u = vertexOf σ (e, false) ∧ v = vertexOf σ (e, true) ∨
     u = vertexOf σ (e, true) ∧ v = vertexOf σ (e, false))))

private theorem vAdj_symm (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) {u v : ℕ}
    (h : VAdj σ ok u v) : VAdj σ ok v u := by
  rcases h with ⟨e, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, ho, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, ho, Or.inl ⟨rfl, rfl⟩⟩

private theorem vertexOf_lt (σ : Equiv.Perm (Dart E)) (d : Dart E) : vertexOf σ d < 2 * E :=
  lt_of_le_of_lt (orbitMinAux_le (⇑σ) (2 * E) d (dartCode d)) (dartCode_lt d)

private def vMaskSet (E m : ℕ) : Finset ℕ :=
  (Finset.range (2 * E)).filter fun v => m.testBit v = true

private def vStepFinset (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool)
    (S : Finset ℕ) : Finset ℕ :=
  S ∪ (Finset.range (2 * E)).filter fun v => ∃ u ∈ S, VAdj σ ok u v

private theorem vMaskSet_step (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m : ℕ) :
    vMaskSet E (vertexReachStep σ ok m) = vStepFinset σ ok (vMaskSet E m) := by
  ext v
  rw [vStepFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  simp only [vMaskSet, Finset.mem_filter, Finset.mem_range, vertexReachStep_testBit]
  constructor
  · rintro ⟨hvlt, h | ⟨e, ho, hm', hv'⟩⟩
    · exact Or.inl ⟨hvlt, h⟩
    · rcases hm' with hm0 | hm1 <;> rcases hv' with rfl | rfl
      · exact Or.inl ⟨hvlt, hm0⟩
      · exact Or.inr ⟨hvlt, vertexOf σ (e, false), ⟨vertexOf_lt σ _, hm0⟩, e, ho, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hvlt, vertexOf σ (e, true), ⟨vertexOf_lt σ _, hm1⟩, e, ho, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hvlt, hm1⟩
  · rintro (⟨hvlt, h⟩ | ⟨hvlt, u, ⟨_, hu⟩, e, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨hvlt, Or.inl h⟩
    · exact ⟨hvlt, Or.inr ⟨e, ho, Or.inl hu, Or.inr rfl⟩⟩
    · exact ⟨hvlt, Or.inr ⟨e, ho, Or.inr hu, Or.inl rfl⟩⟩

private theorem vMaskSet_iter (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m : ℕ) :
    ∀ n, vMaskSet E (iterN (vertexReachStep σ ok) n m) = (vStepFinset σ ok)^[n] (vMaskSet E m)
  | 0 => rfl
  | n + 1 => by
    rw [iterN_nat_eq_iterate, Function.iterate_succ_apply', ← iterN_nat_eq_iterate,
      vMaskSet_step σ ok, vMaskSet_iter σ ok m n, Function.iterate_succ_apply']

private theorem connectsVertices_iff (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (vs : List ℕ)
    (hvs : ∀ v ∈ vs, v < 2 * E) :
    connectsVertices σ ok vs = true ↔
      ∀ u ∈ vs, ∀ v ∈ vs, Relation.ReflTransGen (VAdj σ ok) u v := by
  cases vs with
  | nil => simp [connectsVertices]
  | cons u₀ rest =>
    have hu₀ : u₀ < 2 * E := hvs u₀ (List.mem_cons_self ..)
    have hmask0 : vMaskSet E (1 <<< u₀) = {u₀} := by
      ext v
      simp only [vMaskSet, Finset.mem_filter, Finset.mem_range, testBit_one_shiftLeft,
        decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨hu₀, rfl⟩
    have hstab : vStepFinset σ ok ((vStepFinset σ ok)^[2 * E] {u₀}) =
        (vStepFinset σ ok)^[2 * E] {u₀} := by
      have hcard : (Finset.range (2 * E)).card = 2 * E := Finset.card_range _
      rw [← hcard]
      exact finset_iter_stabilizes (Finset.range (2 * E)) (vStepFinset σ ok)
        (fun S x hx => Finset.mem_union.2 (Or.inl hx))
        (fun S hS x hx => by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hS hx
          · exact (Finset.mem_filter.1 hx).1)
        {u₀} (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hu₀))
    have hmem_iff : ∀ v < 2 * E,
        v ∈ (vStepFinset σ ok)^[2 * E] {u₀} ↔ Relation.ReflTransGen (VAdj σ ok) u₀ v := by
      intro v hv
      constructor
      · suffices ∀ n, ∀ x ∈ (vStepFinset σ ok)^[n] {u₀}, Relation.ReflTransGen (VAdj σ ok) u₀ x from
          this (2 * E) v
        intro n
        induction n with
        | zero => intro x hx; simp at hx; subst hx; exact .refl
        | succ n ih =>
          intro x hx
          rw [Function.iterate_succ_apply'] at hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact ih x hx
          · obtain ⟨_, u, hu, hadj⟩ := Finset.mem_filter.1 hx
            exact .tail (ih u hu) hadj
      · intro hrt
        induction hrt with
        | refl =>
          suffices ∀ n, u₀ ∈ (vStepFinset σ ok)^[n] {u₀} from this (2 * E)
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact Finset.mem_union.2 (Or.inl ih)
        | @tail w z _ hst ih =>
          have hz : z < 2 * E := by
            rcases hst with ⟨e, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact vertexOf_lt σ _
          rw [← hstab]
          exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 hz, w, ih (by
            rcases hst with ⟨e, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact vertexOf_lt σ _), hst⟩))
    unfold connectsVertices
    simp only [List.all_eq_true]
    have hbit : ∀ v ∈ u₀ :: rest,
        (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)).testBit v = true ↔
          Relation.ReflTransGen (VAdj σ ok) u₀ v := by
      intro v hv
      have hvlt := hvs v hv
      have h1 : v ∈ vMaskSet E (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)) ↔
          (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)).testBit v = true := by
        simp [vMaskSet, hvlt]
      rw [← h1, vMaskSet_iter σ ok, hmask0, hmem_iff v hvlt]
    have hsymm : ∀ a b, Relation.ReflTransGen (VAdj σ ok) a b →
        Relation.ReflTransGen (VAdj σ ok) b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | @tail _ _ _ hst ih => exact .trans (.single (vAdj_symm σ ok hst)) ih
    constructor
    · intro h u hu v hv
      exact (hsymm u₀ u ((hbit u hu).1 (h u hu))).trans ((hbit v hv).1 (h v hv))
    · intro hall v hv
      exact (hbit v hv).2 (hall u₀ (List.mem_cons_self ..) v hv)

private theorem vertexIds_mem_iff (σ : Equiv.Perm (Dart E)) (v : ℕ) :
    v ∈ vertexIds σ ↔ ∃ d : Dart E, vertexOf σ d = v := by
  unfold vertexIds
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨d, ⟨_, hv⟩, rfl⟩; exact ⟨d, hv⟩
  · rintro ⟨d, rfl⟩
    rcases orbitMinAux_mem (⇑σ) (2 * E) d (dartCode d) with hm | ⟨k, _, hm⟩
    · exact ⟨d, ⟨mem_allDarts d, hm⟩, hm.symm⟩
    · refine ⟨σ^[k] d, ⟨mem_allDarts _, ?_⟩, ?_⟩
      · have heq : vertexOf σ (σ^[k] d) = vertexOf σ d :=
          ((orbitLabel_eq_iff_same_orbit σ d (σ^[k] d)).2 ⟨k, rfl⟩).symm
        exact heq.trans hm
      · exact hm.symm

private theorem vertexIds_lt (σ : Equiv.Perm (Dart E)) {v : ℕ} (hv : v ∈ vertexIds σ) :
    v < 2 * E := by
  obtain ⟨d, rfl⟩ := (vertexIds_mem_iff σ v).1 hv
  exact vertexOf_lt σ d

private theorem connectsVertices_conj {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) :
    connectsVertices (f * σ * f⁻¹) (fun e => ok ((edgePerm hf)⁻¹ e)) (vertexIds (f * σ * f⁻¹)) =
      connectsVertices σ ok (vertexIds σ) := by
  let σ' := f * σ * f⁻¹
  let ok' : Fin E → Bool := fun e => ok ((edgePerm hf)⁻¹ e)
  have hstep_fwd : ∀ d₁ d₂, VAdj σ ok (vertexOf σ d₁) (vertexOf σ d₂) →
      VAdj σ' ok' (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) := by
    intro d₁ d₂ ⟨e, ho, h⟩
    refine ⟨edgePerm hf e, by simpa [ok', Sweep.perm_inv_apply_self] using ho, ?_⟩
    have hpair := edgePerm_pair hf e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := (vertexOf_conj_eq_iff f σ d₁ (e, false)).2 h1
      have h2' := (vertexOf_conj_eq_iff f σ d₂ (e, true)).2 h2
      rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [hp0] at h1'; rw [hp1] at h2'; exact Or.inl ⟨h1', h2'⟩
      · rw [hp0] at h1'; rw [hp1] at h2'; exact Or.inr ⟨h1', h2'⟩
    · have h1' := (vertexOf_conj_eq_iff f σ d₁ (e, true)).2 h1
      have h2' := (vertexOf_conj_eq_iff f σ d₂ (e, false)).2 h2
      rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [hp1] at h1'; rw [hp0] at h2'; exact Or.inr ⟨h1', h2'⟩
      · rw [hp1] at h1'; rw [hp0] at h2'; exact Or.inl ⟨h1', h2'⟩
  have hstep_bwd : ∀ d₁ d₂, VAdj σ' ok' (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) →
      VAdj σ ok (vertexOf σ d₁) (vertexOf σ d₂) := by
    intro d₁ d₂ ⟨e', ho', h⟩
    let e := (edgePerm hf)⁻¹ e'
    refine ⟨e, ho', ?_⟩
    have hpair := edgePerm_pair_inv hf e'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [← hp0] at h1; rw [← hp1] at h2
        exact Or.inl ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
      · rw [← hp1] at h1; rw [← hp0] at h2
        exact Or.inr ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
    · rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [← hp1] at h1; rw [← hp0] at h2
        exact Or.inr ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
      · rw [← hp0] at h1; rw [← hp1] at h2
        exact Or.inl ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
  have hrt_fwd : ∀ d₁ d₂, Relation.ReflTransGen (VAdj σ ok) (vertexOf σ d₁) (vertexOf σ d₂) →
      Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) := by
    intro d₁ d₂ h
    have hgen : ∀ u v, Relation.ReflTransGen (VAdj σ ok) u v →
        ∀ a b, vertexOf σ a = u → vertexOf σ b = v →
          Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f a)) (vertexOf σ' (f b)) := by
      intro u v hr
      induction hr with
      | refl =>
        intro a b ha hb
        rw [(vertexOf_conj_eq_iff f σ a b).2 (ha.trans hb.symm)]
      | @tail w z _ hst ih =>
        intro a b ha hb
        have hexw : ∃ c, vertexOf σ c = w := by
          rcases hst with ⟨e, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> exact ⟨_, h1.symm⟩
        obtain ⟨c, hc⟩ := hexw
        exact .tail (ih a c ha hc) (hstep_fwd c b (by rw [hc, hb]; exact hst))
    exact hgen _ _ h d₁ d₂ rfl rfl
  have hrt_bwd : ∀ d₁ d₂, Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) →
      Relation.ReflTransGen (VAdj σ ok) (vertexOf σ d₁) (vertexOf σ d₂) := by
    intro d₁ d₂ h
    have hgen : ∀ u v, Relation.ReflTransGen (VAdj σ' ok') u v →
        ∀ a b, vertexOf σ' (f a) = u → vertexOf σ' (f b) = v →
          Relation.ReflTransGen (VAdj σ ok) (vertexOf σ a) (vertexOf σ b) := by
      intro u v hr
      induction hr with
      | refl =>
        intro a b ha hb
        rw [(vertexOf_conj_eq_iff f σ a b).1 (ha.trans hb.symm)]
      | @tail w z _ hst ih =>
        intro a b ha hb
        have hexw : ∃ c, vertexOf σ' (f c) = w := by
          rcases hst with ⟨e', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact ⟨f⁻¹ (e', false), by rw [Sweep.perm_apply_inv_self]; exact h1.symm⟩
          · exact ⟨f⁻¹ (e', true), by rw [Sweep.perm_apply_inv_self]; exact h1.symm⟩
        obtain ⟨c, hc⟩ := hexw
        exact .tail (ih a c ha hc) (hstep_bwd c b (by rw [hc, hb]; exact hst))
    exact hgen _ _ h d₁ d₂ rfl rfl
  cases hL : connectsVertices σ' ok' (vertexIds σ') <;> cases hR : connectsVertices σ ok (vertexIds σ)
  · rfl
  · exfalso
    have hR' := (connectsVertices_iff σ ok (vertexIds σ) (fun _ h => vertexIds_lt σ h)).1 hR
    have hT : connectsVertices σ' ok' (vertexIds σ') = true :=
      (connectsVertices_iff σ' ok' (vertexIds σ') (fun _ h => vertexIds_lt σ' h)).2 fun u hu v hv => by
        obtain ⟨d₁, rfl⟩ := (vertexIds_mem_iff σ' u).1 hu
        obtain ⟨d₂, rfl⟩ := (vertexIds_mem_iff σ' v).1 hv
        have := hrt_fwd (f⁻¹ d₁) (f⁻¹ d₂) (hR' _ ((vertexIds_mem_iff σ _).2 ⟨_, rfl⟩)
          _ ((vertexIds_mem_iff σ _).2 ⟨_, rfl⟩))
        simpa [Sweep.perm_apply_inv_self] using this
    exact Bool.false_ne_true (hL.symm.trans hT)
  · exfalso
    have hL' := (connectsVertices_iff σ' ok' (vertexIds σ') (fun _ h => vertexIds_lt σ' h)).1 hL
    have hT : connectsVertices σ ok (vertexIds σ) = true :=
      (connectsVertices_iff σ ok (vertexIds σ) (fun _ h => vertexIds_lt σ h)).2 fun u hu v hv => by
        obtain ⟨d₁, rfl⟩ := (vertexIds_mem_iff σ u).1 hu
        obtain ⟨d₂, rfl⟩ := (vertexIds_mem_iff σ v).1 hv
        exact hrt_bwd d₁ d₂ (hL' _ ((vertexIds_mem_iff σ' _).2 ⟨_, rfl⟩)
          _ ((vertexIds_mem_iff σ' _).2 ⟨_, rfl⟩))
    exact Bool.false_ne_true (hR.symm.trans hT)
  · rfl

private theorem connectsVertices_del_conj {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (σ : Equiv.Perm (Dart E)) (d₀ : Dart E) :
    connectsVertices (f * σ * f⁻¹)
      (fun e => vertexOf (f * σ * f⁻¹) (e, false) != vertexOf (f * σ * f⁻¹) (f d₀) &&
        vertexOf (f * σ * f⁻¹) (e, true) != vertexOf (f * σ * f⁻¹) (f d₀))
      ((vertexIds (f * σ * f⁻¹)).filter (· != vertexOf (f * σ * f⁻¹) (f d₀))) =
    connectsVertices σ
      (fun e => vertexOf σ (e, false) != vertexOf σ d₀ &&
        vertexOf σ (e, true) != vertexOf σ d₀)
      ((vertexIds σ).filter (· != vertexOf σ d₀)) := by
  let σ' := f * σ * f⁻¹
  let ok : Fin E → Bool := fun e => vertexOf σ (e, false) != vertexOf σ d₀ &&
    vertexOf σ (e, true) != vertexOf σ d₀
  let ok' : Fin E → Bool := fun e => vertexOf σ' (e, false) != vertexOf σ' (f d₀) &&
    vertexOf σ' (e, true) != vertexOf σ' (f d₀)
  have hok_eq : ∀ e : Fin E, ok' (edgePerm hf e) = ok e := by
    intro e
    have hpair := edgePerm_pair hf e
    have hb0 : (vertexOf σ' (f (e, false)) != vertexOf σ' (f d₀)) =
        (vertexOf σ (e, false) != vertexOf σ d₀) := by
      by_cases h : vertexOf σ (e, false) = vertexOf σ d₀
      · have h' := (vertexOf_conj_eq_iff f σ (e, false) d₀).2 h
        change (vertexOf (f * σ * f⁻¹) (f (e, false)) != vertexOf (f * σ * f⁻¹) (f d₀)) = _
        rw [h, h']; simp
      · have h' : vertexOf σ' (f (e, false)) ≠ vertexOf σ' (f d₀) :=
          fun heq => h ((vertexOf_conj_eq_iff f σ (e, false) d₀).1 heq)
        rw [bne_iff_ne.2 h', bne_iff_ne.2 h]
    have hb1 : (vertexOf σ' (f (e, true)) != vertexOf σ' (f d₀)) =
        (vertexOf σ (e, true) != vertexOf σ d₀) := by
      by_cases h : vertexOf σ (e, true) = vertexOf σ d₀
      · have h' := (vertexOf_conj_eq_iff f σ (e, true) d₀).2 h
        change (vertexOf (f * σ * f⁻¹) (f (e, true)) != vertexOf (f * σ * f⁻¹) (f d₀)) = _
        rw [h, h']; simp
      · have h' : vertexOf σ' (f (e, true)) ≠ vertexOf σ' (f d₀) :=
          fun heq => h ((vertexOf_conj_eq_iff f σ (e, true) d₀).1 heq)
        rw [bne_iff_ne.2 h', bne_iff_ne.2 h]
    rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · simp only [ok', ok, ← hp0, ← hp1, hb0, hb1]
    · simp only [ok', ok, ← hp0, ← hp1, hb0, hb1, Bool.and_comm]
  have hstep_fwd : ∀ d₁ d₂, VAdj σ ok (vertexOf σ d₁) (vertexOf σ d₂) →
      VAdj σ' ok' (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) := by
    intro d₁ d₂ ⟨e, ho, h⟩
    refine ⟨edgePerm hf e, by rw [hok_eq]; exact ho, ?_⟩
    have hpair := edgePerm_pair hf e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := (vertexOf_conj_eq_iff f σ d₁ (e, false)).2 h1
      have h2' := (vertexOf_conj_eq_iff f σ d₂ (e, true)).2 h2
      rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [hp0] at h1'; rw [hp1] at h2'; exact Or.inl ⟨h1', h2'⟩
      · rw [hp0] at h1'; rw [hp1] at h2'; exact Or.inr ⟨h1', h2'⟩
    · have h1' := (vertexOf_conj_eq_iff f σ d₁ (e, true)).2 h1
      have h2' := (vertexOf_conj_eq_iff f σ d₂ (e, false)).2 h2
      rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [hp1] at h1'; rw [hp0] at h2'; exact Or.inr ⟨h1', h2'⟩
      · rw [hp1] at h1'; rw [hp0] at h2'; exact Or.inl ⟨h1', h2'⟩
  have hstep_bwd : ∀ d₁ d₂, VAdj σ' ok' (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) →
      VAdj σ ok (vertexOf σ d₁) (vertexOf σ d₂) := by
    intro d₁ d₂ ⟨e', ho', h⟩
    let e := (edgePerm hf)⁻¹ e'
    have he' : edgePerm hf e = e' := Sweep.perm_apply_inv_self (edgePerm hf) e'
    refine ⟨e, by rw [← hok_eq, he']; exact ho', ?_⟩
    have hpair := edgePerm_pair_inv hf e'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [← hp0] at h1; rw [← hp1] at h2
        exact Or.inl ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
      · rw [← hp1] at h1; rw [← hp0] at h2
        exact Or.inr ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
    · rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
      · rw [← hp1] at h1; rw [← hp0] at h2
        exact Or.inr ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
      · rw [← hp0] at h1; rw [← hp1] at h2
        exact Or.inl ⟨(vertexOf_conj_eq_iff f σ _ _).1 h1, (vertexOf_conj_eq_iff f σ _ _).1 h2⟩
  have hrt_fwd : ∀ d₁ d₂, Relation.ReflTransGen (VAdj σ ok) (vertexOf σ d₁) (vertexOf σ d₂) →
      Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) := by
    intro d₁ d₂ h
    have hgen : ∀ u v, Relation.ReflTransGen (VAdj σ ok) u v →
        ∀ a b, vertexOf σ a = u → vertexOf σ b = v →
          Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f a)) (vertexOf σ' (f b)) := by
      intro u v hr
      induction hr with
      | refl => intro a b ha hb; rw [(vertexOf_conj_eq_iff f σ a b).2 (ha.trans hb.symm)]
      | @tail w z _ hst ih =>
        intro a b ha hb
        have hexw : ∃ c, vertexOf σ c = w := by
          rcases hst with ⟨e, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> exact ⟨_, h1.symm⟩
        obtain ⟨c, hc⟩ := hexw
        exact .tail (ih a c ha hc) (hstep_fwd c b (by rw [hc, hb]; exact hst))
    exact hgen _ _ h d₁ d₂ rfl rfl
  have hrt_bwd : ∀ d₁ d₂, Relation.ReflTransGen (VAdj σ' ok') (vertexOf σ' (f d₁)) (vertexOf σ' (f d₂)) →
      Relation.ReflTransGen (VAdj σ ok) (vertexOf σ d₁) (vertexOf σ d₂) := by
    intro d₁ d₂ h
    have hgen : ∀ u v, Relation.ReflTransGen (VAdj σ' ok') u v →
        ∀ a b, vertexOf σ' (f a) = u → vertexOf σ' (f b) = v →
          Relation.ReflTransGen (VAdj σ ok) (vertexOf σ a) (vertexOf σ b) := by
      intro u v hr
      induction hr with
      | refl => intro a b ha hb; rw [(vertexOf_conj_eq_iff f σ a b).1 (ha.trans hb.symm)]
      | @tail w z _ hst ih =>
        intro a b ha hb
        have hexw : ∃ c, vertexOf σ' (f c) = w := by
          rcases hst with ⟨e', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact ⟨f⁻¹ (e', false), by rw [Sweep.perm_apply_inv_self]; exact h1.symm⟩
          · exact ⟨f⁻¹ (e', true), by rw [Sweep.perm_apply_inv_self]; exact h1.symm⟩
        obtain ⟨c, hc⟩ := hexw
        exact .tail (ih a c ha hc) (hstep_bwd c b (by rw [hc, hb]; exact hst))
    exact hgen _ _ h d₁ d₂ rfl rfl
  have hlt1 : ∀ v ∈ (vertexIds σ').filter (· != vertexOf σ' (f d₀)), v < 2 * E :=
    fun _ h => vertexIds_lt σ' (List.mem_filter.1 h).1
  have hlt2 : ∀ v ∈ (vertexIds σ).filter (· != vertexOf σ d₀), v < 2 * E :=
    fun _ h => vertexIds_lt σ (List.mem_filter.1 h).1
  cases hL : connectsVertices σ' ok' ((vertexIds σ').filter (· != vertexOf σ' (f d₀))) <;>
    cases hR : connectsVertices σ ok ((vertexIds σ).filter (· != vertexOf σ d₀))
  · rfl
  · exfalso
    have hR' := (connectsVertices_iff σ ok _ hlt2).1 hR
    have hT : connectsVertices σ' ok' ((vertexIds σ').filter (· != vertexOf σ' (f d₀))) = true :=
      (connectsVertices_iff σ' ok' _ hlt1).2 fun u hu v hv => by
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at hu hv
        obtain ⟨d₁, rfl⟩ := (vertexIds_mem_iff σ' u).1 hu.1
        obtain ⟨d₂, rfl⟩ := (vertexIds_mem_iff σ' v).1 hv.1
        have h1 : vertexOf σ (f⁻¹ d₁) ≠ vertexOf σ d₀ := fun heq => hu.2 (by
          have h := (vertexOf_conj_eq_iff f σ (f⁻¹ d₁) d₀).2 heq
          rwa [Sweep.perm_apply_inv_self] at h)
        have h2 : vertexOf σ (f⁻¹ d₂) ≠ vertexOf σ d₀ := fun heq => hv.2 (by
          have h := (vertexOf_conj_eq_iff f σ (f⁻¹ d₂) d₀).2 heq
          rwa [Sweep.perm_apply_inv_self] at h)
        have := hrt_fwd (f⁻¹ d₁) (f⁻¹ d₂) (hR' _ (List.mem_filter.2 ⟨(vertexIds_mem_iff σ _).2 ⟨_, rfl⟩, bne_iff_ne.2 h1⟩)
          _ (List.mem_filter.2 ⟨(vertexIds_mem_iff σ _).2 ⟨_, rfl⟩, bne_iff_ne.2 h2⟩))
        simpa [Sweep.perm_apply_inv_self] using this
    exact Bool.false_ne_true (hL.symm.trans hT)
  · exfalso
    have hL' := (connectsVertices_iff σ' ok' _ hlt1).1 hL
    have hT : connectsVertices σ ok ((vertexIds σ).filter (· != vertexOf σ d₀)) = true :=
      (connectsVertices_iff σ ok _ hlt2).2 fun u hu v hv => by
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at hu hv
        obtain ⟨d₁, rfl⟩ := (vertexIds_mem_iff σ u).1 hu.1
        obtain ⟨d₂, rfl⟩ := (vertexIds_mem_iff σ v).1 hv.1
        have h1 : vertexOf σ' (f d₁) ≠ vertexOf σ' (f d₀) := fun heq => hu.2 ((vertexOf_conj_eq_iff f σ d₁ d₀).1 heq)
        have h2 : vertexOf σ' (f d₂) ≠ vertexOf σ' (f d₀) := fun heq => hv.2 ((vertexOf_conj_eq_iff f σ d₂ d₀).1 heq)
        exact hrt_bwd d₁ d₂ (hL' _ (List.mem_filter.2 ⟨(vertexIds_mem_iff σ' _).2 ⟨_, rfl⟩, bne_iff_ne.2 h1⟩)
          _ (List.mem_filter.2 ⟨(vertexIds_mem_iff σ' _).2 ⟨_, rfl⟩, bne_iff_ne.2 h2⟩))
    exact Bool.false_ne_true (hR.symm.trans hT)
  · rfl

theorem relabel_preserves_planarNonsep (hE : 0 < E) {f : Equiv.Perm (Dart E)}
    (hf : CommutesAlpha f) {σ : Equiv.Perm (Dart E)} (h : PlanarNonsep σ) :
    PlanarNonsep (f * σ * f⁻¹) := by
  unfold PlanarNonsep isPlanarNonsepB at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨hconn, heuler⟩, hloop⟩, hcut⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [isDartConnected_conj hE hf]; exact hconn
  · have hv : numVertices (f * σ * f⁻¹) = numVertices σ := by
      unfold numVertices vertexIds; simp only [List.length_map]; exact numOrbits_eq_conj f σ
    have hfc : numFaces (f * σ * f⁻¹) = numFaces σ := by
      unfold numFaces faceIds faceOf
      simp only [List.length_map, facePerm_conj hf]
      exact numOrbits_eq_conj f (facePerm σ)
    rw [hv, hfc]; exact heuler
  · unfold isLoopless at hloop ⊢
    simp only [List.all_eq_true, bne_iff_ne, ne_eq, List.mem_finRange, true_implies] at hloop ⊢
    intro e'
    let e := (edgePerm hf)⁻¹ e'
    have hpair := edgePerm_pair_inv hf e'
    rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · rw [← hp0, ← hp1]; exact fun heq => hloop e ((vertexOf_conj_eq_iff f σ _ _).1 heq)
    · rw [← hp1, ← hp0]; exact fun heq => hloop e ((vertexOf_conj_eq_iff f σ _ _).1 heq.symm)
  · unfold hasNoCutVertex at hcut ⊢
    simp only [List.all_eq_true] at hcut ⊢
    intro v hv
    obtain ⟨d, rfl⟩ := (vertexIds_mem_iff (f * σ * f⁻¹) v).1 hv
    have hd : vertexOf σ (f⁻¹ d) ∈ vertexIds σ := (vertexIds_mem_iff σ _).2 ⟨_, rfl⟩
    have hdel := connectsVertices_del_conj hf σ (f⁻¹ d)
    rw [Sweep.perm_apply_inv_self] at hdel
    rw [hdel]
    exact hcut _ hd

theorem relabel_preserves_crossings {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (X : TaitDatum E) : (X.relabel f).crossings = X.crossings := by
  unfold TaitDatum.crossings TaitDatum.relabel
  refine Finset.sum_equiv (edgePerm hf)⁻¹ (by simp) (fun e _ => ?_)
  show X.size (f⁻¹ (e, false)).1 = X.size ((edgePerm hf)⁻¹ e)
  rfl

theorem relabel_preserves_tau {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (X : TaitDatum E) : (X.relabel f).tau = X.tau := by
  unfold TaitDatum.tau weightedTauNat
  let p := edgePerm hf
  have hlab : ∀ e : Fin E, (X.relabel f).lab e = X.lab (p.symm e) := fun _ => rfl
  have hsz : ∀ e : Fin E, (X.relabel f).size e = X.size (p.symm e) := fun _ => rfl
  have hmem_symm : ∀ (T : Finset (Fin E)) (e : Fin E),
      e ∈ T.map p.symm.toEmbedding ↔ p e ∈ T := by
    intro T e
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, p.apply_symm_apply]; exact hx,
      fun h => ⟨p e, h, p.symm_apply_apply e⟩⟩
  have hmem_fwd : ∀ (T : Finset (Fin E)) (e : Fin E),
      e ∈ T.map p.toEmbedding ↔ p.symm e ∈ T := by
    intro T e
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, p.symm_apply_apply]; exact hx,
      fun h => ⟨p.symm e, h, p.apply_symm_apply e⟩⟩
  have hv : numVertices (X.relabel f).σ = numVertices X.σ := by
    unfold TaitDatum.relabel numVertices vertexIds
    simp only [List.length_map]
    exact numOrbits_eq_conj f X.σ
  refine Finset.sum_bij (fun T _ => T.map p.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    refine ⟨by simpa [hv] using hT.1, ?_⟩
    have hcon := connectsVertices_conj hf X.σ (fun e => decide (e ∈ T.map p.symm.toEmbedding))
    have hok : (fun e => decide ((edgePerm hf)⁻¹ e ∈ T.map p.symm.toEmbedding)) =
        (fun e => decide (e ∈ T)) := by
      funext e
      change decide (p.symm e ∈ T.map p.symm.toEmbedding) = decide (e ∈ T)
      exact decide_eq_decide.2 (by rw [hmem_symm, p.apply_symm_apply])
    rw [hok] at hcon
    exact hcon.symm.trans hT.2
  · intro T₁ _ T₂ _ h
    ext e
    have := Finset.ext_iff.1 h (p.symm e)
    rw [hmem_symm, hmem_symm, p.apply_symm_apply] at this
    exact this
  · intro T hT
    refine ⟨T.map p.toEmbedding, ?_, ?_⟩
    · simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨by simpa [hv] using hT.1, ?_⟩
      have hcon := connectsVertices_conj hf X.σ (fun e => decide (e ∈ T))
      have hok : (fun e => decide ((edgePerm hf)⁻¹ e ∈ T)) =
          (fun e => decide (e ∈ T.map p.toEmbedding)) := by
        funext e
        change decide (p.symm e ∈ T) = decide (e ∈ T.map p.toEmbedding)
        exact decide_eq_decide.2 (hmem_fwd T e).symm
      rw [hok] at hcon
      exact hcon.trans hT.2
    · ext e
      rw [hmem_symm, hmem_fwd, p.symm_apply_apply]
  · intro T _
    unfold treeTermNat
    refine Finset.prod_bij (fun e _ => p.symm e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      unfold isActiveBool at he ⊢
      rw [hlab] at he
      cases hle : X.lab (p.symm e) with
      | bundle =>
        simp only [hle, decide_eq_true_eq] at he ⊢
        rw [hmem_symm, p.apply_symm_apply]; exact he
      | path =>
        simp only [hle, decide_eq_true_eq] at he ⊢
        rw [hmem_symm, p.apply_symm_apply]; exact he
    · intro e₁ _ e₂ _ h; exact p.symm.injective h
    · intro e he
      refine ⟨p e, ?_, p.symm_apply_apply e⟩
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      unfold isActiveBool at he ⊢
      rw [hlab, p.symm_apply_apply]
      cases hle : X.lab e with
      | bundle =>
        simp only [hle, decide_eq_true_eq] at he ⊢
        rw [hmem_symm] at he; exact he
      | path =>
        simp only [hle, decide_eq_true_eq] at he ⊢
        rw [hmem_symm] at he; exact he
    · intro e _; exact hsz e

theorem relabel_preserves_admissible {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    {X : TaitDatum E} (h : Admissible X) : Admissible (X.relabel f) := by
  let σ' := f * X.σ * f⁻¹
  let p := edgePerm hf
  have hlab_d : ∀ d : Dart E, (X.relabel f).lab d.1 = X.lab (f⁻¹ d).1 := by
    intro d
    show X.lab (f⁻¹ (d.1, false)).1 = X.lab (f⁻¹ d).1
    rw [edgePerm_symm_fst hf d]; rfl
  have hvd : ∀ d, vertexDegree σ' (vertexOf σ' d) = vertexDegree X.σ (vertexOf X.σ (f⁻¹ d)) := by
    intro d
    have := orbit_card_eq_conj f X.σ (f⁻¹ d)
    simpa [vertexDegree, vertexOf, σ', Sweep.perm_apply_inv_self] using this
  have hfl : ∀ d, faceLength σ' (faceOf σ' d) = faceLength X.σ (faceOf X.σ (f⁻¹ d)) := by
    intro d
    have := orbit_card_eq_conj f (facePerm X.σ) (f⁻¹ d)
    simpa [faceLength, faceOf, σ', facePerm_conj hf, Sweep.perm_apply_inv_self] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfm := h.merge_free
    unfold forcedMerge at hfm ⊢
    rw [Bool.eq_false_iff] at hfm ⊢
    intro htrue
    apply hfm
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at htrue ⊢
    obtain ⟨d, _, hcase⟩ := htrue
    refine ⟨f⁻¹ d, mem_allDarts _, ?_⟩
    rcases hcase with ⟨⟨⟨hl, hb1⟩, hb2⟩, hne⟩ | ⟨⟨⟨hd, hp1⟩, hp2⟩, hne⟩
    · left
      have hfp : f⁻¹ (facePerm σ' d) = facePerm X.σ (f⁻¹ d) := by
        show f⁻¹ (facePerm (f * X.σ * f⁻¹) d) = facePerm X.σ (f⁻¹ d)
        rw [facePerm_conj hf]
        simp only [Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
      refine ⟨⟨⟨by rw [← hfl d]; exact hl, by rw [← hlab_d d]; exact hb1⟩,
        by rw [← hfp, ← hlab_d (facePerm σ' d)]; exact hb2⟩,
        fun heq => hne (f⁻¹.injective (hfp.trans heq))⟩
    · right
      have hsp : f⁻¹ (σ' d) = X.σ (f⁻¹ d) := by
        simp only [σ', Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
      refine ⟨⟨⟨by rw [← hvd d]; exact hd, by rw [← hlab_d d]; exact hp1⟩,
        by rw [← hsp, ← hlab_d (σ' d)]; exact hp2⟩,
        fun heq => hne (f⁻¹.injective (hsp.trans heq))⟩
  · intro e
    have hmin : minimumSize (X.relabel f).σ (X.relabel f).lab e = minimumSize X.σ X.lab (p⁻¹ e) := by
      change minimumSize σ' (X.relabel f).lab e = minimumSize X.σ X.lab (p⁻¹ e)
      unfold minimumSize
      have hl : (X.relabel f).lab e = X.lab (p⁻¹ e) := rfl
      rw [hl]
      by_cases hp : X.lab (p⁻¹ e) = .path
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte]
        have hany : ((allDarts E).any fun d =>
            d.1 == e && vertexDegree σ' (vertexOf σ' d) == 2 &&
              decide ((X.relabel f).lab (σ' d).1 = .path)) =
          ((allDarts E).any fun d =>
            d.1 == p⁻¹ e && vertexDegree X.σ (vertexOf X.σ d) == 2 &&
              decide (X.lab (X.σ d).1 = .path)) := by
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨d, _, ⟨he1, hdeg⟩, hlp⟩
            refine ⟨f⁻¹ d, mem_allDarts _, ⟨?_, by rw [← hvd d]; exact hdeg⟩, ?_⟩
            · rw [edgePerm_symm_fst hf d, he1]
            · have hsp : f⁻¹ (σ' d) = X.σ (f⁻¹ d) := by
                simp only [σ', Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
              rw [← hsp, ← hlab_d (σ' d)]; exact hlp
          · rintro ⟨d, _, ⟨he1, hdeg⟩, hlp⟩
            refine ⟨f d, mem_allDarts _, ⟨?_, by rw [hvd (f d), Sweep.perm_inv_apply_self]; exact hdeg⟩, ?_⟩
            · rw [edgePerm_fst hf d, he1]; exact Sweep.perm_apply_inv_self p e
            · have hsp : f⁻¹ (σ' (f d)) = X.σ d := by
                simp only [σ', Equiv.Perm.mul_apply, Sweep.perm_inv_apply_self]
              rw [hlab_d (σ' (f d)), hsp]; exact hlp
        rw [hany]
    rw [hmin]
    exact h.size_ge (p⁻¹ e)
  · intro e hsz1
    exact h.one_bundle (p⁻¹ e) hsz1
  · have htr := h.twist_reduced
    unfold twistReduced at htr ⊢
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at htr ⊢
    intro e₁ e₂
    have heq_b : (e₁ == e₂) = (p⁻¹ e₁ == p⁻¹ e₂) := by
      by_cases he : e₁ = e₂
      · simp [he]
      · have hne : p⁻¹ e₁ ≠ p⁻¹ e₂ := fun h => he (p⁻¹.injective h)
        rw [beq_eq_false_iff_ne.2 he, beq_eq_false_iff_ne.2 hne]
    have hcb : ∀ e', canBundle (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e' =
        canBundle X.lab (fun e => decide (X.size e = 1)) (p⁻¹ e') := fun _ => rfl
    have hcp : ∀ e', canPath (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e' =
        canPath X.lab (fun e => decide (X.size e = 1)) (p⁻¹ e') := fun _ => rfl
    have hdiag_v : (diagonalOf σ' true e₁ == diagonalOf σ' true e₂ ||
        diagonalOf σ' true e₁ == (diagonalOf σ' true e₂).swap) =
      (diagonalOf X.σ true (p⁻¹ e₁) == diagonalOf X.σ true (p⁻¹ e₂) ||
        diagonalOf X.σ true (p⁻¹ e₁) == (diagonalOf X.σ true (p⁻¹ e₂)).swap) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, beq_iff_eq, diagonalOf, ↓reduceIte, Prod.swap, Prod.mk.injEq]
      rcases edgePerm_pair_inv hf e₁ with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
        rcases edgePerm_pair_inv hf e₂ with ⟨h20, h21⟩ | ⟨h20, h21⟩ <;>
        simp only [σ', ← h10, ← h11, ← h20, ← h21, vertexOf, orbitLabel_conj_eq_iff] <;>
        tauto
    have hdiag_f : (diagonalOf σ' false e₁ == diagonalOf σ' false e₂ ||
        diagonalOf σ' false e₁ == (diagonalOf σ' false e₂).swap) =
      (diagonalOf X.σ false (p⁻¹ e₁) == diagonalOf X.σ false (p⁻¹ e₂) ||
        diagonalOf X.σ false (p⁻¹ e₁) == (diagonalOf X.σ false (p⁻¹ e₂)).swap) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, beq_iff_eq, diagonalOf, Bool.false_eq_true,
        ↓reduceIte, Prod.swap, Prod.mk.injEq, faceNode, Nat.add_left_cancel_iff]
      rcases edgePerm_pair_inv hf e₁ with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
        rcases edgePerm_pair_inv hf e₂ with ⟨h20, h21⟩ | ⟨h20, h21⟩ <;>
        simp only [σ', ← h10, ← h11, ← h20, ← h21, faceOf, facePerm_conj hf, orbitLabel_conj_eq_iff] <;>
        tauto
    change (e₁ == e₂ ||
      !((canBundle (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e₁ &&
          canBundle (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e₂ &&
          (diagonalOf σ' true e₁ == diagonalOf σ' true e₂ ||
            diagonalOf σ' true e₁ == (diagonalOf σ' true e₂).swap)) ||
        (canPath (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e₁ &&
          canPath (X.relabel f).lab (fun e => decide ((X.relabel f).size e = 1)) e₂ &&
          (diagonalOf σ' false e₁ == diagonalOf σ' false e₂ ||
            diagonalOf σ' false e₁ == (diagonalOf σ' false e₂).swap)))) = true
    rw [heq_b, hcb e₁, hcb e₂, hcp e₁, hcp e₂, hdiag_v, hdiag_f]
    exact htr (p⁻¹ e₁) (p⁻¹ e₂)

theorem relabel_comp {f g : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (X : TaitDatum E) : (X.relabel f).relabel g = X.relabel (g * f) := by
  have hg_inv : ∀ e : Fin E, (f⁻¹ ((g⁻¹ (e, false)).1, false)).1 = ((g * f)⁻¹ (e, false)).1 := by
    intro e
    have h1 := edgePerm_symm_fst hf (g⁻¹ (e, false))
    have h2 : (g * f)⁻¹ (e, false) = f⁻¹ (g⁻¹ (e, false)) := by
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rw [h2, h1]; rfl
  cases X with
  | mk σ lab size =>
    unfold TaitDatum.relabel
    congr 1
    · funext e; exact congrArg lab (hg_inv e)
    · funext e; exact congrArg size (hg_inv e)

theorem relabel_mirror (f : Equiv.Perm (Dart E)) (X : TaitDatum E) :
    (X.relabel f).mirror = X.mirror.relabel f := by
  cases X with
  | mk σ lab size =>
    unfold TaitDatum.relabel TaitDatum.mirror mirrorPerm
    congr 1

theorem relabel_dual {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) (X : TaitDatum E) :
    (X.relabel f).dual = X.dual.relabel f := by
  cases X with
  | mk σ lab size =>
    unfold TaitDatum.relabel TaitDatum.dual dualPerm
    congr 1
    exact facePerm_conj hf σ

end RelabelInv

/-! ### 4. Concrete `E7.21` Base Witness and Orbit Model for `thm_tj7_nonvacuous` -/

private theorem crossings_eq_listSum {E : ℕ} (X : TaitDatum E) :
    X.crossings = ((List.finRange E).map X.size).sum := by
  unfold TaitDatum.crossings
  have hu : (List.finRange E).toFinset = (Finset.univ : Finset (Fin E)) := by
    ext e; simp
  rw [← hu, List.sum_toFinset _ (List.nodup_finRange E)]

private def listTau {E : ℕ} (X : TaitDatum E) : ℕ :=
  ((Sweep.treeLists X.σ).map fun l =>
    ((List.finRange E).map fun e =>
      if (match X.lab e with | .bundle => Sweep.bit l e.val | .path => !(Sweep.bit l e.val)) then
        X.size e
      else 1).prod).sum

private theorem tau_eq_listTau {E : ℕ} (X : TaitDatum E) : X.tau = listTau X := by
  unfold TaitDatum.tau weightedTauNat listTau
  rw [Sweep.sum_mapTrees]
  congr 1
  apply List.map_congr_left
  intro l _
  unfold treeTermNat activeSet
  rw [Finset.prod_filter]
  have hu : (List.finRange E).toFinset = (Finset.univ : Finset (Fin E)) := by
    ext e; simp
  rw [← hu, List.prod_toFinset _ (List.nodup_finRange E)]
  congr 1
  apply List.map_congr_left
  intro e _
  unfold isActiveBool
  cases X.lab e <;> simp [Sweep.mem_setOf]

noncomputable def witX0 : TaitDatum 7 where
  σ := Sweep.rep7 14
  lab := Sweep.labOf [true, false, false, false, false, false, false]
  size := ![3, 3, 3, 4, 3, 3, 4]

noncomputable def witBase : Fin 4 → TaitDatum 7
  | ⟨0, _⟩ => witX0
  | ⟨1, _⟩ => witX0.dual
  | ⟨2, _⟩ => witX0.mirror
  | ⟨3, _⟩ => witX0.mirror.dual

def witOrbit (X : TaitDatum 7) : Prop :=
  ∃ (op : Fin 4) (f : Equiv.Perm (Dart 7)), CommutesAlpha f ∧ X = (witBase op).relabel f

theorem witBase_planar : ∀ op : Fin 4, PlanarNonsep (witBase op).σ := by
  have hp : (List.finRange 4).all (fun op => isPlanarNonsepB (witBase op).σ) = true := by
    decide +kernel
  intro op
  exact List.all_eq_true.1 hp op (List.mem_finRange op)

theorem witBase_adm : ∀ op : Fin 4, Admissible (witBase op) := by
  have hmf : (List.finRange 4).all (fun op => !forcedMerge (witBase op).σ (witBase op).lab) = true := by
    decide +kernel
  have htr : (List.finRange 4).all (fun op =>
      twistReduced (witBase op).σ (witBase op).lab (fun e => decide ((witBase op).size e = 1))) = true := by
    decide +kernel
  have hsz : (List.finRange 4).all (fun op =>
      (List.finRange 7).all fun e => decide (minimumSize (witBase op).σ (witBase op).lab e ≤ (witBase op).size e)) = true := by
    decide +kernel
  have hgt1 : (List.finRange 4).all (fun op =>
      (List.finRange 7).all fun e => decide (1 < (witBase op).size e)) = true := by
    decide +kernel
  intro op
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 hmf op (List.mem_finRange op); simpa using this
  · intro e
    have := List.all_eq_true.1 (List.all_eq_true.1 hsz op (List.mem_finRange op)) e (List.mem_finRange e)
    simpa using this
  · intro e h1
    have := List.all_eq_true.1 (List.all_eq_true.1 hgt1 op (List.mem_finRange op)) e (List.mem_finRange e)
    simp at this; omega
  · exact List.all_eq_true.1 htr op (List.mem_finRange op)

theorem witBase_cross : ∀ op : Fin 4, (witBase op).crossings = 23 := by
  have hc : (List.finRange 4).all (fun op => ((List.finRange 7).map (witBase op).size).sum == 23) = true := by
    decide +kernel
  intro op
  rw [crossings_eq_listSum]
  have := List.all_eq_true.1 hc op (List.mem_finRange op)
  simpa using this

theorem witBase_tau : ∀ op : Fin 4, (witBase op).tau = 1845 := by
  have ht : (List.finRange 4).all (fun op => listTau (witBase op) == 1845) = true := by
    decide +kernel
  intro op
  rw [tau_eq_listTau]
  have := List.all_eq_true.1 ht op (List.mem_finRange op)
  simpa using this

theorem witBase_size_ge3 : ∀ (op : Fin 4) (e : Fin 7), 3 ≤ (witBase op).size e := by
  have h3 : (List.finRange 4).all (fun op =>
      (List.finRange 7).all fun e => decide (3 ≤ (witBase op).size e)) = true := by
    decide +kernel
  intro op e
  have := List.all_eq_true.1 (List.all_eq_true.1 h3 op (List.mem_finRange op)) e (List.mem_finRange e)
  simpa using this

private theorem dualLabel_dualLabel (l : EdgeLabel) {k : ℕ} (hk : k ≠ 1) :
    TaitDatum.dualLabel (TaitDatum.dualLabel l k) k = l := by
  unfold TaitDatum.dualLabel
  simp only [hk, ↓reduceIte]
  cases l <;> rfl

theorem witX0_dual_dual : witX0.dual.dual = witX0 := by
  unfold TaitDatum.dual
  congr 1
  · exact dualPerm_dualPerm _
  · funext e
    have h3 : 3 ≤ witX0.size e := witBase_size_ge3 ⟨0, by decide⟩ e
    exact dualLabel_dualLabel _ (by omega)

theorem witX0_mirror_mirror : witX0.mirror.mirror = witX0 := by
  unfold TaitDatum.mirror
  congr 1

theorem commutesAlpha_alphaPerm : CommutesAlpha (alphaPerm 7) := fun _ => rfl

theorem relabel_alphaPerm_dual_mirror (X : TaitDatum 7) :
    X.dual.mirror = X.mirror.dual.relabel (alphaPerm 7) := by
  cases X with
  | mk σ lab size =>
    unfold TaitDatum.dual TaitDatum.mirror TaitDatum.relabel dualPerm mirrorPerm
    have hinv : (alphaPerm 7)⁻¹ = alphaPerm 7 := inv_eq_of_mul_eq_one_right alphaPerm_mul_self
    congr 1
    rw [mul_inv_rev, hinv, mul_assoc, mul_assoc, alphaPerm_mul_self, mul_one]

theorem witOrbit_relabel {X : TaitDatum 7} {g : Equiv.Perm (Dart 7)}
    (hg : CommutesAlpha g) (hX : witOrbit X) : witOrbit (X.relabel g) := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  refine ⟨op, g * f, fun d => by rw [Equiv.Perm.mul_apply, hf, hg]; rfl, ?_⟩
  exact relabel_comp hf (witBase op)

theorem witOrbit_dual {X : TaitDatum 7} (hX : witOrbit X) : witOrbit X.dual := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  rw [relabel_dual hf]
  fin_cases op
  · exact ⟨⟨1, by decide⟩, f, hf, rfl⟩
  · exact ⟨⟨0, by decide⟩, f, hf, by simp [witBase, witX0_dual_dual]⟩
  · exact ⟨⟨3, by decide⟩, f, hf, rfl⟩
  · refine ⟨⟨2, by decide⟩, f, hf, ?_⟩
    show witX0.mirror.dual.dual.relabel f = witX0.mirror.relabel f
    have hdd : witX0.mirror.dual.dual = witX0.mirror := by
      unfold TaitDatum.dual TaitDatum.mirror
      congr 1
      · exact dualPerm_dualPerm _
      · funext e
        have h3 : 3 ≤ witX0.size e := witBase_size_ge3 ⟨0, by decide⟩ e
        exact dualLabel_dualLabel _ (show witX0.size e ≠ 1 by omega)
    rw [hdd]

theorem witOrbit_mirror {X : TaitDatum 7} (hX : witOrbit X) : witOrbit X.mirror := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  rw [relabel_mirror]
  fin_cases op
  · exact ⟨⟨2, by decide⟩, f, hf, rfl⟩
  · refine ⟨⟨3, by decide⟩, f * alphaPerm 7,
      fun d => by rw [Equiv.Perm.mul_apply, commutesAlpha_alphaPerm, hf]; rfl, ?_⟩
    show witX0.dual.mirror.relabel f = witX0.mirror.dual.relabel (f * alphaPerm 7)
    rw [relabel_alphaPerm_dual_mirror, relabel_comp commutesAlpha_alphaPerm]
  · exact ⟨⟨0, by decide⟩, f, hf, by simp [witBase, witX0_mirror_mirror]⟩
  · refine ⟨⟨1, by decide⟩, f * alphaPerm 7,
      fun d => by rw [Equiv.Perm.mul_apply, commutesAlpha_alphaPerm, hf]; rfl, ?_⟩
    have hmdm : witX0.mirror.dual.mirror = witX0.dual.relabel (alphaPerm 7) := by
      have h1 := relabel_alphaPerm_dual_mirror witX0.mirror
      rw [witX0_mirror_mirror] at h1
      exact h1
    show witX0.mirror.dual.mirror.relabel f = witX0.dual.relabel (f * alphaPerm 7)
    rw [hmdm, relabel_comp commutesAlpha_alphaPerm]

/-! ### 5. Minimal `t = 5` Bond Configuration and Distinct-Root Non-Isomorphism Helpers -/

/-- Exact planar rotation system for `bondGraph 5`. -/
def permBond5 : Equiv.Perm (Dart 5) :=
  dartPermOfTables (by omega)
    ![2, 9, 4, 1, 6, 3, 8, 5, 0, 7]
    ![8, 3, 0, 5, 2, 7, 4, 9, 6, 1]
    (by decide) (by decide)

def sanityCfg5 : TwistReducedConfig 5 where
  nVerts := 2
  nVerts_pos := by omega
  H := bondGraph 5
  connected := fun u v => by
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  loopless := fun e => by fin_cases e <;> decide
  bridgeless := fun e u v => by
    have hother : ∃ e' : Fin 5, e' ≠ e := by
      fin_cases e
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨e', he'⟩ := hother
    have hmem : e' ∈ (Finset.univ : Finset (Fin 5)).erase e := Finset.mem_erase.2 ⟨he', Finset.mem_univ _⟩
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single ⟨e', hmem, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨e', hmem, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  σ := permBond5
  planar := by unfold PlanarNonsep; decide +kernel
  trees_eq := spanningTrees_eq_mapTrees_of_iso (bondGraph 5) permBond5 ![0, 1]
    (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  lab := fun _ => .bundle
  S₁ := ∅
  sizes := fun _ => 2
  matchesPart := ⟨by simp, fun _ _ => le_rfl⟩
  diag := fun _ => true
  compatDiag := fun _ _ => rfl
  nerveEdge := .inl (0, false)

theorem sanityCfg5_tau : sanityCfg5.tau = 10 := by
  unfold TwistReducedConfig.tau
  dsimp only [sanityCfg5]
  rw [bondGraph_spanningTrees_eq]
  unfold weightedTauNat
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  have hterm : ∀ i : Fin 5, treeTermNat (fun _ : Fin 5 => EdgeLabel.bundle) (fun _ => 2) {i} = 2 := by
    intro i
    have ha : activeSet (fun _ : Fin 5 => EdgeLabel.bundle) {i} = {i} := by
      ext j; simp [activeSet, isActiveBool]
    simp [treeTermNat, ha]
  simp [hterm]

private theorem sanityCfg5_degSum : sanityCfg5.d₁ + sanityCfg5.d₂ = 12 := by
  unfold TwistReducedConfig.d₁ TwistReducedConfig.d₂ sanityCfg5
  decide +kernel

private theorem sanityCfg5_two_pi_log_ten_lt_bcb :
    2 * Real.pi * Real.log (10 : ℝ) < bcbUpper v3 v8 (fun _ : Fin 5 => 2) := by
  have hlog : Real.log (10 : ℝ) < (24 : ℝ) / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (x := (24 : ℝ) / 10) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hpi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d20]
  have hbcb : bcbUpper v3 v8 (fun _ : Fin 5 => 2) = 19 * v3 := by
    have hmax : maxTwist (fun _ : Fin 5 => (2 : ℕ)) = 2 := by decide
    unfold bcbUpper
    rw [hmax]
    simp [bcbWeightCons, bcbCutCons]
    ring
  have hv3 := v3_bounds.1
  rw [hbcb]
  nlinarith [Real.pi_pos, Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)]

theorem sanityCfg5_not_row : ¬ RowDecidedInExpansion sanityCfg5 := by
  rintro ⟨a₁, hpart, hle, _, hlt | hlt⟩
  · have ha₁ : a₁ = fun _ => 2 := by
      funext e
      have h1 : 2 ≤ a₁ e := hpart.2 e (by simp [sanityCfg5])
      have h2 : a₁ e ≤ 2 := hle e
      omega
    rw [ha₁, sanityCfg5_degSum, nerveThresholds_t5.2.2.2] at hlt
    have htau : weightedTauNat sanityCfg5.H.spanningTrees sanityCfg5.lab (fun _ => 2) = 10 :=
      sanityCfg5_tau
    omega
  · have ha₁ : a₁ = fun _ => 2 := by
      funext e
      have h1 : 2 ≤ a₁ e := hpart.2 e (by simp [sanityCfg5])
      have h2 : a₁ e ≤ 2 := hle e
      omega
    rw [ha₁] at hlt
    have htau : weightedTauNat sanityCfg5.H.spanningTrees sanityCfg5.lab (fun _ => 2) = 10 :=
      sanityCfg5_tau
    rw [htau] at hlt
    simp only [Nat.cast_ofNat] at hlt
    linarith [sanityCfg5_two_pi_log_ten_lt_bcb]

theorem sanityCfg5_not_crit : ¬ CriticalCellDecidedByBounds sanityCfg5 (fun _ => 2) := by
  have hne : sanityCfg5.H.spanningTrees.Nonempty :=
    ⟨{0}, by
      change {0} ∈ (bondGraph 5).spanningTrees
      rw [bondGraph_spanningTrees_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have htauR : weightedTauReal sanityCfg5.H.spanningTrees sanityCfg5.lab (fun _ => (2 : ℝ)) = 10 := by
    have h := (weightedTauNat_cast sanityCfg5.H.spanningTrees sanityCfg5.lab (fun _ => 2)).symm
    have htau : weightedTauNat sanityCfg5.H.spanningTrees sanityCfg5.lab (fun _ => 2) = 10 :=
      sanityCfg5_tau
    rw [htau] at h
    simpa using h
  have hnt : nerveThreshold 5 (sanityCfg5.d₁ + sanityCfg5.d₂) = 106 := by
    rw [sanityCfg5_degSum]; exact nerveThresholds_t5.2.2.2
  have hA : boundAReal sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)) ≤ 10 := by
    rw [← htauR]
    exact boundA_le_tau sanityCfg5.H.spanningTrees hne sanityCfg5.lab sanityCfg5.S₁ (fun _ => 2)
      (by simp [sanityCfg5]) (fun _ _ => by norm_num)
  have hB : boundBReal sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)) ≤ 10 := by
    rw [← htauR]
    exact boundB_le_tau sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ (fun _ => 2)
      (by simp [sanityCfg5]) (fun _ _ => by norm_num)
  have hApos : 0 < boundAReal sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)) := by
    unfold boundAReal
    exact mul_pos (Nat.cast_pos.mpr hne.card_pos)
      (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
  have hBpos : 0 < boundBReal sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)) := by
    unfold boundBReal
    obtain ⟨T₀, hT₀⟩ := hne
    have hk_mem : (activeSet sanityCfg5.lab T₀ ∩ sanityCfg5.S₁ᶜ).card ∈
        sanityCfg5.H.spanningTrees.image (fun T => (activeSet sanityCfg5.lab T ∩ sanityCfg5.S₁ᶜ).card) :=
      Finset.mem_image_of_mem _ hT₀
    have hpos_k : 0 < boundAReal (activeCountClass sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ
        (activeSet sanityCfg5.lab T₀ ∩ sanityCfg5.S₁ᶜ).card) sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)) := by
      unfold boundAReal
      have hnek : (activeCountClass sanityCfg5.H.spanningTrees sanityCfg5.lab sanityCfg5.S₁ᶜ
          (activeSet sanityCfg5.lab T₀ ∩ sanityCfg5.S₁ᶜ).card).Nonempty :=
        ⟨T₀, Finset.mem_filter.2 ⟨hT₀, rfl⟩⟩
      exact mul_pos (Nat.cast_pos.mpr hnek.card_pos)
        (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
    exact lt_of_lt_of_le hpos_k (Finset.single_le_sum
      (f := fun k => boundAReal (activeCountClass sanityCfg5.H.spanningTrees sanityCfg5.lab
        sanityCfg5.S₁ᶜ k) sanityCfg5.lab sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ)))
      (fun _ _ => by
        unfold boundAReal; exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _)) hk_mem)
  rintro (⟨σ, _, _, hlt | hlt⟩ | (hlt | hlt))
  · simp only [Nat.cast_ofNat] at hlt
    rw [hnt] at hlt
    norm_num at hlt
    linarith
  · simp only [Nat.cast_ofNat] at hlt
    have hlog := Real.log_le_log hApos hA
    have h2pi : 2 * Real.pi * Real.log (boundAReal sanityCfg5.H.spanningTrees sanityCfg5.lab
        sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ))) ≤ 2 * Real.pi * Real.log (10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [sanityCfg5_two_pi_log_ten_lt_bcb]
  · simp only [Nat.cast_ofNat] at hlt
    rw [hnt] at hlt
    norm_num at hlt
    linarith
  · simp only [Nat.cast_ofNat] at hlt
    have hlog := Real.log_le_log hBpos hB
    have h2pi : 2 * Real.pi * Real.log (boundBReal sanityCfg5.H.spanningTrees sanityCfg5.lab
        sanityCfg5.S₁ᶜ (fun _ => (2 : ℝ))) ≤ 2 * Real.pi * Real.log (10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [sanityCfg5_two_pi_log_ten_lt_bcb]

theorem rootedPNSSetoid_rep14_not_rel :
    ¬ (Sweep.rootedPNSSetoid 7).r
      ⟨(Sweep.rep7 14, (0, false)), witBase_planar ⟨0, by decide⟩⟩
      ⟨(Sweep.rep7 14, (0, true)), witBase_planar ⟨0, by decide⟩⟩ := by
  rintro ⟨f, _, hσ, hr⟩
  have hconj : f * Sweep.rep7 14 * f⁻¹ = Sweep.rep7 14 := by
    refine Equiv.ext fun d => ?_
    simp only [Equiv.Perm.mul_apply]
    have h := hσ (f⁻¹ d)
    simpa [Sweep.perm_apply_inv_self] using h
  have hcard := orbit_card_eq_conj f (Sweep.rep7 14) (0, false)
  rw [hconj, hr] at hcard
  have hdeg0 : ((allDarts 7).filter fun d =>
      orbitLabel (Sweep.rep7 14) d == orbitLabel (Sweep.rep7 14) (0, false)).length = 3 := by
    decide +kernel
  have hdeg1 : ((allDarts 7).filter fun d =>
      orbitLabel (Sweep.rep7 14) d == orbitLabel (Sweep.rep7 14) (0, true)).length = 2 := by
    decide +kernel
  rw [hdeg0, hdeg1] at hcard
  omega

/-! ### 6. Concrete `E8.76` Base Witness and Orbit Model for `paper_thm2_tj8_conditional_nonvacuous` -/

def wit8X0 : TaitDatum 8 where
  σ := permE8_76
  lab := labE8_ppppbbpp
  size := sizesE8_76_U

def wit8Base : Fin 4 → TaitDatum 8
  | ⟨0, _⟩ => wit8X0
  | ⟨1, _⟩ => wit8X0.dual
  | ⟨2, _⟩ => wit8X0.mirror
  | ⟨3, _⟩ => wit8X0.mirror.dual

def wit8Orbit (X : TaitDatum 8) : Prop :=
  ∃ (op : Fin 4) (f : Equiv.Perm (Dart 8)), CommutesAlpha f ∧ X = (wit8Base op).relabel f

theorem wit8Base_planar : ∀ op : Fin 4, PlanarNonsep (wit8Base op).σ := by
  have hp : (List.finRange 4).all (fun op => isPlanarNonsepB (wit8Base op).σ) = true := by
    decide +kernel
  intro op
  exact List.all_eq_true.1 hp op (List.mem_finRange op)

theorem wit8Base_adm : ∀ op : Fin 4, Admissible (wit8Base op) := by
  have hmf : (List.finRange 4).all (fun op => !forcedMerge (wit8Base op).σ (wit8Base op).lab) = true := by
    decide +kernel
  have htr : (List.finRange 4).all (fun op =>
      twistReduced (wit8Base op).σ (wit8Base op).lab (fun e => decide ((wit8Base op).size e = 1))) = true := by
    decide +kernel
  have hsz : (List.finRange 4).all (fun op =>
      (List.finRange 8).all fun e => decide (minimumSize (wit8Base op).σ (wit8Base op).lab e ≤ (wit8Base op).size e)) = true := by
    decide +kernel
  have hgt1 : (List.finRange 4).all (fun op =>
      (List.finRange 8).all fun e => decide (1 < (wit8Base op).size e)) = true := by
    decide +kernel
  intro op
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 hmf op (List.mem_finRange op); simpa using this
  · intro e
    have := List.all_eq_true.1 (List.all_eq_true.1 hsz op (List.mem_finRange op)) e (List.mem_finRange e)
    simpa using this
  · intro e h1
    have := List.all_eq_true.1 (List.all_eq_true.1 hgt1 op (List.mem_finRange op)) e (List.mem_finRange e)
    simp at this; omega
  · exact List.all_eq_true.1 htr op (List.mem_finRange op)

theorem wit8Base_cross : ∀ op : Fin 4, (wit8Base op).crossings = 34 := by
  have hc : (List.finRange 4).all (fun op => ((List.finRange 8).map (wit8Base op).size).sum == 34) = true := by
    decide +kernel
  intro op
  rw [crossings_eq_listSum]
  have := List.all_eq_true.1 hc op (List.mem_finRange op)
  simpa using this

theorem wit8Base_tau : ∀ op : Fin 4, (wit8Base op).tau = 8393 := by
  have ht : (List.finRange 4).all (fun op => listTau (wit8Base op) == 8393) = true := by
    decide +kernel
  intro op
  rw [tau_eq_listTau]
  have := List.all_eq_true.1 ht op (List.mem_finRange op)
  simpa using this

theorem wit8Base_size_ge2 : ∀ (op : Fin 4) (e : Fin 8), 2 ≤ (wit8Base op).size e := by
  have h2 : (List.finRange 4).all (fun op =>
      (List.finRange 8).all fun e => decide (2 ≤ (wit8Base op).size e)) = true := by
    decide +kernel
  intro op e
  have := List.all_eq_true.1 (List.all_eq_true.1 h2 op (List.mem_finRange op)) e (List.mem_finRange e)
  simpa using this

private theorem wit8X0_dual_dual : wit8X0.dual.dual = wit8X0 := by
  unfold TaitDatum.dual
  congr 1
  · exact dualPerm_dualPerm _
  · funext e
    have h2 : 2 ≤ wit8X0.size e := wit8Base_size_ge2 ⟨0, by decide⟩ e
    exact dualLabel_dualLabel _ (by omega)

private theorem wit8X0_mirror_mirror : wit8X0.mirror.mirror = wit8X0 := by
  unfold TaitDatum.mirror
  congr 1

private theorem commutesAlpha_alphaPerm8 : CommutesAlpha (alphaPerm 8) := fun _ => rfl

private theorem relabel_alphaPerm8_dual_mirror (X : TaitDatum 8) :
    X.dual.mirror = X.mirror.dual.relabel (alphaPerm 8) := by
  cases X with
  | mk σ lab size =>
    unfold TaitDatum.dual TaitDatum.mirror TaitDatum.relabel dualPerm mirrorPerm
    have hinv : (alphaPerm 8)⁻¹ = alphaPerm 8 := inv_eq_of_mul_eq_one_right alphaPerm_mul_self
    congr 1
    rw [mul_inv_rev, hinv, mul_assoc, mul_assoc, alphaPerm_mul_self, mul_one]

theorem wit8Orbit_relabel {X : TaitDatum 8} {g : Equiv.Perm (Dart 8)}
    (hg : CommutesAlpha g) (hX : wit8Orbit X) : wit8Orbit (X.relabel g) := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  refine ⟨op, g * f, fun d => by rw [Equiv.Perm.mul_apply, hf, hg]; rfl, ?_⟩
  exact relabel_comp hf (wit8Base op)

theorem wit8Orbit_dual {X : TaitDatum 8} (hX : wit8Orbit X) : wit8Orbit X.dual := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  rw [relabel_dual hf]
  fin_cases op
  · exact ⟨⟨1, by decide⟩, f, hf, rfl⟩
  · exact ⟨⟨0, by decide⟩, f, hf, by simp [wit8Base, wit8X0_dual_dual]⟩
  · exact ⟨⟨3, by decide⟩, f, hf, rfl⟩
  · refine ⟨⟨2, by decide⟩, f, hf, ?_⟩
    show wit8X0.mirror.dual.dual.relabel f = wit8X0.mirror.relabel f
    have hdd : wit8X0.mirror.dual.dual = wit8X0.mirror := by
      unfold TaitDatum.dual TaitDatum.mirror
      congr 1
      · exact dualPerm_dualPerm _
      · funext e
        have h2 : 2 ≤ wit8X0.size e := wit8Base_size_ge2 ⟨0, by decide⟩ e
        exact dualLabel_dualLabel _ (show wit8X0.size e ≠ 1 by omega)
    rw [hdd]

theorem wit8Orbit_mirror {X : TaitDatum 8} (hX : wit8Orbit X) : wit8Orbit X.mirror := by
  obtain ⟨op, f, hf, rfl⟩ := hX
  rw [relabel_mirror]
  fin_cases op
  · exact ⟨⟨2, by decide⟩, f, hf, rfl⟩
  · refine ⟨⟨3, by decide⟩, f * alphaPerm 8,
      fun d => by rw [Equiv.Perm.mul_apply, commutesAlpha_alphaPerm8, hf]; rfl, ?_⟩
    show wit8X0.dual.mirror.relabel f = wit8X0.mirror.dual.relabel (f * alphaPerm 8)
    rw [relabel_alphaPerm8_dual_mirror, relabel_comp commutesAlpha_alphaPerm8]
  · exact ⟨⟨0, by decide⟩, f, hf, by simp [wit8Base, wit8X0_mirror_mirror]⟩
  · refine ⟨⟨1, by decide⟩, f * alphaPerm 8,
      fun d => by rw [Equiv.Perm.mul_apply, commutesAlpha_alphaPerm8, hf]; rfl, ?_⟩
    have hmdm : wit8X0.mirror.dual.mirror = wit8X0.dual.relabel (alphaPerm 8) := by
      have h1 := relabel_alphaPerm8_dual_mirror wit8X0.mirror
      rw [wit8X0_mirror_mirror] at h1
      exact h1
    show wit8X0.mirror.dual.mirror.relabel f = wit8X0.dual.relabel (f * alphaPerm 8)
    rw [hmdm, relabel_comp commutesAlpha_alphaPerm8]

end SanityHelpers
end KnotVolume
