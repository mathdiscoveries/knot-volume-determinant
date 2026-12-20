/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.PlaneMaps

import KnotVolume.Tactics

/-!
# Permutation Cycle Counts, Induced Sub-Permutations, and the Connected Euler Inequality

Elementary finite-permutation infrastructure for Tutte's rooted nonseparable planar map census:
* `SameOrb p x y`: finite-orbit equivalence relation for `p : Equiv.Perm α` (`[Fintype α]`);
* `cycleCount p`: number of cycles `Nat.card (Quotient (sameOrbSetoid p))`;
* `inducePerm p s`: induced permutation on `{x // s x}` preserving `SameOrb` and counting
  exactly the `p`-cycles meeting `s`;
* `cycleCount_mul_swap_of_not_sameOrb` and `cycleCount_mul_swap_of_sameOrb`: multiplying by a
  transposition `Equiv.swap a b` merges two cycles (`-1`) or splits one cycle (`+1`);
* `euler_le_of_connected`: for any connected rotation system `τ : Equiv.Perm (ι × Bool)` on a
  nonempty finite edge type `ι`, `cycleCount τ + cycleCount (τ * edgeAlpha ι) ≤ Fintype.card ι + 2`;
* Semantic bridges connecting `numVertices`, `numFaces`, `isDartConnected`, `isLoopless`, and
  `hasNoCutVertex` from `KnotVolume.PlaneMaps` to `SameOrb`, `cycleCount`, and `ReflTransGen`.
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Finset

/-! ### 1. Finite permutation orbits and cycle count -/

/-- Two elements lie in the same orbit of `p` if one is a finite forward iterate of the other. -/
def SameOrb {α : Type*} (p : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℕ, p^[k] x = y

theorem exists_period_pos {α : Type*} [Fintype α] (p : Equiv.Perm α) (x : α) :
    ∃ n > 0, p^[n] x = x := by
  have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card α + 1) => p^[r.val] x) hcard
  by_cases hlt : i.val < j.val
  · refine ⟨j.val - i.val, by omega, ?_⟩
    exact (p.bijective.iterate i.val).injective (by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)
  · refine ⟨i.val - j.val, by omega, ?_⟩
    exact (p.bijective.iterate j.val).injective (by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]; exact heq)

theorem sameOrb_refl {α : Type*} (p : Equiv.Perm α) (x : α) : SameOrb p x x :=
  ⟨0, rfl⟩

theorem sameOrb_trans {α : Type*} {p : Equiv.Perm α} {x y z : α}
    (h1 : SameOrb p x y) (h2 : SameOrb p y z) : SameOrb p x z := by
  rcases h1 with ⟨k1, rfl⟩; rcases h2 with ⟨k2, rfl⟩
  exact ⟨k2 + k1, Function.iterate_add_apply p k2 k1 x⟩

theorem sameOrb_symm {α : Type*} [Fintype α] {p : Equiv.Perm α} {x y : α}
    (h : SameOrb p x y) : SameOrb p y x := by
  rcases h with ⟨k, rfl⟩
  obtain ⟨n, hn, hnx⟩ := exists_period_pos p x
  have hmul : ∀ q, p^[q * n] x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hnx, ih]
  refine ⟨(k + 1) * n - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith)]
  exact hmul (k + 1)

theorem sameOrb_apply_right {α : Type*} (p : Equiv.Perm α) (x : α) : SameOrb p x (p x) :=
  ⟨1, rfl⟩

theorem sameOrb_inv_right {α : Type*} [Fintype α] (p : Equiv.Perm α) (x : α) :
    SameOrb p x (p⁻¹ x) :=
  sameOrb_symm ⟨1, p.apply_symm_apply x⟩

theorem sameOrb_iterate {α : Type*} {p : Equiv.Perm α} {x : α} (k : ℕ) :
    SameOrb p x (p^[k] x) :=
  ⟨k, rfl⟩

theorem sameOrb_inv_iff {α : Type*} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrb p⁻¹ x y ↔ SameOrb p x y := by
  have hpow : ∀ (q : Equiv.Perm α) (k : ℕ) (a : α), (⇑(q⁻¹))^[k] (q^[k] a) = a := by
    intro q k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]; simp
  constructor
  · rintro ⟨k, rfl⟩
    refine sameOrb_symm ⟨k, ?_⟩
    simpa using hpow p⁻¹ k x
  · rintro ⟨k, rfl⟩
    refine sameOrb_symm ⟨k, hpow p k x⟩

/-- The orbit setoid of `p : Equiv.Perm α` on a finite type `α`. -/
def sameOrbSetoid {α : Type*} [Fintype α] (p : Equiv.Perm α) : Setoid α where
  r := SameOrb p
  iseqv := ⟨sameOrb_refl p, sameOrb_symm, sameOrb_trans⟩

/-- The number of cycles (orbits) of `p : Equiv.Perm α`. -/
noncomputable def cycleCount {α : Type*} [Fintype α] (p : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (sameOrbSetoid p))

theorem cycleCount_pos {α : Type*} [Fintype α] [Nonempty α] (p : Equiv.Perm α) :
    0 < cycleCount p := by
  unfold cycleCount
  haveI : Nonempty (Quotient (sameOrbSetoid p)) :=
    ⟨Quotient.mk (sameOrbSetoid p) (Classical.arbitrary α)⟩
  haveI : Finite (Quotient (sameOrbSetoid p)) := Quotient.finite _
  exact Nat.card_pos

theorem cycleCount_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm α) :
    cycleCount (e.permCongr p) = cycleCount p := by
  have hiter : ∀ k a, (e.permCongr p)^[k] (e a) = e (p^[k] a) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.permCongr_apply]
  unfold cycleCount
  symm
  refine Nat.card_congr
    { toFun := Quotient.lift (fun a => Quotient.mk (sameOrbSetoid (e.permCongr p)) (e a))
        (fun a b ⟨k, hk⟩ => Quotient.sound ⟨k, by rw [hiter, hk]⟩)
      invFun := Quotient.lift (fun b => Quotient.mk (sameOrbSetoid p) (e.symm b))
        (fun a b ⟨k, hk⟩ => Quotient.sound ⟨k, by
          apply e.injective
          rw [← hiter, e.apply_symm_apply, e.apply_symm_apply, hk]⟩)
      left_inv := fun q => Quotient.inductionOn q fun a => by simp
      right_inv := fun q => Quotient.inductionOn q fun b => by simp }

theorem cycleCount_conj {α : Type*} [Fintype α] (f p : Equiv.Perm α) :
    cycleCount (f * p * f⁻¹) = cycleCount p := by
  have heq : f * p * f⁻¹ = f.permCongr p := by
    ext x; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  rw [heq]
  exact cycleCount_congr_equiv f p

theorem cycleCount_mul_comm {α : Type*} [Fintype α] (p q : Equiv.Perm α) :
    cycleCount (p * q) = cycleCount (q * p) := by
  have : q * (p * q) * q⁻¹ = q * p := by group
  rw [← this, cycleCount_conj]

theorem cycleCount_inv {α : Type*} [Fintype α] (p : Equiv.Perm α) :
    cycleCount p⁻¹ = cycleCount p := by
  unfold cycleCount
  refine Nat.card_congr
    { toFun := Quotient.lift (fun a => Quotient.mk (sameOrbSetoid p) a)
        (fun a b h => Quotient.sound ((sameOrb_inv_iff p a b).1 h))
      invFun := Quotient.lift (fun a => Quotient.mk (sameOrbSetoid p⁻¹) a)
        (fun a b h => Quotient.sound ((sameOrb_inv_iff p a b).2 h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-! ### 2. Induced sub-permutation on a subtype -/

/-- First return time `k ≥ 1` of `p` to predicate `s`. -/
noncomputable def firstReturn {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) : ℕ :=
  letI := Classical.decPred s
  Nat.find (show ∃ k, 0 < k ∧ s (p^[k] x.1) from by
    obtain ⟨n, hn, hnx⟩ := exists_period_pos p x.1
    exact ⟨n, hn, hnx.symm ▸ x.2⟩)

theorem firstReturn_pos {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) : 0 < firstReturn p s x := by
  classical exact (Nat.find_spec (show ∃ k, 0 < k ∧ s (p^[k] x.1) from by
    obtain ⟨n, hn, hnx⟩ := exists_period_pos p x.1; exact ⟨n, hn, hnx.symm ▸ x.2⟩)).1

theorem firstReturn_mem {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) : s (p^[firstReturn p s x] x.1) := by
  classical exact (Nat.find_spec (show ∃ k, 0 < k ∧ s (p^[k] x.1) from by
    obtain ⟨n, hn, hnx⟩ := exists_period_pos p x.1; exact ⟨n, hn, hnx.symm ▸ x.2⟩)).2

theorem firstReturn_min {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) {j : ℕ} (hj0 : 0 < j) (hj : j < firstReturn p s x) :
    ¬ s (p^[j] x.1) := by
  classical
  intro hs
  exact Nat.find_min (show ∃ k, 0 < k ∧ s (p^[k] x.1) from by
    obtain ⟨n, hn, hnx⟩ := exists_period_pos p x.1; exact ⟨n, hn, hnx.symm ▸ x.2⟩) hj ⟨hj0, hs⟩

private theorem inv_iterate_cancel {α : Type*} (p : Equiv.Perm α) (k : ℕ) (a : α) :
    (⇑(p⁻¹))^[k] (p^[k] a) = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]; simp

private theorem iterate_inv_cancel {α : Type*} (p : Equiv.Perm α) (k : ℕ) (a : α) :
    p^[k] ((⇑(p⁻¹))^[k] a) = a := by
  simpa using inv_iterate_cancel p⁻¹ k a

private theorem firstReturn_inv_eq {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) :
    let y : {a : α // s a} := ⟨p^[firstReturn p s x] x.1, firstReturn_mem p s x⟩
    firstReturn p⁻¹ s y = firstReturn p s x := by
  intro y
  set k := firstReturn p s x
  have hk0 : 0 < k := firstReturn_pos p s x
  have hy_ret : (⇑(p⁻¹))^[k] y.1 = x.1 := inv_iterate_cancel p k x.1
  have hle : firstReturn p⁻¹ s y ≤ k := by
    classical exact Nat.find_min' _ ⟨hk0, hy_ret.symm ▸ x.2⟩
  by_contra hne
  have hlt : firstReturn p⁻¹ s y < k := lt_of_le_of_ne hle hne
  set j := firstReturn p⁻¹ s y
  have hj0 : 0 < j := firstReturn_pos p⁻¹ s y
  have hj_mem : s ((⇑(p⁻¹))^[j] y.1) := firstReturn_mem p⁻¹ s y
  have heq : (⇑(p⁻¹))^[j] y.1 = p^[k - j] x.1 := by
    apply (p.bijective.iterate j).injective
    rw [iterate_inv_cancel, ← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
  rw [heq] at hj_mem
  exact firstReturn_min p s x (by omega) (by omega) hj_mem

/-- The first-return induced permutation of `p` on `{a // s a}`. -/
noncomputable def inducePerm {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop) :
    Equiv.Perm {a : α // s a} where
  toFun x := ⟨p^[firstReturn p s x] x.1, firstReturn_mem p s x⟩
  invFun y := ⟨(⇑(p⁻¹))^[firstReturn p⁻¹ s y] y.1, firstReturn_mem p⁻¹ s y⟩
  left_inv x := by
    ext
    dsimp only
    rw [firstReturn_inv_eq p s x, inv_iterate_cancel]
  right_inv y := by
    ext
    dsimp only
    have h := firstReturn_inv_eq p⁻¹ s y
    simp only [inv_inv] at h
    rw [h, iterate_inv_cancel]

theorem inducePerm_apply_val {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) :
    (inducePerm p s x).1 = p^[firstReturn p s x] x.1 := rfl

theorem inducePerm_eq_of_mem {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x : {a : α // s a}) (h : s (p x.1)) :
    (inducePerm p s x).1 = p x.1 := by
  have hk : firstReturn p s x = 1 := by
    have hpos := firstReturn_pos p s x
    have hle : firstReturn p s x ≤ 1 := by
      classical exact Nat.find_min' _ ⟨Nat.zero_lt_one, by simpa using h⟩
    omega
  rw [inducePerm_apply_val, hk, Function.iterate_one]

theorem sameOrb_inducePerm_iff {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    (x y : {a : α // s a}) :
    SameOrb (inducePerm p s) x y ↔ SameOrb p x.1 y.1 := by
  constructor
  · rintro ⟨m, rfl⟩
    induction m generalizing x with
    | zero => exact sameOrb_refl p x.1
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact sameOrb_trans ⟨firstReturn p s x, rfl⟩ (ih (inducePerm p s x))
  · rintro ⟨m, hm⟩
    induction m using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp at hm
        have hxy : x = y := Subtype.ext hm
        subst hxy; exact sameOrb_refl _ _
      · have hpos : 0 < m := by omega
        have hk_le : firstReturn p s x ≤ m := by
          classical exact Nat.find_min' _ ⟨hpos, hm.symm ▸ y.2⟩
        have hrem : p^[m - firstReturn p s x] (inducePerm p s x).1 = y.1 := by
          rw [inducePerm_apply_val, ← Function.iterate_add_apply, Nat.sub_add_cancel hk_le, hm]
        have hlt : m - firstReturn p s x < m := by have := firstReturn_pos p s x; omega
        exact sameOrb_trans (sameOrb_apply_right (inducePerm p s) x)
          (ih (m - firstReturn p s x) hlt (inducePerm p s x) hrem)

theorem cycleCount_inducePerm {α : Type*} [Fintype α] (p : Equiv.Perm α) (s : α → Prop)
    [DecidablePred s] :
    cycleCount (inducePerm p s) =
      Nat.card {c : Quotient (sameOrbSetoid p) // ∃ a : α, s a ∧ Quotient.mk (sameOrbSetoid p) a = c} := by
  classical
  unfold cycleCount
  refine Nat.card_congr
    { toFun := Quotient.lift
        (fun x => ⟨Quotient.mk (sameOrbSetoid p) x.1, ⟨x.1, x.2, rfl⟩⟩)
        (fun x y h => Subtype.ext (Quotient.sound ((sameOrb_inducePerm_iff p s x y).1 h)))
      invFun := fun c =>
        let a := Classical.choose c.2
        let ha := Classical.choose_spec c.2
        Quotient.mk (sameOrbSetoid (inducePerm p s)) ⟨a, ha.1⟩
      left_inv := fun q => Quotient.inductionOn q fun x => by
        dsimp only
        set c : {c : Quotient (sameOrbSetoid p) //
            ∃ a : α, s a ∧ Quotient.mk (sameOrbSetoid p) a = c} :=
          ⟨Quotient.mk (sameOrbSetoid p) x.1, ⟨x.1, x.2, rfl⟩⟩
        have hspec := Classical.choose_spec c.2
        have hsame : SameOrb p (Classical.choose c.2) x.1 := Quotient.exact hspec.2
        exact Quotient.sound ((sameOrb_inducePerm_iff p s _ _).2 hsame)
      right_inv := fun c => by
        dsimp only
        exact Subtype.ext (Classical.choose_spec c.2).2 }

theorem cycleCount_eq_inducePerm_add_fixed {α : Type*} [Fintype α] (p : Equiv.Perm α)
    (s : α → Prop) [DecidablePred s] (hfix : ∀ a, ¬ s a → p a = a) :
    cycleCount p = cycleCount (inducePerm p s) + Fintype.card {a : α // ¬ s a} := by
  classical
  have hfix_iter : ∀ a, ¬ s a → ∀ k, p^[k] a = a := by
    intro a ha k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix a ha]
  have hfix_same : ∀ a b, ¬ s a → SameOrb p a b → a = b := by
    intro a b ha ⟨k, hk⟩; rw [hfix_iter a ha k] at hk; exact hk
  rw [cycleCount_inducePerm]
  unfold cycleCount
  have hcard : Nat.card (Quotient (sameOrbSetoid p)) =
      Nat.card ({c : Quotient (sameOrbSetoid p) //
        ∃ a : α, s a ∧ Quotient.mk (sameOrbSetoid p) a = c} ⊕ {a : α // ¬ s a}) := by
    refine Nat.card_congr
      { toFun := fun c =>
          if h : ∃ a : α, s a ∧ Quotient.mk (sameOrbSetoid p) a = c then
            Sum.inl ⟨c, h⟩
          else
            Sum.inr ⟨Quotient.out c, fun hs => h ⟨Quotient.out c, hs, Quotient.out_eq c⟩⟩
        invFun := fun
          | Sum.inl ⟨c, _⟩ => c
          | Sum.inr ⟨a, _⟩ => Quotient.mk (sameOrbSetoid p) a
        left_inv := fun c => by
          by_cases h : ∃ a : α, s a ∧ Quotient.mk (sameOrbSetoid p) a = c
          · simp [h]
          · simp [h, Quotient.out_eq]
        right_inv := fun
          | Sum.inl ⟨c, h⟩ => by simp [h]
          | Sum.inr ⟨a, ha⟩ => by
            have hno : ¬ ∃ b : α, s b ∧ Quotient.mk (sameOrbSetoid p) b =
                Quotient.mk (sameOrbSetoid p) a := by
              rintro ⟨b, hb, heq⟩
              have := hfix_same a b ha (sameOrb_symm (Quotient.exact heq))
              exact ha (this ▸ hb)
            simp only [hno, ↓reduceDIte, Sum.inr.injEq]
            apply Subtype.ext
            have hsame : SameOrb p a (Quotient.out (Quotient.mk (sameOrbSetoid p) a)) :=
              sameOrb_symm (Quotient.exact (Quotient.out_eq (Quotient.mk (sameOrbSetoid p) a)))
            exact (hfix_same a _ ha hsame).symm }
  rw [hcard, Nat.card_sum, Nat.card_eq_fintype_card (α := {a : α // ¬ s a})]

/-! ### 3. Transposition cycle-count lemma -/

theorem sameOrb_mul_swap_of_not_sameOrb {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ SameOrb p a b) :
    let q := p * Equiv.swap a b
    SameOrb q a b ∧
    (∀ x, SameOrb q x a ↔ SameOrb p x a ∨ SameOrb p x b) ∧
    (∀ x y, ¬ SameOrb p x a → ¬ SameOrb p x b → (SameOrb q x y ↔ SameOrb p x y)) := by
  intro q
  have hab : a ≠ b := fun h => hnot (h ▸ sameOrb_refl p a)
  -- For any c, if c ≠ a and c ≠ b then q c = p c.
  have hq_ne : ∀ c, c ≠ a → c ≠ b → q c = p c := by
    intro c hca hcb
    change p (Equiv.swap a b c) = p c
    rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hq_a : q a = p b := by change p (Equiv.swap a b a) = p b; simp
  have hq_b : q b = p a := by change p (Equiv.swap a b b) = p a; simp
  -- Every q-step preserves the predicate "in p-orbit of a or b", and outside it q = p
  have hout : ∀ z, ¬ SameOrb p z a → ¬ SameOrb p z b → ∀ k, q^[k] z = p^[k] z := by
    intro z hza hzb k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have h1 : p^[k] z ≠ a := fun h => hza ⟨k, h⟩
      have h2 : p^[k] z ≠ b := fun h => hzb ⟨k, h⟩
      exact hq_ne _ h1 h2
  -- Starting from a: q a = p b, then follows p^[j] b until first j ≥ 1 with p^[j] b = b
  obtain ⟨nb, hnb_pos, hnb_eq⟩ := exists_period_pos p b
  let mb := Nat.find (show ∃ k, 0 < k ∧ p^[k] b = b from ⟨nb, hnb_pos, hnb_eq⟩)
  have hmb_pos : 0 < mb := (Nat.find_spec (show ∃ k, 0 < k ∧ p^[k] b = b from ⟨nb, hnb_pos, hnb_eq⟩)).1
  have hmb_eq : p^[mb] b = b := (Nat.find_spec (show ∃ k, 0 < k ∧ p^[k] b = b from ⟨nb, hnb_pos, hnb_eq⟩)).2
  have hmb_min : ∀ j, 0 < j → j < mb → p^[j] b ≠ b := fun j hj0 hj =>
    fun heq => Nat.find_min (show ∃ k, 0 < k ∧ p^[k] b = b from ⟨nb, hnb_pos, hnb_eq⟩) hj ⟨hj0, heq⟩
  have hq_from_a : ∀ j, 0 < j → j ≤ mb → q^[j] a = p^[j] b := by
    intro j hj0 hjle
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hjz : j = 0
      · subst hjz; exact hq_a
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hnea : p^[j] b ≠ a := fun h => hnot (sameOrb_symm ⟨j, h⟩)
        have hneb : p^[j] b ≠ b := hmb_min j (by omega) (by omega)
        exact hq_ne _ hnea hneb
  have hq_ab : SameOrb q a b := ⟨mb, (hq_from_a mb hmb_pos le_rfl).trans hmb_eq⟩
  -- Symmetrically starting from b: follows p^[j] a until first return to a
  obtain ⟨na, hna_pos, hna_eq⟩ := exists_period_pos p a
  let ma := Nat.find (show ∃ k, 0 < k ∧ p^[k] a = a from ⟨na, hna_pos, hna_eq⟩)
  have hma_pos : 0 < ma := (Nat.find_spec (show ∃ k, 0 < k ∧ p^[k] a = a from ⟨na, hna_pos, hna_eq⟩)).1
  have hma_eq : p^[ma] a = a := (Nat.find_spec (show ∃ k, 0 < k ∧ p^[k] a = a from ⟨na, hna_pos, hna_eq⟩)).2
  have hma_min : ∀ j, 0 < j → j < ma → p^[j] a ≠ a := fun j hj0 hj =>
    fun heq => Nat.find_min (show ∃ k, 0 < k ∧ p^[k] a = a from ⟨na, hna_pos, hna_eq⟩) hj ⟨hj0, heq⟩
  have hq_from_b : ∀ j, 0 < j → j ≤ ma → q^[j] b = p^[j] a := by
    intro j hj0 hjle
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hjz : j = 0
      · subst hjz; exact hq_b
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        have hnea : p^[j] a ≠ a := hma_min j (by omega) (by omega)
        have hneb : p^[j] a ≠ b := fun h => hnot ⟨j, h⟩
        exact hq_ne _ hnea hneb
  -- Every element of p-orbit(a) is in q-orbit(b) = q-orbit(a), and every element of p-orbit(b) is in q-orbit(a)
  have hpin_a : ∀ x, SameOrb p x a → SameOrb q x a := by
    intro x hx
    obtain ⟨k, hk⟩ := sameOrb_symm hx
    have hred : ∃ j, 0 < j ∧ j ≤ ma ∧ p^[j] a = x := by
      let r := k % ma
      have hr : p^[r] a = x := by
        have hmul : ∀ c, p^[c * ma] a = a := by
          intro c; induction c with
          | zero => simp
          | succ c ih => rw [Nat.succ_mul, Function.iterate_add_apply, hma_eq, ih]
        have hdiv : k = (k / ma) * ma + r := by
          have := Nat.div_add_mod k ma; rw [mul_comm]; omega
        rw [hdiv, add_comm, Function.iterate_add_apply, hmul] at hk
        exact hk
      by_cases hr0 : r = 0
      · exact ⟨ma, hma_pos, le_rfl, by rw [hma_eq]; simpa [hr0] using hr⟩
      · exact ⟨r, by omega, le_of_lt (Nat.mod_lt k hma_pos), hr⟩
    obtain ⟨j, hj0, hjle, hjx⟩ := hred
    have hbx : SameOrb q b x := ⟨j, (hq_from_b j hj0 hjle).trans hjx⟩
    exact sameOrb_symm (sameOrb_trans hq_ab hbx)
  have hpin_b : ∀ x, SameOrb p x b → SameOrb q x a := by
    intro x hx
    obtain ⟨k, hk⟩ := sameOrb_symm hx
    have hred : ∃ j, 0 < j ∧ j ≤ mb ∧ p^[j] b = x := by
      let r := k % mb
      have hr : p^[r] b = x := by
        have hmul : ∀ c, p^[c * mb] b = b := by
          intro c; induction c with
          | zero => simp
          | succ c ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmb_eq, ih]
        have hdiv : k = (k / mb) * mb + r := by
          have := Nat.div_add_mod k mb; rw [mul_comm]; omega
        rw [hdiv, add_comm, Function.iterate_add_apply, hmul] at hk
        exact hk
      by_cases hr0 : r = 0
      · exact ⟨mb, hmb_pos, le_rfl, by rw [hmb_eq]; simpa [hr0] using hr⟩
      · exact ⟨r, by omega, le_of_lt (Nat.mod_lt k hmb_pos), hr⟩
    obtain ⟨j, hj0, hjle, hjx⟩ := hred
    exact sameOrb_symm ⟨j, (hq_from_a j hj0 hjle).trans hjx⟩
  refine ⟨hq_ab, fun x => ⟨fun hx => ?_, fun hx => hx.elim (hpin_a x) (hpin_b x)⟩,
    fun x y hxa hxb => ?_⟩
  · by_contra hnor
    push_neg at hnor
    obtain ⟨k, hk⟩ := hx
    rw [hout x hnor.1 hnor.2 k] at hk
    exact hnor.1 ⟨k, hk⟩
  · constructor
    · rintro ⟨k, hk⟩; rw [hout x hxa hxb k] at hk; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (hout x hxa hxb k).trans hk⟩

theorem cycleCount_mul_swap_of_not_sameOrb {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ SameOrb p a b) :
    cycleCount (p * Equiv.swap a b) + 1 = cycleCount p := by
  classical
  set q := p * Equiv.swap a b
  obtain ⟨hq_ab, hq_in, hq_out⟩ := sameOrb_mul_swap_of_not_sameOrb p hnot
  -- Bijection: Quotient (sameOrbSetoid p) ≃ Option (Quotient (sameOrbSetoid q))
  -- where none ↔ [b]_p, some [a]_q ↔ [a]_p, some [x]_q ↔ [x]_p for x ∉ [a]_p ∪ [b]_p.
  let ca_p : Quotient (sameOrbSetoid p) := Quotient.mk (sameOrbSetoid p) a
  let cb_p : Quotient (sameOrbSetoid p) := Quotient.mk (sameOrbSetoid p) b
  let ca_q : Quotient (sameOrbSetoid q) := Quotient.mk (sameOrbSetoid q) a
  have hne_ab : ca_p ≠ cb_p := fun h => hnot (Quotient.exact h)
  have hcard : Nat.card (Quotient (sameOrbSetoid p)) =
      Nat.card (Option (Quotient (sameOrbSetoid q))) := by
    refine Nat.card_congr
      { toFun := Quotient.lift
          (fun x => if SameOrb p x b then none else some (Quotient.mk (sameOrbSetoid q) x))
          (fun x y hxy => by
            by_cases hxb : SameOrb p x b
            · have hyb : SameOrb p y b := sameOrb_trans (sameOrb_symm hxy) hxb
              simp [hxb, hyb]
            · have hyb : ¬ SameOrb p y b := fun hy => hxb (sameOrb_trans hxy hy)
              simp only [hxb, hyb, ↓reduceIte, Option.some.injEq]
              by_cases hxa : SameOrb p x a
              · have hya : SameOrb p y a := sameOrb_trans (sameOrb_symm hxy) hxa
                exact Quotient.sound (sameOrb_trans ((hq_in x).2 (Or.inl hxa))
                  (sameOrb_symm ((hq_in y).2 (Or.inl hya))))
              · exact Quotient.sound ((hq_out x y hxa hxb).2 hxy))
        invFun := fun
          | none => cb_p
          | some cq =>
            Quotient.liftOn cq
              (fun x => if SameOrb q x a then ca_p else Quotient.mk (sameOrbSetoid p) x)
              (fun x y hxy => by
                by_cases hxa : SameOrb q x a
                · have hya : SameOrb q y a := sameOrb_trans (sameOrb_symm hxy) hxa
                  simp [hxa, hya]
                · have hya : ¬ SameOrb q y a := fun hy => hxa (sameOrb_trans hxy hy)
                  simp only [hxa, hya, ↓reduceIte]
                  have hnx : ¬ SameOrb p x a ∧ ¬ SameOrb p x b := by
                    rw [hq_in] at hxa; push_neg at hxa; exact hxa
                  exact Quotient.sound ((hq_out x y hnx.1 hnx.2).1 hxy))
        left_inv := fun cp => Quotient.inductionOn cp fun x => by
          change (match (if SameOrb p x b then none else some (Quotient.mk (sameOrbSetoid q) x)) with
            | none => cb_p
            | some cq => Quotient.liftOn cq
                (fun y => if SameOrb q y a then ca_p else Quotient.mk (sameOrbSetoid p) y) _) =
            Quotient.mk (sameOrbSetoid p) x
          by_cases hxb : SameOrb p x b
          · simp only [hxb, ↓reduceIte]
            exact (Quotient.sound hxb).symm
          · simp only [hxb, ↓reduceIte]
            change (if SameOrb q x a then ca_p else Quotient.mk (sameOrbSetoid p) x) = _
            by_cases hxa : SameOrb p x a
            · have hqxa : SameOrb q x a := (hq_in x).2 (Or.inl hxa)
              simp only [hqxa, ↓reduceIte]
              exact (Quotient.sound hxa).symm
            · have hqxa : ¬ SameOrb q x a := by rw [hq_in]; tauto
              simp only [hqxa, ↓reduceIte]
        right_inv := fun
          | none => by
            change (if SameOrb p b b then none else some (Quotient.mk (sameOrbSetoid q) b)) = none
            simp only [sameOrb_refl p b, ↓reduceIte]
          | some cq => Quotient.inductionOn cq fun x => by
            change Quotient.lift (fun y => if SameOrb p y b then none else some (Quotient.mk (sameOrbSetoid q) y)) _
                (if SameOrb q x a then ca_p else Quotient.mk (sameOrbSetoid p) x) =
              some (Quotient.mk (sameOrbSetoid q) x)
            by_cases hqxa : SameOrb q x a
            · simp only [hqxa, ↓reduceIte]
              change (if SameOrb p a b then none else some (Quotient.mk (sameOrbSetoid q) a)) = _
              simp only [hnot, ↓reduceIte]
              exact congrArg some (Quotient.sound (sameOrb_symm hqxa))
            · have hnx : ¬ SameOrb p x a ∧ ¬ SameOrb p x b := by
                rw [hq_in] at hqxa; push Not at hqxa; exact hqxa
              simp only [hqxa, ↓reduceIte]
              change (if SameOrb p x b then none else some (Quotient.mk (sameOrbSetoid q) x)) = _
              simp only [hnx.2, ↓reduceIte] }
  unfold cycleCount
  rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem not_sameOrb_mul_swap_of_sameOrb {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hsame : SameOrb p a b) :
    ¬ SameOrb (p * Equiv.swap a b) a b := by
  set q := p * Equiv.swap a b
  have hba : SameOrb p b a := sameOrb_symm hsame
  let m := Nat.find hba
  have hm_eq : p^[m] b = a := Nat.find_spec hba
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, Function.iterate_zero_apply] at hm_eq; exact hab hm_eq.symm
  have hm_min : ∀ j < m, p^[j] b ≠ a := fun j hj => Nat.find_min hba hj
  -- Also no j with 0 < j < m has p^[j] b = b (else m - j would also reach a!)
  have hm_neb : ∀ j, 0 < j → j < m → p^[j] b ≠ b := by
    intro j hj0 hj hret
    have hstep : p^[m - j] b = a := by
      have : p^[m - j] (p^[j] b) = p^[m] b := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hj)]
      rw [hret, hm_eq] at this; exact this
    exact hm_min (m - j) (by omega) hstep
  -- Prove q^[j] a = p^[j] b for 0 < j ≤ m, so q^[m] a = a!
  have hq_walk : ∀ j, 0 < j → j ≤ m → q^[j] a = p^[j] b := by
    intro j hj0 hjle
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hjz : j = 0
      · subst hjz; change p (Equiv.swap a b a) = p b; simp
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega) (by omega)]
        change p (Equiv.swap a b (p^[j] b)) = p (p^[j] b)
        rw [Equiv.swap_apply_of_ne_of_ne (hm_min j (by omega)) (hm_neb j (by omega) (by omega))]
  have hq_per : q^[m] a = a := (hq_walk m hm_pos le_rfl).trans hm_eq
  have hq_mul : ∀ c, q^[c * m] a = a := by
    intro c; induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, Function.iterate_add_apply, hq_per, ih]
  rintro ⟨k, hk⟩
  let r := k % m
  have hr : q^[r] a = b := by
    have hdiv : k = (k / m) * m + r := by
      have := Nat.div_add_mod k m; rw [mul_comm]; omega
    rw [hdiv, add_comm, Function.iterate_add_apply, hq_mul] at hk
    exact hk
  by_cases hr0 : r = 0
  · rw [hr0, Function.iterate_zero_apply] at hr; exact hab hr
  · have hr_lt : r < m := Nat.mod_lt k hm_pos
    rw [hq_walk r (by omega) (le_of_lt hr_lt)] at hr
    exact hm_neb r (by omega) hr_lt hr

theorem cycleCount_mul_swap_of_sameOrb {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hsame : SameOrb p a b) :
    cycleCount (p * Equiv.swap a b) = cycleCount p + 1 := by
  have hnot := not_sameOrb_mul_swap_of_sameOrb p hab hsame
  have h := cycleCount_mul_swap_of_not_sameOrb (p * Equiv.swap a b) hnot
  have hmul : p * Equiv.swap a b * Equiv.swap a b = p := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hmul] at h
  exact h.symm

theorem cycleCount_mul_swap_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (a b : α) :
    cycleCount (p * Equiv.swap a b) ≤ cycleCount p + 1 := by
  by_cases hab : a = b
  · subst hab
    have h1 : p * Equiv.swap a a = p := by
      rw [Equiv.swap_self]; exact mul_one p
    rw [h1]; omega
  · by_cases hs : SameOrb p a b
    · rw [cycleCount_mul_swap_of_sameOrb p hab hs]
    · have := cycleCount_mul_swap_of_not_sameOrb p hs; omega

/-! ### 4. Connected Euler inequality on arbitrary finite edge types -/

/-- Edge-involution permutation on `ι × Bool`. -/
def edgeAlpha (ι : Type*) : Equiv.Perm (ι × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := by rcases d with ⟨e, b⟩; simp
  right_inv d := by rcases d with ⟨e, b⟩; simp

/-- Product of edge swaps over a finite subset `S : Finset ι` (order-independent since disjoint). -/
def prodEdgeSwaps {ι : Type*} [DecidableEq ι] (S : Finset ι) : Equiv.Perm (ι × Bool) where
  toFun d := if d.1 ∈ S then (d.1, !d.2) else d
  invFun d := if d.1 ∈ S then (d.1, !d.2) else d
  left_inv d := by rcases d with ⟨e, b⟩; by_cases h : e ∈ S <;> simp [h]
  right_inv d := by rcases d with ⟨e, b⟩; by_cases h : e ∈ S <;> simp [h]

theorem prodEdgeSwaps_empty {ι : Type*} [DecidableEq ι] :
    prodEdgeSwaps (∅ : Finset ι) = 1 := by
  ext ⟨e, b⟩ <;> simp [prodEdgeSwaps]

theorem prodEdgeSwaps_univ {ι : Type*} [Fintype ι] [DecidableEq ι] :
    prodEdgeSwaps (Finset.univ : Finset ι) = edgeAlpha ι := by
  ext ⟨e, b⟩ <;> simp [prodEdgeSwaps, edgeAlpha]

theorem prodEdgeSwaps_erase {ι : Type*} [DecidableEq ι] {S : Finset ι} {e : ι} (he : e ∈ S) :
    Equiv.swap (e, false) (e, true) * prodEdgeSwaps (S.erase e) = prodEdgeSwaps S := by
  refine Equiv.ext fun ⟨e', b⟩ => ?_
  simp only [Equiv.Perm.mul_apply, prodEdgeSwaps, Equiv.coe_fn_mk]
  by_cases hee : e' = e
  · subst hee
    simp only [Finset.notMem_erase, ↓reduceIte, he]
    cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · have hne0 : (e', b) ≠ (e, false) := fun h => hee (congrArg Prod.fst h)
    have hne1 : (e', b) ≠ (e, true) := fun h => hee (congrArg Prod.fst h)
    have hne0' : (e', !b) ≠ (e, false) := fun h => hee (congrArg Prod.fst h)
    have hne1' : (e', !b) ≠ (e, true) := fun h => hee (congrArg Prod.fst h)
    by_cases hmem : e' ∈ S
    · simp only [Finset.mem_erase, hee, ne_eq, not_false_eq_true, hmem, and_self, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne hne0' hne1'
    · simp only [Finset.mem_erase, hmem, and_false, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne hne0 hne1

theorem cycleCount_mul_prodEdgeSwaps_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm (ι × Bool)) (S : Finset ι) :
    cycleCount (q * prodEdgeSwaps S) ≤ cycleCount q + S.card := by
  induction S using Finset.induction_on generalizing q with
  | empty => simp [prodEdgeSwaps_empty]
  | insert e S hne ih =>
    have hmem : e ∈ insert e S := Finset.mem_insert_self e S
    have herase : (insert e S).erase e = S := Finset.erase_insert hne
    rw [← prodEdgeSwaps_erase hmem, herase, ← mul_assoc, Finset.card_insert_of_notMem hne]
    have h1 := ih (q * Equiv.swap (e, false) (e, true))
    have h2 := cycleCount_mul_swap_le q (e, false) (e, true)
    omega

/-- Connectivity using `q`-steps and edge-flips on `S`. -/
def SubMapConnected {ι : Type*} (q : Equiv.Perm (ι × Bool)) (S : Finset ι) : Prop :=
  ∀ x y : ι × Bool,
    Relation.ReflTransGen (fun u v => q u = v ∨ (u.1 ∈ S ∧ (u.1, !u.2) = v)) x y

theorem euler_le_subMapConnected {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (S : Finset ι) (hcard : S.card = n)
    (q : Equiv.Perm (ι × Bool)) (hconn : SubMapConnected q S) :
    cycleCount q + cycleCount (q * prodEdgeSwaps S) ≤ S.card + 2 := by
  classical
  by_cases hc1 : cycleCount q ≤ 1
  · have hle := cycleCount_mul_prodEdgeSwaps_le q S
    omega
  · have hne_orbs : ∃ x y : ι × Bool, ¬ SameOrb q x y := by
      by_contra hall
      push_neg at hall
      have hsub : Subsingleton (Quotient (sameOrbSetoid q)) :=
        ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (hall x y)⟩
      have h1 : cycleCount q ≤ 1 := by
        unfold cycleCount
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.2 hsub
      omega
    obtain ⟨x₀, y₀, hxy⟩ := hne_orbs
    have hex_edge : ∃ e ∈ S, ¬ SameOrb q (e, false) (e, true) := by
      have hpath := hconn x₀ y₀
      induction hpath with
      | refl => exact absurd (sameOrb_refl q x₀) hxy
      | @tail u v _ hstep ih =>
        by_cases hxu : SameOrb q x₀ u
        · rcases hstep with rfl | ⟨heS, rfl⟩
          · exact absurd (sameOrb_trans hxu (sameOrb_apply_right q u)) hxy
          · refine ⟨u.1, heS, fun hsame => hxy ?_⟩
            rcases u with ⟨e, b⟩
            cases b
            · exact sameOrb_trans hxu hsame
            · exact sameOrb_trans hxu (sameOrb_symm hsame)
        · exact ih hxu
    obtain ⟨e, heS, hne_e⟩ := hex_edge
    set q' := q * Equiv.swap (e, false) (e, true)
    set S' := S.erase e
    have hS'_card : S'.card = n - 1 := by
      have := Finset.card_erase_of_mem heS; rw [hcard] at this; omega
    have hlt : n - 1 < n := by
      have : 0 < S.card := Finset.card_pos.2 ⟨e, heS⟩; omega
    obtain ⟨hq'_ab, hq'_in, hq'_out⟩ := sameOrb_mul_swap_of_not_sameOrb q hne_e
    have hq_to_q' : ∀ u v, SameOrb q u v → SameOrb q' u v := by
      intro u v huv
      by_cases hu0 : SameOrb q u (e, false)
      · have hv0 : SameOrb q v (e, false) := sameOrb_trans (sameOrb_symm huv) hu0
        exact sameOrb_trans ((hq'_in u).2 (Or.inl hu0)) (sameOrb_symm ((hq'_in v).2 (Or.inl hv0)))
      · by_cases hu1 : SameOrb q u (e, true)
        · have hv1 : SameOrb q v (e, true) := sameOrb_trans (sameOrb_symm huv) hu1
          exact sameOrb_trans ((hq'_in u).2 (Or.inr hu1)) (sameOrb_symm ((hq'_in v).2 (Or.inr hv1)))
        · exact (hq'_out u v hu0 hu1).2 huv
    have hsame_to_path : ∀ u v, SameOrb q' u v →
        Relation.ReflTransGen (fun a b => q' a = b ∨ (a.1 ∈ S' ∧ (a.1, !a.2) = b)) u v := by
      intro u v ⟨k, hk⟩
      subst hk
      induction k with
      | zero => exact .refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact .tail ih (Or.inl rfl)
    have hconn' : SubMapConnected q' S' := by
      intro u v
      induction hconn u v with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        rcases hstep with rfl | ⟨haS, rfl⟩
        · exact ih.trans (hsame_to_path a (q a) (hq_to_q' a (q a) (sameOrb_apply_right q a)))
        · by_cases hae : a.1 = e
          · have hsame : SameOrb q' a (a.1, !a.2) := by
              rcases a with ⟨e', b'⟩; dsimp only at hae; subst hae
              cases b'
              · exact hq'_ab
              · exact sameOrb_symm hq'_ab
            exact ih.trans (hsame_to_path _ _ hsame)
          · exact .tail ih (Or.inr ⟨Finset.mem_erase.2 ⟨hae, haS⟩, rfl⟩)
    have hih := euler_le_subMapConnected (n - 1) S' hS'_card q' hconn'
    have hprod : q' * prodEdgeSwaps S' = q * prodEdgeSwaps S := by
      rw [show q' = q * Equiv.swap (e, false) (e, true) from rfl, mul_assoc,
        prodEdgeSwaps_erase heS]
    have hcnt : cycleCount q' + 1 = cycleCount q :=
      cycleCount_mul_swap_of_not_sameOrb q hne_e
    rw [hprod] at hih
    omega
termination_by n

/-- **Connected Euler Inequality**: for any connected map `τ` on a nonempty finite edge type `ι`,
`V + F ≤ |ι| + 2`. -/
theorem euler_le_of_connected {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (τ : Equiv.Perm (ι × Bool))
    (hconn : ∀ x y : ι × Bool,
      Relation.ReflTransGen (fun u v => τ u = v ∨ (u.1, !u.2) = v) x y) :
    cycleCount τ + cycleCount (τ * edgeAlpha ι) ≤ Fintype.card ι + 2 := by
  have hsub : SubMapConnected τ Finset.univ := by
    intro x y
    induction hconn x y with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with rfl | rfl
      · exact .tail ih (Or.inl rfl)
      · exact .tail ih (Or.inr ⟨Finset.mem_univ _, rfl⟩)
  have h := euler_le_subMapConnected (Fintype.card ι) Finset.univ Finset.card_univ τ hsub
  rwa [prodEdgeSwaps_univ, Finset.card_univ] at h

/-! ### 5. Semantic bridges to `KnotVolume.PlaneMaps` -/

theorem iterN_eq_iterate (g : ℕ → ℕ) : ∀ (n x : ℕ), iterN g n x = g^[n] x
  | 0, _ => rfl
  | n + 1, x => by
    show iterN g n (g x) = g^[n + 1] x
    rw [iterN_eq_iterate g n (g x), Function.iterate_succ_apply]

private theorem orbitMinAux_le {E : ℕ} (g : Dart E → Dart E) :
    ∀ (n : ℕ) (d : Dart E) (acc : ℕ), orbitMinAux g n d acc ≤ acc
  | 0, _, _ => le_rfl
  | n + 1, d, acc => (orbitMinAux_le g n (g d) (min acc (dartCode d))).trans (min_le_left _ _)

private theorem orbitMinAux_le_iter {E : ℕ} (g : Dart E → Dart E) :
    ∀ (n k : ℕ) (d : Dart E) (acc : ℕ), k < n →
      orbitMinAux g n d acc ≤ dartCode (g^[k] d)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, d, acc, _ =>
      (orbitMinAux_le g n (g d) (min acc (dartCode d))).trans (min_le_right _ _)
  | n + 1, k + 1, d, acc, hk => by
      have h := orbitMinAux_le_iter g n k (g d) (min acc (dartCode d)) (Nat.lt_of_succ_lt_succ hk)
      show orbitMinAux g n (g d) (min acc (dartCode d)) ≤ dartCode (g^[k + 1] d)
      simpa [Function.iterate_succ_apply] using h

private theorem orbitMinAux_mem {E : ℕ} (g : Dart E → Dart E) :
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

private theorem perm_iter_lt_2E {E : ℕ} (g : Equiv.Perm (Dart E)) (d : Dart E) (k : ℕ) :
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

theorem orbitLabel_eq_iff_sameOrb {E : ℕ} (g : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    orbitLabel g d₁ = orbitLabel g d₂ ↔ SameOrb g d₁ d₂ := by
  have hle_all : ∀ a k, orbitLabel g a ≤ dartCode (g^[k] a) := by
    intro a k
    obtain ⟨m, hm, hmeq⟩ := perm_iter_lt_2E g a k
    rw [← hmeq]
    exact orbitMinAux_le_iter g (2 * E) m a (dartCode a) hm
  have hex : ∀ a, ∃ k, orbitLabel g a = dartCode (g^[k] a) := by
    intro a
    rcases orbitMinAux_mem g (2 * E) a (dartCode a) with h | ⟨k, _, h⟩
    · exact ⟨0, h⟩
    · exact ⟨k, h⟩
  constructor
  · intro heq
    obtain ⟨k₁, hk₁⟩ := hex d₁
    obtain ⟨k₂, hk₂⟩ := hex d₂
    have hdt : g^[k₁] d₁ = g^[k₂] d₂ := dartCode_injective (by omega)
    exact sameOrb_trans ⟨k₁, hdt⟩ (sameOrb_symm ⟨k₂, rfl⟩)
  · intro hsame
    obtain ⟨k, hk⟩ := hsame
    obtain ⟨m, hm⟩ := sameOrb_symm ⟨k, hk⟩
    apply le_antisymm
    · obtain ⟨k₂, hk₂⟩ := hex d₂
      rw [hk₂, ← hk, ← Function.iterate_add_apply]
      exact hle_all d₁ (k₂ + k)
    · obtain ⟨k₁, hk₁⟩ := hex d₁
      rw [hk₁, ← hm, ← Function.iterate_add_apply]
      exact hle_all d₂ (k₁ + m)

theorem orbitLabel_eq_self_exists {E : ℕ} (g : Equiv.Perm (Dart E)) (d : Dart E) :
    ∃ d' : Dart E, SameOrb g d d' ∧ orbitLabel g d' = dartCode d' := by
  rcases orbitMinAux_mem g (2 * E) d (dartCode d) with h | ⟨k, _, h⟩
  · exact ⟨d, sameOrb_refl g d, h⟩
  · refine ⟨g^[k] d, ⟨k, rfl⟩, ?_⟩
    rw [← (orbitLabel_eq_iff_sameOrb g d (g^[k] d)).2 ⟨k, rfl⟩]
    exact h

theorem allDarts_nodup (E : ℕ) : (allDarts E).Nodup := by
  unfold allDarts
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => by simp, ?_⟩
  refine (List.nodup_finRange E).pairwise_of_forall_ne fun a _ b _ hab => ?_
  intro x hx1 hx2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hab (congrArg Prod.fst h)

theorem numVertices_eq_cycleCount {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    numVertices σ = cycleCount σ := by
  unfold numVertices vertexIds cycleCount
  rw [List.length_map]
  set reps := (allDarts E).filter fun d => vertexOf σ d == dartCode d
  have hnodup : reps.Nodup := (allDarts_nodup E).filter _
  have hmem_iff : ∀ d : Dart E, d ∈ reps ↔ orbitLabel σ d = dartCode d := by
    intro d
    simp only [reps, List.mem_filter, mem_allDarts, true_and, beq_iff_eq, vertexOf]
  have hcard : reps.length = Nat.card {d : Dart E // d ∈ reps} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun d : Dart E => d ∈ reps) = reps.toFinset by ext; simp,
      List.toFinset_card_of_nodup hnodup]
  rw [hcard]
  refine Nat.card_congr
    { toFun := fun x => Quotient.mk (sameOrbSetoid σ) x.1
      invFun := Quotient.lift
        (fun d =>
          let h := orbitLabel_eq_self_exists σ d
          ⟨Classical.choose h, (hmem_iff _).2 (Classical.choose_spec h).2⟩)
        (fun a b hab => by
          apply Subtype.ext
          have ha := Classical.choose_spec (orbitLabel_eq_self_exists σ a)
          have hb := Classical.choose_spec (orbitLabel_eq_self_exists σ b)
          have hsame : SameOrb σ (Classical.choose (orbitLabel_eq_self_exists σ a))
              (Classical.choose (orbitLabel_eq_self_exists σ b)) :=
            sameOrb_trans (sameOrb_symm ha.1) (sameOrb_trans hab hb.1)
          have hlab := (orbitLabel_eq_iff_sameOrb σ _ _).2 hsame
          rw [ha.2, hb.2] at hlab
          exact dartCode_injective hlab)
      left_inv := fun ⟨d, hd⟩ => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (orbitLabel_eq_self_exists σ d)
        have hlab := (orbitLabel_eq_iff_sameOrb σ d _).2 hspec.1
        rw [(hmem_iff d).1 hd, hspec.2] at hlab
        exact (dartCode_injective hlab).symm
      right_inv := fun q => Quotient.inductionOn q fun d =>
        Quotient.sound (sameOrb_symm (Classical.choose_spec (orbitLabel_eq_self_exists σ d)).1) }

theorem numFaces_eq_cycleCount {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    numFaces σ = cycleCount (facePerm σ) := by
  exact numVertices_eq_cycleCount (facePerm σ)

theorem numVertices_dualPerm {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    numVertices (dualPerm σ) = numFaces σ := rfl

theorem numFaces_dualPerm {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    numFaces (dualPerm σ) = numVertices σ := by
  have h : facePerm (dualPerm σ) = σ := by
    refine Equiv.ext fun ⟨e, b⟩ => ?_
    simp [facePerm, dualPerm, alphaPerm, oppositeDart]
  rw [numFaces_eq_cycleCount, h, numVertices_eq_cycleCount]

theorem isLoopless_iff {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    isLoopless σ = true ↔ ∀ e : Fin E, ¬ SameOrb σ (e, false) (e, true) := by
  unfold isLoopless
  simp only [List.all_eq_true, List.mem_finRange, true_implies, bne_iff_ne, ne_eq, vertexOf,
    orbitLabel_eq_iff_sameOrb]

/-! ### 6. Bitmask reachability bridges (`isDartConnected` and `hasNoCutVertex`) -/

private theorem finset_iter_stabilizes {α : Type*} [DecidableEq α] (U : Finset α)
    (step : Finset α → Finset α)
    (hmono : ∀ S, S ⊆ U → S ⊆ step S)
    (hsub : ∀ S, S ⊆ U → step S ⊆ U)
    (S₀ : Finset α) (hS₀ : S₀ ⊆ U) :
    step (step^[U.card] S₀) = step^[U.card] S₀ := by
  have hle_U : ∀ k, step^[k] S₀ ⊆ U := by
    intro k; induction k with
    | zero => exact hS₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
  have hinc : ∀ k, step^[k] S₀ ⊆ step^[k + 1] S₀ := fun k => by
    rw [Function.iterate_succ_apply']; exact hmono _ (hle_U k)
  have hstay : ∀ k, step^[k + 1] S₀ = step^[k] S₀ → ∀ m ≥ k, step^[m] S₀ = step^[k] S₀ := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right _ _)]
      rw [Function.iterate_succ_apply'] at hk; exact hk
  by_contra hne
  have hstrict : ∀ k ≤ U.card, (step^[k] S₀).card + 1 ≤ (step^[k + 1] S₀).card := by
    intro k hk
    have hneq : step^[k] S₀ ≠ step^[k + 1] S₀ := by
      intro heq; apply hne
      have h1 := hstay k heq.symm U.card hk
      have h2 := hstay k heq.symm (U.card + 1) (Nat.le_succ_of_le hk)
      rw [Function.iterate_succ_apply'] at h2; exact h2.trans h1.symm
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hinc k, hneq⟩)
  have hgrow : ∀ k ≤ U.card + 1, S₀.card + k ≤ (step^[k] S₀).card := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have := ih (Nat.le_of_succ_le hk)
      have := hstrict k (Nat.le_of_succ_le_succ hk); omega
  have hbig := hgrow (U.card + 1) le_rfl
  have hcap := Finset.card_le_card (hle_U (U.card + 1))
  omega

private theorem testBit_shiftLeft_one (i j : ℕ) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ j
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases heq : i = j
    · subst heq; simp
    · have hgt : 0 < j - i := by omega
      have : (1 : ℕ).testBit (j - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))
        simp [this]
      simp [this, heq]
  · have hne : i ≠ j := by omega
    simp [h, hne]

private theorem testBit_foldl_dartReachStep {E : ℕ} (σ : Equiv.Perm (Dart E)) (m : ℕ) :
    ∀ (l : List (Dart E)) (acc : ℕ) (k : ℕ),
      (l.foldl (fun a d =>
        if m.testBit (dartCode d) then
          a ||| 1 <<< dartCode (σ d) ||| 1 <<< dartCode (oppositeDart d)
        else a) acc).testBit k = true ↔
      acc.testBit k = true ∨
        ∃ d ∈ l, m.testBit (dartCode d) = true ∧
          (dartCode (σ d) = k ∨ dartCode (oppositeDart d) = k)
  | [], acc, k => by simp
  | d :: l, acc, k => by
    rw [List.foldl_cons, testBit_foldl_dartReachStep σ m l]
    by_cases hmd : m.testBit (dartCode d) = true
    · simp only [hmd, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_one,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (((ha | hs) | ho) | ⟨d', hd', hm', hEq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨d, Or.inl rfl, hmd, Or.inl hs⟩
        · exact Or.inr ⟨d, Or.inl rfl, hmd, Or.inr ho⟩
        · exact Or.inr ⟨d', Or.inr hd', hm', hEq⟩
      · rintro (ha | ⟨d', rfl | hd', hm', hEq⟩)
        · exact Or.inl (Or.inl (Or.inl ha))
        · rcases hEq with hs | ho
          · exact Or.inl (Or.inl (Or.inr hs))
          · exact Or.inl (Or.inr ho)
        · exact Or.inr ⟨d', hd', hm', hEq⟩
    · simp only [hmd, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (ha | ⟨d', hd', hm', hEq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨d', Or.inr hd', hm', hEq⟩
      · rintro (ha | ⟨d', rfl | hd', hm', hEq⟩)
        · exact Or.inl ha
        · exact absurd hm' hmd
        · exact Or.inr ⟨d', hd', hm', hEq⟩

private theorem dartReachStep_testBit {E : ℕ} (σ : Equiv.Perm (Dart E)) (m k : ℕ) :
    (dartReachStep σ m).testBit k = true ↔
      m.testBit k = true ∨
        ∃ d : Dart E, m.testBit (dartCode d) = true ∧
          (dartCode (σ d) = k ∨ dartCode (oppositeDart d) = k) := by
  unfold dartReachStep
  rw [testBit_foldl_dartReachStep]
  simp only [mem_allDarts, true_and]

/-- `isDartConnected σ = true` iff `<σ, α>` acts transitively on `Dart E`. -/
theorem isDartConnected_iff {E : ℕ} (hE : 0 < E) (σ : Equiv.Perm (Dart E)) :
    isDartConnected σ = true ↔
      ∀ x y : Dart E,
        Relation.ReflTransGen (fun u v => σ u = v ∨ oppositeDart u = v) x y := by
  let R : Dart E → Dart E → Prop := fun u v => σ u = v ∨ oppositeDart u = v
  -- Step function on Finset (Dart E) mirrored by dartReachStep on bitmasks
  let stepS : Finset (Dart E) → Finset (Dart E) := fun S =>
    Finset.univ.filter fun d =>
      d ∈ S ∨ ∃ u ∈ S, σ u = d ∨ oppositeDart u = d
  let maskOf (S : Finset (Dart E)) : ℕ → Prop := fun m =>
    (∀ d : Dart E, m.testBit (dartCode d) = true ↔ d ∈ S) ∧
    (∀ k ≥ 2 * E, m.testBit k = false)
  have hstep_sim : ∀ S m, maskOf S m → maskOf (stepS S) (dartReachStep σ m) := by
    intro S m ⟨hm, hhi⟩
    constructor
    · intro d
      rw [dartReachStep_testBit]
      simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and, hm]
      constructor
      · rintro (h | ⟨u, hu, heq | heq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, hu, Or.inl (dartCode_injective heq)⟩
        · exact Or.inr ⟨u, hu, Or.inr (dartCode_injective heq)⟩
      · rintro (h | ⟨u, hu, rfl | rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, hu, Or.inl rfl⟩
        · exact Or.inr ⟨u, hu, Or.inr rfl⟩
    · intro k hk
      cases htb : (dartReachStep σ m).testBit k with
      | false => rfl
      | true =>
        rcases (dartReachStep_testBit σ m k).1 htb with h1 | ⟨u, _, h2 | h2⟩
        · rw [hhi k hk] at h1; cases h1
        · have : dartCode (σ u) < 2 * E := by
            rcases σ u with ⟨e, b⟩; unfold dartCode; cases b <;> simp <;> omega
          omega
        · have : dartCode (oppositeDart u) < 2 * E := by
            rcases oppositeDart u with ⟨e, b⟩; unfold dartCode; cases b <;> simp <;> omega
          omega
  let d0 : Dart E := (⟨0, hE⟩, false)
  have hinit : maskOf {d0} 1 := by
    constructor
    · intro d
      have h1 : (1 : ℕ).testBit (dartCode d) = decide (0 = dartCode d) := by
        simpa using testBit_shiftLeft_one 0 (dartCode d)
      rw [h1, decide_eq_true_eq, Finset.mem_singleton]
      have hd0 : dartCode d0 = 0 := rfl
      constructor
      · intro h; exact dartCode_injective (h.symm.trans hd0.symm)
      · rintro rfl; exact hd0.symm
    · intro k hk
      have h1 : (1 : ℕ).testBit k = decide (0 = k) := by
        simpa using testBit_shiftLeft_one 0 k
      rw [h1]; simp; omega
  have hiter_sim : ∀ n, maskOf (stepS^[n] {d0}) ((dartReachStep σ)^[n] 1) := by
    intro n; induction n with
    | zero => exact hinit
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep_sim _ _ ih
  have hcardU : (Finset.univ : Finset (Dart E)).card = 2 * E := by
    simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hstab : stepS (stepS^[2 * E] {d0}) = stepS^[2 * E] {d0} := by
    rw [← hcardU]
    exact finset_iter_stabilizes Finset.univ stepS
      (fun S _ d hd => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hd⟩)
      (fun _ _ => Finset.subset_univ _) {d0} (Finset.subset_univ _)
  have hreach_iff : ∀ d : Dart E, d ∈ stepS^[2 * E] {d0} ↔ Relation.ReflTransGen R d0 d := by
    intro d
    constructor
    · suffices ∀ n (x : Dart E), x ∈ stepS^[n] {d0} → Relation.ReflTransGen R d0 x from
        this (2 * E) d
      intro n; induction n with
      | zero =>
        intro x hx
        simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hx
        subst hx; exact .refl
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [stepS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with h | ⟨u, hu, hstep⟩
        · exact ih x h
        · exact .tail (ih u hu) hstep
    · intro hpath
      induction hpath with
      | refl =>
        have hinc : ∀ n, ({d0} : Finset (Dart E)) ⊆ stepS^[n] {d0} := by
          intro n; induction n with
          | zero => exact Finset.Subset.rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact ih.trans (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ha⟩)
        exact hinc (2 * E) (Finset.mem_singleton_self d0)
      | @tail u v _ hstep ih =>
        rw [← hstab]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨u, ih, hstep⟩⟩
  -- Compare m = (dartReachStep σ)^[2*E] 1 with 2^(2*E) - 1 bit-by-bit
  have hmask_eq : (dartReachStep σ)^[2 * E] 1 = 2 ^ (2 * E) - 1 ↔
      ∀ d : Dart E, d ∈ stepS^[2 * E] {d0} := by
    obtain ⟨hm, hhi⟩ := hiter_sim (2 * E)
    have hpow : ∀ k, (2 ^ (2 * E) - 1).testBit k = decide (k < 2 * E) := fun k =>
      Nat.testBit_two_pow_sub_one (2 * E) k
    constructor
    · intro heq d
      rw [← hm d, heq, hpow]
      have : dartCode d < 2 * E := by
        rcases d with ⟨e, b⟩; unfold dartCode; cases b <;> simp <;> omega
      simp [this]
    · intro hall
      apply Nat.eq_of_testBit_eq; intro k
      rw [hpow]
      by_cases hk : k < 2 * E
      · simp only [hk, decide_true]
        let dk : Dart E := (⟨k / 2, by omega⟩, decide (k % 2 = 1))
        have hdk : dartCode dk = k := by
          unfold dartCode dk
          by_cases hmod : k % 2 = 1
          · simp [hmod]; omega
          · simp [hmod]; omega
        rw [← hdk, hm dk]
        exact hall dk
      · simp only [hk, decide_false]
        exact hhi k (by omega)
  -- R is symmetric via finite permutation period + α involution
  have hR_symm : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      have hvu : Relation.ReflTransGen R v u := by
        rcases hstep with rfl | rfl
        · obtain ⟨k, hk⟩ := sameOrb_symm (sameOrb_apply_right σ u)
          have hiter : ∀ m (a : Dart E), Relation.ReflTransGen R a (σ^[m] a) := by
            intro m a; induction m with
            | zero => exact .refl
            | succ m ihm => rw [Function.iterate_succ_apply']; exact .tail ihm (Or.inl rfl)
          have h1 := hiter k (σ u)
          rwa [hk] at h1
        · exact .single (Or.inr (by rcases u with ⟨e, b⟩; simp [oppositeDart]))
      exact hvu.trans ih
  unfold isDartConnected
  rw [iterN_eq_iterate, beq_iff_eq, hmask_eq]
  constructor
  · intro hall x y
    exact (hR_symm d0 x ((hreach_iff x).1 (hall x))).trans ((hreach_iff y).1 (hall y))
  · intro hall d
    exact (hreach_iff d).2 (hall d0 d)

theorem isDartConnected_dualPerm {E : ℕ} (hE : 0 < E) (σ : Equiv.Perm (Dart E)) :
    isDartConnected (dualPerm σ) = isDartConnected σ := by
  have hiff : isDartConnected (dualPerm σ) = true ↔ isDartConnected σ = true := by
    rw [isDartConnected_iff hE, isDartConnected_iff hE]
    have hstep1 : ∀ (τ : Equiv.Perm (Dart E)) x y,
        (∀ a b, Relation.ReflTransGen (fun u v => τ u = v ∨ oppositeDart u = v) a b) →
        Relation.ReflTransGen (fun u v => dualPerm τ u = v ∨ oppositeDart u = v) x y := by
      intro τ x y hall
      induction hall x y with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        rcases hstep with rfl | rfl
        · have h1 : dualPerm τ (oppositeDart a) = τ a := by
            rcases a with ⟨e, b⟩; simp [dualPerm, oppositeDart]
          let Rd : Dart E → Dart E → Prop := fun u v => dualPerm τ u = v ∨ oppositeDart u = v
          have s1 : Relation.ReflTransGen Rd a (oppositeDart a) := .single (Or.inr rfl)
          have s2 : Relation.ReflTransGen Rd (oppositeDart a) (τ a) := .single (Or.inl h1)
          exact ih.trans (s1.trans s2)
        · exact .tail ih (Or.inr rfl)
    constructor
    · intro h x y
      have hd : dualPerm (dualPerm σ) = σ := by
        refine Equiv.ext fun ⟨e, b⟩ => ?_; simp [dualPerm, oppositeDart]
      rw [← hd]
      exact hstep1 (dualPerm σ) x y h
    · intro h x y
      exact hstep1 σ x y h
  cases h1 : isDartConnected (dualPerm σ) <;> cases h2 : isDartConnected σ <;> simp_all

/-! ### 7. Vertex reachability (`connectsVertices` and `hasNoCutVertex`) -/

private theorem testBit_foldl_vertexReachStep {E : ℕ} (σ : Equiv.Perm (Dart E))
    (ok : Fin E → Bool) (m : ℕ) :
    ∀ (l : List (Fin E)) (acc : ℕ) (k : ℕ),
      (l.foldl (fun a e =>
        if ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true))) then
          a ||| 1 <<< vertexOf σ (e, false) ||| 1 <<< vertexOf σ (e, true)
        else a) acc).testBit k = true ↔
      acc.testBit k = true ∨
        ∃ e ∈ l, ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) ∧
          (vertexOf σ (e, false) = k ∨ vertexOf σ (e, true) = k)
  | [], acc, k => by simp
  | e :: l, acc, k => by
    rw [List.foldl_cons, testBit_foldl_vertexReachStep σ ok m l]
    by_cases hcond : (ok e &&
        (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true)))) = true
    · have hcond' : ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) := by
        simpa [Bool.and_eq_true, Bool.or_eq_true] using hcond
      simp only [hcond, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_one,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (((ha | h0) | h1) | ⟨e', he', hok', hm', hEq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inl h0⟩
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inr h1⟩
        · exact Or.inr ⟨e', Or.inr he', hok', hm', hEq⟩
      · rintro (ha | ⟨e', rfl | he', hok', hm', hEq⟩)
        · exact Or.inl (Or.inl (Or.inl ha))
        · rcases hEq with h0 | h1
          · exact Or.inl (Or.inl (Or.inr h0))
          · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨e', he', hok', hm', hEq⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (ha | ⟨e', he', hok', hm', hEq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨e', Or.inr he', hok', hm', hEq⟩
      · rintro (ha | ⟨e', rfl | he', hok', hm', hEq⟩)
        · exact Or.inl ha
        · exfalso; apply hcond
          simp [hok', hm']
        · exact Or.inr ⟨e', he', hok', hm', hEq⟩

theorem vertexOf_mem_vertexIds {E : ℕ} (σ : Equiv.Perm (Dart E)) (d : Dart E) :
    vertexOf σ d ∈ vertexIds σ := by
  obtain ⟨d', hsame, hmin⟩ := orbitLabel_eq_self_exists σ d
  have hlab : vertexOf σ d = dartCode d' := by
    have := (orbitLabel_eq_iff_sameOrb σ d d').2 hsame
    exact this.trans hmin
  rw [hlab]
  unfold vertexIds
  refine List.mem_map.2 ⟨d', List.mem_filter.2 ⟨mem_allDarts d', by simp [vertexOf, hmin]⟩, rfl⟩

theorem mem_vertexIds_iff {E : ℕ} (σ : Equiv.Perm (Dart E)) (v : ℕ) :
    v ∈ vertexIds σ ↔ ∃ d : Dart E, vertexOf σ d = v := by
  constructor
  · intro hv
    unfold vertexIds at hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
    simp only [List.mem_filter, mem_allDarts, true_and, beq_iff_eq] at hd
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact vertexOf_mem_vertexIds σ d

/-- Edge-adjacency step between vertices `v₁, v₂ : ℕ` via edges with `ok e = true`. -/
def VertexAdj {E : ℕ} (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (v₁ v₂ : ℕ) : Prop :=
  ∃ e : Fin E, ok e = true ∧
    ((vertexOf σ (e, false) = v₁ ∧ vertexOf σ (e, true) = v₂) ∨
     (vertexOf σ (e, true) = v₁ ∧ vertexOf σ (e, false) = v₂))

theorem vertexAdj_symm {E : ℕ} {σ : Equiv.Perm (Dart E)} {ok : Fin E → Bool} {u v : ℕ}
    (h : VertexAdj σ ok u v) : VertexAdj σ ok v u := by
  rcases h with ⟨e, hok, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, hok, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, hok, Or.inl ⟨h2, h1⟩⟩

theorem vertexReach_symm {E : ℕ} {σ : Equiv.Perm (Dart E)} {ok : Fin E → Bool} {u v : ℕ}
    (h : Relation.ReflTransGen (VertexAdj σ ok) u v) :
    Relation.ReflTransGen (VertexAdj σ ok) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (vertexAdj_symm hstep)).trans ih

theorem connectsVertices_iff {E : ℕ} (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool)
    (vs : List ℕ) (hvs : ∀ v ∈ vs, v < 2 * E) :
    connectsVertices σ ok vs = true ↔
      ∀ u ∈ vs, ∀ v ∈ vs, Relation.ReflTransGen (VertexAdj σ ok) u v := by
  classical
  cases vs with
  | nil => simp [connectsVertices]
  | cons u₀ rest =>
    have hu₀_lt : u₀ < 2 * E := hvs u₀ (List.mem_cons_self ..)
    let U : Finset ℕ := Finset.range (2 * E)
    have hvo_lt : ∀ d : Dart E, vertexOf σ d < 2 * E := by
      intro d
      obtain ⟨d', hsame, hmin⟩ := orbitLabel_eq_self_exists σ d
      have hlab : vertexOf σ d = dartCode d' :=
        ((orbitLabel_eq_iff_sameOrb σ d d').2 hsame).trans hmin
      rw [hlab]
      rcases d' with ⟨e, b⟩; unfold dartCode; cases b <;> simp <;> omega
    let stepV : Finset ℕ → Finset ℕ := fun S =>
      U.filter fun k => k ∈ S ∨ ∃ w ∈ S, VertexAdj σ ok w k
    let maskV (S : Finset ℕ) (m : ℕ) : Prop :=
      ∀ k : ℕ, m.testBit k = true ↔ k ∈ S
    have hstep_sim : ∀ S m, S ⊆ U → maskV S m → maskV (stepV S) (vertexReachStep σ ok m) := by
      intro S m hSU hm k
      dsimp only [maskV] at hm
      unfold vertexReachStep
      rw [testBit_foldl_vertexReachStep]
      simp only [List.mem_finRange, true_and, hm, stepV, Finset.mem_filter, U, Finset.mem_range]
      constructor
      · rintro (hkS | ⟨e, hok, h0 | h1, he0 | he1⟩)
        · exact ⟨Finset.mem_range.1 (hSU hkS), Or.inl hkS⟩
        · exact ⟨he0 ▸ hvo_lt _, Or.inl (he0 ▸ h0)⟩
        · exact ⟨he1 ▸ hvo_lt _, Or.inr ⟨_, h0, ⟨e, hok, Or.inl ⟨rfl, he1⟩⟩⟩⟩
        · exact ⟨he0 ▸ hvo_lt _, Or.inr ⟨_, h1, ⟨e, hok, Or.inr ⟨rfl, he0⟩⟩⟩⟩
        · exact ⟨he1 ▸ hvo_lt _, Or.inl (he1 ▸ h1)⟩
      · rintro ⟨_, hkS | ⟨w, hwS, ⟨e, hok, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩⟩
        · exact Or.inl hkS
        · exact Or.inr ⟨e, hok, Or.inl (h1.symm ▸ hwS), Or.inr h2⟩
        · exact Or.inr ⟨e, hok, Or.inr (h1.symm ▸ hwS), Or.inl h2⟩
    have hinit : maskV {u₀} (1 <<< u₀) := by
      intro k; rw [testBit_shiftLeft_one, decide_eq_true_eq, Finset.mem_singleton, eq_comm]
    have hiter_sub : ∀ n, stepV^[n] {u₀} ⊆ U := by
      intro n; induction n with
      | zero => exact Finset.singleton_subset_iff.2 (Finset.mem_range.2 hu₀_lt)
      | succ n _ => rw [Function.iterate_succ_apply']; exact Finset.filter_subset _ _
    have hiter_sim : ∀ n, maskV (stepV^[n] {u₀}) ((vertexReachStep σ ok)^[n] (1 <<< u₀)) := by
      intro n; induction n with
      | zero => exact hinit
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep_sim _ _ (hiter_sub n) ih
    have hstab : stepV (stepV^[2 * E] {u₀}) = stepV^[2 * E] {u₀} := by
      have hc : U.card = 2 * E := Finset.card_range (2 * E)
      rw [← hc]
      exact finset_iter_stabilizes U stepV
        (fun S hSU k hk => Finset.mem_filter.2 ⟨hSU hk, Or.inl hk⟩)
        (fun _ _ => Finset.filter_subset _ _) {u₀}
        (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hu₀_lt))
    have hreach_iff : ∀ k : ℕ, k ∈ stepV^[2 * E] {u₀} ↔
        Relation.ReflTransGen (VertexAdj σ ok) u₀ k := by
      intro k
      constructor
      · suffices ∀ n (x : ℕ), x ∈ stepV^[n] {u₀} →
            Relation.ReflTransGen (VertexAdj σ ok) u₀ x from this (2 * E) k
        intro n; induction n with
        | zero =>
          intro x hx
          simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hx
          subst hx; exact .refl
        | succ n ih =>
          intro x hx
          rw [Function.iterate_succ_apply'] at hx
          simp only [stepV, Finset.mem_filter] at hx
          rcases hx.2 with h | ⟨w, hw, hstep⟩
          · exact ih x h
          · exact .tail (ih w hw) hstep
      · intro hpath
        induction hpath with
        | refl =>
          have hinc : ∀ n, ({u₀} : Finset ℕ) ⊆ stepV^[n] {u₀} := by
            intro n; induction n with
            | zero => exact Finset.Subset.rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              exact ih.trans (fun a ha => Finset.mem_filter.2 ⟨hiter_sub n ha, Or.inl ha⟩)
          exact hinc (2 * E) (Finset.mem_singleton_self u₀)
        | @tail a b _ hstep ih =>
          have hb_lt : b < 2 * E := by
            rcases hstep with ⟨e, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> rw [← h2] <;> exact hvo_lt _
          rw [← hstab]
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hb_lt, Or.inr ⟨a, ih, hstep⟩⟩
    have hsim2 := hiter_sim (2 * E)
    dsimp only [maskV] at hsim2
    unfold connectsVertices
    simp only [iterN_eq_iterate, List.all_eq_true, hsim2, hreach_iff]
    constructor
    · intro hall u hu v hv
      exact (vertexReach_symm (hall u hu)).trans (hall v hv)
    · intro hall v hv
      exact hall u₀ (List.mem_cons_self ..) v hv

theorem hasNoCutVertex_iff {E : ℕ} (σ : Equiv.Perm (Dart E)) :
    hasNoCutVertex σ = true ↔
      ∀ v ∈ vertexIds σ, ∀ u ∈ vertexIds σ, ∀ w ∈ vertexIds σ,
        u ≠ v → w ≠ v →
        Relation.ReflTransGen
          (VertexAdj σ (fun e => vertexOf σ (e, false) != v && vertexOf σ (e, true) != v)) u w := by
  have hv_lt : ∀ v ∈ vertexIds σ, v < 2 * E := by
    intro v hv
    obtain ⟨d, rfl⟩ := (mem_vertexIds_iff σ v).1 hv
    obtain ⟨d', hsame, hmin⟩ := orbitLabel_eq_self_exists σ d
    have hlab : vertexOf σ d = dartCode d' :=
      ((orbitLabel_eq_iff_sameOrb σ d d').2 hsame).trans hmin
    rw [hlab]
    rcases d' with ⟨e, b⟩; unfold dartCode; cases b <;> simp <;> omega
  unfold hasNoCutVertex
  rw [List.all_eq_true]
  constructor
  · intro hall v hv u hu w hw huv hwv
    have hconn := (connectsVertices_iff σ _ _ (fun x hx => hv_lt x (List.mem_filter.1 hx).1)).1
      (hall v hv)
    exact hconn u (List.mem_filter.2 ⟨hu, by simp [huv]⟩) w (List.mem_filter.2 ⟨hw, by simp [hwv]⟩)
  · intro hall v hv
    rw [connectsVertices_iff σ _ _ (fun x hx => hv_lt x (List.mem_filter.1 hx).1)]
    intro u hu w hw
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hu hw
    exact hall v hv u hu.1 w hw.1 hu.2 hw.2

end Tutte
end KnotVolume
