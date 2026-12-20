/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.SweepCore
public import KnotVolume.CriticalLowering
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Rearrangement

import KnotVolume.Tactics

/-!
# Soundness of the kernel elimination sweep

`checkRep_sound`: if the floors, the signatures and the sweep of a class map `σ` check, then
every admissible datum on `σ` with at least `17` crossings is decided by the nerve bound or by
Adams's bound, or its row is one of the rows left for SnapPy.

The argument is the paper's. Lemma 3 (`critical_cell_lowering`) lowers the sizes to a critical
cell; its sizes sorted downward are a listed critical cell (`mem_critCells`); bounds A and B of
the signature are at most `τ` there, by the rearrangement inequality (`zipPow_sorted_le`) and the
mean bounds of Lemma 2 (`boundA_le_tau`, `boundB_le_tau`); a decided cell decides every
configuration above it (`bcbUpper_eq_of_ge_five_mod`, `weightedTauNat_mono`), and an undecided
one is expanded row by row (`walk_up`).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

variable {E : ℕ}

/-! ### Rearrangement -/

theorem zipPow_ofFn (k : ℕ) (X Y : Fin k → ℕ) :
    zipPow (List.ofFn X) (List.ofFn Y) = ∏ i, X i ^ Y i := by
  induction k with
  | zero => simp [zipPow]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, zipPow, Fin.prod_univ_succ, ih]

theorem zipPow_map (F : List (Fin E)) (g m : Fin E → ℕ) :
    zipPow (F.map g) (F.map m) = (F.map fun e => g e ^ m e).prod := by
  induction F with
  | nil => simp [zipPow]
  | cons e F ih => simp [zipPow, ih]

/-- The rearrangement inequality for products: pairing an antitone base with a monotone
exponent gives the least product over all pairings. -/
theorem rearrange_prod {k : ℕ} (X Y : Fin k → ℕ) (hX : ∀ i, 1 ≤ X i) (hXa : Antitone X)
    (hY : Monotone Y) (σ : Equiv.Perm (Fin k)) :
    ∏ i, X i ^ Y i ≤ ∏ i, X (σ i) ^ Y i := by
  have hpos : ∀ i, (0 : ℝ) < X i := fun i => by exact_mod_cast hX i
  have hanti : Antivary (fun i => (Y i : ℝ)) (fun i => Real.log (X i)) := by
    intro i j hlt
    have hx : (X i : ℝ) < X j := (Real.log_lt_log_iff (hpos i) (hpos j)).1 hlt
    have hx' : X i < X j := by exact_mod_cast hx
    have hji : j < i := by
      by_contra hcon
      push Not at hcon
      exact absurd (hXa hcon) (not_le.2 hx')
    show (Y j : ℝ) ≤ Y i
    exact_mod_cast hY hji.le
  have hsum := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  have hexp := Real.exp_le_exp.2 hsum
  rw [Real.exp_sum, Real.exp_sum] at hexp
  have key : ∀ x n : ℕ, 1 ≤ x → Real.exp ((n : ℝ) * Real.log x) = (x : ℝ) ^ n := by
    intro x n hx
    have : (0 : ℝ) < x := by exact_mod_cast hx
    rw [Real.exp_nat_mul, Real.exp_log this]
  have hL : ∏ i, Real.exp ((Y i : ℝ) * Real.log (X i : ℝ)) = ((∏ i, X i ^ Y i : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_congr rfl fun i _ => key (X i) (Y i) (hX i)
  have hR : ∏ i, Real.exp ((Y i : ℝ) * Real.log (X (σ i) : ℝ)) =
      ((∏ i, X (σ i) ^ Y i : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_congr rfl fun i _ => key (X (σ i)) (Y i) (hX (σ i))
  have hfin : ((∏ i, X i ^ Y i : ℕ) : ℝ) ≤ ((∏ i, X (σ i) ^ Y i : ℕ) : ℝ) := by
    rw [← hL, ← hR]
    exact hexp
  exact_mod_cast hfin

theorem descSort_pairwise (l : List ℕ) : (descSort l).Pairwise (fun a b => b ≤ a) := by
  unfold descSort
  rw [List.pairwise_reverse]
  exact natSort_pairwise l

theorem descSort_perm (l : List ℕ) : (descSort l).Perm l :=
  (List.reverse_perm _).trans (natSort_perm l)

theorem natSort_eq_ofFn {k : ℕ} (Y : Fin k → ℕ) :
    natSort (List.ofFn Y) = List.ofFn (Y ∘ Tuple.sort Y) := by
  have : Std.Antisymm (fun a b : ℕ => a ≤ b) := ⟨fun _ _ h1 h2 => le_antisymm h1 h2⟩
  apply List.Perm.eq_of_pairwise' (r := fun a b : ℕ => a ≤ b)
  · exact natSort_pairwise _
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact Tuple.monotone_sort Y hij.le
  · exact (natSort_perm _).trans
      ((Equiv.Perm.ofFn_comp_perm (Tuple.sort Y) Y).symm)

theorem descSort_eq_ofFn {k : ℕ} (X : Fin k → ℕ) :
    descSort (List.ofFn X) =
      List.ofFn (X ∘ Tuple.sort (fun i => OrderDual.toDual (X i))) := by
  have : Std.Antisymm (fun a b : ℕ => b ≤ a) := ⟨fun _ _ h1 h2 => le_antisymm h2 h1⟩
  apply List.Perm.eq_of_pairwise' (r := fun a b : ℕ => b ≤ a)
  · exact descSort_pairwise _
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (X i)) hij.le
  · exact (descSort_perm _).trans
      ((Equiv.Perm.ofFn_comp_perm (Tuple.sort fun i => OrderDual.toDual (X i)) X).symm)

/-- Sorting the bases down and the exponents up gives at most the product in any pairing. -/
theorem zipPow_sorted_ofFn {k : ℕ} (X Y : Fin k → ℕ) (hX1 : ∀ i, 1 ≤ X i) :
    zipPow (descSort (List.ofFn X)) (natSort (List.ofFn Y)) ≤
      ∏ i, X i ^ Y i := by
  rw [descSort_eq_ofFn, natSort_eq_ofFn, zipPow_ofFn]
  set π₁ := Tuple.sort Y
  set π₂ := Tuple.sort fun i => OrderDual.toDual (X i)
  have hanti : Antitone (X ∘ π₂) := fun i j hij =>
    Tuple.monotone_sort (fun i => OrderDual.toDual (X i)) hij
  have hmono : Monotone (Y ∘ π₁) := Tuple.monotone_sort Y
  have h1 := rearrange_prod (X ∘ π₂) (Y ∘ π₁) (fun i => hX1 _) hanti hmono (π₂⁻¹ * π₁)
  have h2 : ∏ i, (X ∘ π₂) ((π₂⁻¹ * π₁) i) ^ (Y ∘ π₁) i = ∏ i, X i ^ Y i := by
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, perm_apply_inv_self]
    exact Fintype.prod_equiv π₁ (fun i => X (π₁ i) ^ Y (π₁ i)) (fun i => X i ^ Y i)
      (fun _ => rfl)
  exact h1.trans h2.le

/-- Sorting the bases down and the exponents up gives at most the product over `F`. -/
theorem zipPow_sorted_le (F : List (Fin E)) (g m : Fin E → ℕ) (hg : ∀ e ∈ F, 1 ≤ g e) :
    zipPow (descSort (F.map g)) (natSort (F.map m)) ≤
      (F.map fun e => g e ^ m e).prod := by
  have hFX : F.map g = List.ofFn (fun i : Fin F.length => g F[i.val]) := by
    apply List.ext_getElem <;> simp
  have hFY : F.map m = List.ofFn (fun i : Fin F.length => m F[i.val]) := by
    apply List.ext_getElem <;> simp
  have hprod : (F.map fun e => g e ^ m e).prod =
      ∏ i : Fin F.length, g F[i.val] ^ m F[i.val] := by
    rw [← zipPow_map F g m, hFX, hFY, zipPow_ofFn]
  rw [hFX, hFY, hprod]
  exact zipPow_sorted_ofFn _ _ (fun i => hg _ (List.getElem_mem _))

/-! ### Bounds A and B are at most `τ` -/

theorem boundAReal_nonneg (trees : Finset (Finset (Fin E))) (s : Fin E → EdgeLabel)
    (F : Finset (Fin E)) (a : Fin E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    0 ≤ boundAReal trees s F a := by
  unfold boundAReal
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (ha e) _)

theorem root_le_boundA (C : Finset (Finset (Fin E))) (hne : C.Nonempty) (s : Fin E → EdgeLabel)
    (F : Finset (Fin E)) (a : Fin E → ℕ) (r : ℕ)
    (h : r ^ C.card ≤ C.card ^ C.card * ∏ e ∈ F, a e ^ edgeActiveCount C s e) :
    (r : ℝ) ≤ boundAReal C s F (fun e => (a e : ℝ)) := by
  have hp0 : 0 < C.card := hne.card_pos
  have hP : 0 ≤ ∏ e ∈ F, (a e : ℝ) ^ edgeActiveCount C s e :=
    Finset.prod_nonneg fun e _ => pow_nonneg (Nat.cast_nonneg _) _
  have hroot : ∏ e ∈ F, (a e : ℝ) ^ ((edgeActiveCount C s e : ℝ) / (C.card : ℝ)) =
      (∏ e ∈ F, (a e : ℝ) ^ edgeActiveCount C s e) ^ ((C.card : ℝ)⁻¹) := by
    rw [← Real.finsetProd_rpow _ _ (fun e _ => pow_nonneg (Nat.cast_nonneg _) _)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
  have hb : boundAReal C s F (fun e => (a e : ℝ)) =
      (C.card : ℝ) * (∏ e ∈ F, (a e : ℝ) ^ edgeActiveCount C s e) ^ ((C.card : ℝ)⁻¹) := by
    unfold boundAReal
    rw [hroot]
  rw [hb]
  have hR : (r : ℝ) ^ C.card ≤
      ((C.card : ℝ) * (∏ e ∈ F, (a e : ℝ) ^ edgeActiveCount C s e) ^ ((C.card : ℝ)⁻¹)) ^
        C.card := by
    rw [mul_pow, Real.rpow_inv_natCast_pow hP hp0.ne']
    have : ((r ^ C.card : ℕ) : ℝ) ≤
        ((C.card ^ C.card * ∏ e ∈ F, a e ^ edgeActiveCount C s e : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    exact this
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg r)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hP _)) hp0.ne').1 hR

theorem prod_free_eq {M : Type*} [CommMonoid M] (ol : List Bool) (g : Fin E → M) :
    ∏ e ∈ (setOf E ol)ᶜ, g e = ((freeEdges ol).map g).prod := by
  have : (setOf E ol)ᶜ = Finset.univ.filter fun e : Fin E => (!bit ol e.val) = true := by
    ext e
    simp [mem_setOf]
  rw [this, prod_univ_filter]
  rfl

/-- One class bound is at most the class's bound-A expression. -/
theorem classBound_le (sl ol : List Bool) (C : List (List Bool))
    (Cf : Finset (Finset (Fin E))) (hcard : Cf.card = C.length)
    (hm : ∀ e, e ∉ setOf E ol → edgeActiveCount Cf (labOf sl) e = expo C sl ol e)
    (a : Fin E → ℕ) (ha : ∀ e, 1 ≤ a e) :
    (classBound (descSort ((freeEdges ol).map a)) (classData E C sl ol) : ℝ) ≤
      boundAReal Cf (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) := by
  unfold classBound classData
  dsimp only
  split_ifs with hp
  · rw [Nat.cast_zero]
    exact boundAReal_nonneg _ _ _ _ fun e => Nat.cast_nonneg _
  · have hp0 : 0 < C.length := Nat.pos_of_ne_zero hp
    have hne : Cf.Nonempty := Finset.card_pos.1 (hcard ▸ hp0)
    apply root_le_boundA Cf hne (labOf sl) _ a
    rw [hcard]
    refine (iroot_pow_le hp0 _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    refine (zipPow_sorted_le (freeEdges ol) a (expo C sl ol) (fun e _ => ha e)).trans
      (le_of_eq ?_)
    rw [prod_free_eq]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [hm e (mem_freeEdges.1 he)]

theorem boundL_A_le (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (a : Fin E → ℕ)
    (ha : ∀ e, 1 ≤ a e) (h1 : ∀ e ∈ setOf E ol, a e = 1) :
    boundL (sigA σ sl ol) (descSort ((freeEdges ol).map a)) ≤
      weightedTauNat (mapTrees σ) (labOf sl) a := by
  have hc := classBound_le sl ol (treeLists σ) (mapTrees σ) (card_all_eq σ)
    (fun e he => edgeActiveCount_all_eq σ sl ol he) a ha
  have hb : boundAReal (mapTrees σ) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) ≤
      (weightedTauNat (mapTrees σ) (labOf sl) a : ℝ) := by
    rcases (mapTrees σ).eq_empty_or_nonempty with h | h
    · simp [boundAReal, weightedTauNat, h]
    · rw [weightedTauNat_cast]
      exact boundA_le_tau (mapTrees σ) h (labOf sl) (setOf E ol) _
        (fun e he => by simp [h1 e he]) (fun e _ => Nat.cast_nonneg _)
  have : (boundL (sigA σ sl ol) (descSort ((freeEdges ol).map a)) : ℝ) ≤
      (weightedTauNat (mapTrees σ) (labOf sl) a : ℝ) := by
    simp only [boundL, sigA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact hc.trans hb
  exact_mod_cast this

theorem classKs_mem_image (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) {k : ℕ}
    (hk : k ∈ classKs σ sl ol) :
    k ∈ (mapTrees σ).image fun T => (activeSet (labOf sl) T ∩ (setOf E ol)ᶜ).card := by
  rw [classKs, List.mem_filter] at hk
  have hne : classList σ sl ol k ≠ [] := by
    intro h
    rw [h] at hk
    simp at hk
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  rw [classList, List.mem_filter, beq_iff_eq] at hl
  rw [Finset.mem_image]
  refine ⟨setOf E l, ?_, ?_⟩
  · rw [mapTrees_eq]
    exact Finset.mem_image.2 ⟨l, List.mem_toFinset.2 hl.1, rfl⟩
  · rw [held_card]
    exact hl.2

theorem classKs_nodup (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) :
    (classKs σ sl ol).Nodup :=
  List.nodup_range.filter _

theorem boundL_B_le (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (a : Fin E → ℕ)
    (ha : ∀ e, 1 ≤ a e) (h1 : ∀ e ∈ setOf E ol, a e = 1) :
    boundL (sigB σ sl ol) (descSort ((freeEdges ol).map a)) ≤
      weightedTauNat (mapTrees σ) (labOf sl) a := by
  set cell := descSort ((freeEdges ol).map a)
  set f : ℕ → ℝ := fun k => (classBound cell (classData E (classList σ sl ol k) sl ol) : ℝ)
  set g : ℕ → ℝ := fun k =>
    boundAReal (classFin σ sl ol k) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ))
  have hfg : ∀ k, f k ≤ g k := fun k =>
    classBound_le sl ol (classList σ sl ol k) (classFin σ sl ol k) (card_class_eq σ sl ol k)
      (fun e he => edgeActiveCount_class_eq σ sl ol k he) a ha
  have hsum : (boundL (sigB σ sl ol) cell : ℝ) = ∑ k ∈ (classKs σ sl ol).toFinset, f k := by
    rw [List.sum_toFinset _ (classKs_nodup σ sl ol)]
    unfold boundL sigB
    rw [List.map_map, Nat.cast_list_sum, List.map_map]
    rfl
  have hsub : (classKs σ sl ol).toFinset ⊆
      (mapTrees σ).image fun T => (activeSet (labOf sl) T ∩ (setOf E ol)ᶜ).card := by
    intro k hk
    exact classKs_mem_image σ sl ol (List.mem_toFinset.1 hk)
  have hB : ∑ k ∈ (classKs σ sl ol).toFinset, f k ≤
      boundBReal (mapTrees σ) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) := by
    unfold boundBReal
    refine (Finset.sum_le_sum fun k _ => hfg k).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      boundAReal_nonneg _ _ _ _ fun e => Nat.cast_nonneg _
  have hτ := boundB_le_tau (mapTrees σ) (labOf sl) (setOf E ol) (fun e => (a e : ℝ))
    (fun e he => by simp [h1 e he]) (fun e _ => Nat.cast_nonneg _)
  rw [← weightedTauNat_cast] at hτ
  have : (boundL (sigB σ sl ol) cell : ℝ) ≤ (weightedTauNat (mapTrees σ) (labOf sl) a : ℝ) := by
    rw [hsum]
    exact hB.trans hτ
  exact_mod_cast this

theorem classGe_le (sl ol : List Bool) (C : List (List Bool))
    (Cf : Finset (Finset (Fin E))) (hcard : Cf.card = C.length)
    (hm : ∀ e, e ∉ setOf E ol → edgeActiveCount Cf (labOf sl) e = expo C sl ol e)
    (a : Fin E → ℕ) (ha : ∀ e, 1 ≤ a e) {T : ℕ}
    (h : classGe (descSort ((freeEdges ol).map a)) T (classData E C sl ol) = true) :
    (T : ℝ) ≤ boundAReal Cf (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) := by
  unfold classGe classData at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  have hp0 : 0 < C.length := Nat.pos_of_ne_zero h.1
  have hne : Cf.Nonempty := Finset.card_pos.1 (hcard ▸ hp0)
  apply root_le_boundA Cf hne (labOf sl) _ a
  rw [hcard]
  refine h.2.trans (Nat.mul_le_mul_left _ ?_)
  refine (zipPow_sorted_le (freeEdges ol) a (expo C sl ol) (fun e _ => ha e)).trans
    (le_of_eq ?_)
  rw [prod_free_eq]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [hm e (mem_freeEdges.1 he)]

theorem classGe_A_le (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (a : Fin E → ℕ)
    (ha : ∀ e, 1 ≤ a e) (h1 : ∀ e ∈ setOf E ol, a e = 1) {T : ℕ}
    (h : (sigA σ sl ol).any (classGe (descSort ((freeEdges ol).map a)) T) = true) :
    T ≤ weightedTauNat (mapTrees σ) (labOf sl) a := by
  simp only [sigA, List.any_cons, List.any_nil, Bool.or_false] at h
  have hc := classGe_le sl ol (treeLists σ) (mapTrees σ) (card_all_eq σ)
    (fun e he => edgeActiveCount_all_eq σ sl ol he) a ha h
  have hb : boundAReal (mapTrees σ) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) ≤
      (weightedTauNat (mapTrees σ) (labOf sl) a : ℝ) := by
    rcases (mapTrees σ).eq_empty_or_nonempty with hne | hne
    · simp [boundAReal, weightedTauNat, hne]
    · rw [weightedTauNat_cast]
      exact boundA_le_tau (mapTrees σ) hne (labOf sl) (setOf E ol) _
        (fun e he => by simp [h1 e he]) (fun e _ => Nat.cast_nonneg _)
  exact_mod_cast hc.trans hb

theorem clsGe_B_le (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (a : Fin E → ℕ)
    (ha : ∀ e, 1 ≤ a e) (h1 : ∀ e ∈ setOf E ol, a e = 1) {T : ℕ}
    (h : clsGe (sigB σ sl ol) (descSort ((freeEdges ol).map a)) T = true) :
    T ≤ weightedTauNat (mapTrees σ) (labOf sl) a := by
  unfold clsGe at h
  rw [Bool.or_eq_true] at h
  rcases h with hany | hbd
  · rw [sigB, List.any_eq_true] at hany
    obtain ⟨c, hc_mem, hge⟩ := hany
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc_mem
    have h1c := classGe_le sl ol (classList σ sl ol k) (classFin σ sl ol k)
      (card_class_eq σ sl ol k) (fun e he => edgeActiveCount_class_eq σ sl ol k he) a ha hge
    have hk_img := classKs_mem_image σ sl ol hk
    have hsingle : boundAReal (classFin σ sl ol k) (labOf sl) (setOf E ol)ᶜ
        (fun e => (a e : ℝ)) ≤
        boundBReal (mapTrees σ) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)) := by
      unfold boundBReal
      exact Finset.single_le_sum
        (f := fun j => boundAReal (classFin σ sl ol j) (labOf sl) (setOf E ol)ᶜ (fun e => (a e : ℝ)))
        (fun j _ => boundAReal_nonneg _ _ _ _ fun e => Nat.cast_nonneg _) hk_img
    have hτ := boundB_le_tau (mapTrees σ) (labOf sl) (setOf E ol) (fun e => (a e : ℝ))
      (fun e he => by simp [h1 e he]) (fun e _ => Nat.cast_nonneg _)
    rw [← weightedTauNat_cast] at hτ
    exact_mod_cast (h1c.trans hsingle).trans hτ
  · simp only [decide_eq_true_eq] at hbd
    exact hbd.trans (boundL_B_le σ sl ol a ha h1)

/-! ### Decisions -/

theorem nerveOK_sound {nt : List (ℕ × ℕ)} {D lo : ℕ}
    (hnt : ∀ p ∈ nt, nerveThreshold 7 p.1 = p.2) (h : nerveOK nt D lo = true) :
    nerveThreshold 7 D < lo := by
  rw [nerveOK, List.any_eq_true] at h
  obtain ⟨p, hp, hpD⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpD
  rw [← hpD.1, hnt p hp]
  exact hpD.2

theorem nerveOK_pos {nt : List (ℕ × ℕ)} {D lo : ℕ} (hnt0 : ∀ p ∈ nt, 0 < p.1)
    (h : nerveOK nt D lo = true) : 0 < D := by
  rw [nerveOK, List.any_eq_true] at h
  obtain ⟨p, hp, hpD⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpD
  rw [← hpD.1]
  exact hnt0 p hp

theorem bcbOK_sound {fl : NTree ℕ} {full : List ℕ} {lo : ℕ} (hfl : checkFloors fl = true)
    (h : bcbOK fl full lo = true) :
    0 < lo ∧ (bcbU full : ℝ) / 1000000 < 2 * Real.pi * Real.log (lo : ℝ) := by
  unfold bcbOK at h
  rw [cbvNat_eq] at h
  cases hk : fl.find? (bcbU full) with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, decide_eq_true_eq] at h
    have hc : floorCert (bcbU full) k = true := NTree.all_find? (P := floorCert) hfl hk
    have hk0 : 0 < k := floorCert_pos hc
    refine ⟨lt_of_lt_of_le hk0 h, (floorCert_sound hc).trans_le ?_⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hle : (k : ℝ) ≤ lo := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hkR hle) (by positivity)

theorem nerveOK_mono {nt : List (ℕ × ℕ)} {D lo lo' : ℕ} (hle : lo ≤ lo')
    (h : nerveOK nt D lo = true) : nerveOK nt D lo' = true := by
  rw [nerveOK, List.any_eq_true] at h ⊢
  obtain ⟨p, hp, hpD⟩ := h
  refine ⟨p, hp, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpD ⊢
  exact ⟨hpD.1, lt_of_lt_of_le hpD.2 hle⟩

theorem bcbOK_mono {fl : NTree ℕ} {full : List ℕ} {lo lo' : ℕ} (hle : lo ≤ lo')
    (h : bcbOK fl full lo = true) : bcbOK fl full lo' = true := by
  unfold bcbOK at h ⊢
  rw [cbvNat_eq] at h ⊢
  cases hk : fl.find? (bcbU full) with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, decide_eq_true_eq] at h ⊢
    exact h.trans hle

theorem decideBound_mono {nt fl D full lo lo'} (hle : lo ≤ lo')
    (h : decideBound nt fl D full lo = true) : decideBound nt fl D full lo' = true := by
  unfold decideBound at h ⊢
  rw [cbvNat_eq] at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  exact h.imp (nerveOK_mono hle) (bcbOK_mono hle)

theorem decideBound_congr {nt fl D lo} {full full' : List ℕ} (h : bcbU full = bcbU full') :
    decideBound nt fl D full lo = decideBound nt fl D full' lo := by
  unfold decideBound bcbOK
  simp only [cbvNat_eq, h]

theorem cellTarget_sound {nt : List (ℕ × ℕ)} {fl : NTree ℕ} {D : ℕ} {full : List ℕ} {T : ℕ}
    (h : cellTarget (nerveCutoff nt D) fl full = some T) :
    decideBound nt fl D full T = true := by
  unfold cellTarget nerveCutoff at h
  rw [cbvNat_eq] at h
  unfold decideBound
  rw [cbvNat_eq, Bool.or_eq_true]
  cases hn : nt.find? (fun p => p.1 == D) with
  | none =>
    rw [hn] at h
    simp only [Option.map_none] at h
    right
    unfold bcbOK
    rw [cbvNat_eq, h]
    simp
  | some p =>
    rw [hn] at h
    simp only [Option.map_some] at h
    have hnerve : nerveOK nt D (p.2 + 1) = true := by
      rw [nerveOK, List.any_eq_true]
      refine ⟨p, List.mem_of_find?_eq_some hn, ?_⟩
      simp [List.find?_some hn]
    cases hb : fl.find? (bcbU full) with
    | none =>
      rw [hb] at h
      cases h
      exact Or.inl hnerve
    | some b =>
      rw [hb] at h
      cases h
      rcases le_total (p.2 + 1) b with hle | hle
      · rw [min_eq_left hle]
        exact Or.inl hnerve
      · rw [min_eq_right hle]
        right
        unfold bcbOK
        rw [cbvNat_eq, hb]
        simp

theorem wUp_of_ge_five {k : ℕ} (hk : 5 ≤ k) : wUp k = 10149417 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  rfl

theorem cutDown_of_ge_five {k : ℕ} (hk : 5 ≤ k) : cutDown k = 12110000 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  rfl

theorem bcbU_ofFn_eq {b b' : Fin E → ℕ}
    (h : ∀ e, b e = b' e ∨ (5 ≤ b e ∧ 5 ≤ b' e)) :
    bcbU (List.ofFn b) = bcbU (List.ofFn b') := by
  unfold bcbU
  rw [sum_ofFn_eq, sum_ofFn_eq, foldr_max_ofFn, foldr_max_ofFn]
  have hw : ∀ e, wUp (b e) = wUp (b' e) := fun e => by
    rcases h e with h | ⟨h1, h2⟩
    · rw [h]
    · rw [wUp_of_ge_five h1, wUp_of_ge_five h2]
  have hc : cutDown (maxTwist b) = cutDown (maxTwist b') := by
    by_cases hall : ∀ e, b e = b' e
    · rw [show b = b' from funext hall]
    · push Not at hall
      obtain ⟨e, he⟩ := hall
      have h5 := (h e).resolve_left he
      rw [cutDown_of_ge_five (h5.1.trans (le_maxTwist b e)),
        cutDown_of_ge_five (h5.2.trans (le_maxTwist b' e))]
  rw [Finset.sum_congr rfl fun e _ => hw e, hc]

theorem rowDecided_mono {nt fl} {σ : Equiv.Perm (Dart E)} {sl : List Bool} {D : ℕ}
    {b b' : Fin E → ℕ} (hle : ∀ e, b e ≤ b' e) (h5 : ∀ e, b e = b' e ∨ 5 ≤ b e)
    (h : rowDecided nt fl σ sl D (List.ofFn b) = true) :
    rowDecided nt fl σ sl D (List.ofFn b') = true := by
  unfold rowDecided at h ⊢
  rw [rowFun_ofFn] at h ⊢
  have hU : bcbU (List.ofFn b) = bcbU (List.ofFn b') := bcbU_ofFn_eq fun e =>
    (h5 e).imp id fun h => ⟨h, h.trans (hle e)⟩
  have hτ : tauL σ sl b ≤ tauL σ sl b' := by
    rw [← weightedTau_eq, ← weightedTau_eq]
    exact weightedTauNat_mono _ _ hle
  rw [← decideBound_congr hU]
  exact decideBound_mono hτ h

/-! ### The nerve degree sum -/

theorem foldl_ite_max {α : Type*} (c : α → Prop) [DecidablePred c] (g : α → ℕ) :
    ∀ (l : List α) (acc : ℕ),
      l.foldl (fun m x => if c x then max m (g x) else m) acc = acc ∨
        ∃ x ∈ l, c x ∧ l.foldl (fun m x => if c x then max m (g x) else m) acc = g x
  | [], acc => Or.inl rfl
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rcases foldl_ite_max c g l (if c x then max acc (g x) else acc) with h | ⟨y, hy, hcy, h⟩
    · rw [h]
      split_ifs with hx
      · rcases max_choice acc (g x) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨x, by simp, hx, h'⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨y, by simp [hy], hcy, h⟩

theorem foldl_max_mem {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (acc : ℕ),
      l.foldl (fun m x => max m (g x)) acc = acc ∨
        ∃ x ∈ l, l.foldl (fun m x => max m (g x)) acc = g x
  | [], acc => Or.inl rfl
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rcases foldl_max_mem g l (max acc (g x)) with h | ⟨y, hy, h⟩
    · rw [h]
      rcases max_choice acc (g x) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨x, by simp, h'⟩
    · exact Or.inr ⟨y, by simp [hy], h⟩

/-- A positive nerve degree sum is attained: some compatible diagonal choice has a nerve edge
with end degrees at least `2` and degree sum at most `40` equal to it. -/
theorem nerveBest_attained (σ : Equiv.Perm (Dart E)) (sl ol : List Bool)
    (hD : 0 < nerveBest σ sl ol) :
    ∃ dl, diagCompatible sl ol dl E = true ∧ ∃ uv ∈ nerveEdges σ (fun e => bit dl e.val),
      2 ≤ nerveDeg σ (fun e => bit dl e.val) uv.1 ∧ 2 ≤ nerveDeg σ (fun e => bit dl e.val) uv.2 ∧
      nerveDeg σ (fun e => bit dl e.val) uv.1 + nerveDeg σ (fun e => bit dl e.val) uv.2 ≤ 40 ∧
      nerveDeg σ (fun e => bit dl e.val) uv.1 + nerveDeg σ (fun e => bit dl e.val) uv.2 =
        nerveBest σ sl ol := by
  rcases foldl_max_mem (fun dl => nerveMax σ (fun e => bit dl e.val))
      ((boolLists E).filter (fun dl => diagCompatible sl ol dl E)) 0 with h | ⟨dl, hdl, h⟩
  · have h0 : nerveBest σ sl ol = 0 := h
    rw [h0] at hD
    exact absurd hD (lt_irrefl 0)
  · rw [List.mem_filter] at hdl
    refine ⟨dl, hdl.2, ?_⟩
    have hb : nerveBest σ sl ol = nerveMax σ (fun e => bit dl e.val) := h
    rcases foldl_ite_max (fun uv : ℕ × ℕ =>
        2 ≤ nerveDeg σ (fun e => bit dl e.val) uv.1 ∧
        2 ≤ nerveDeg σ (fun e => bit dl e.val) uv.2 ∧
        nerveDeg σ (fun e => bit dl e.val) uv.1 + nerveDeg σ (fun e => bit dl e.val) uv.2 ≤ 40)
        (fun uv => nerveDeg σ (fun e => bit dl e.val) uv.1 +
          nerveDeg σ (fun e => bit dl e.val) uv.2)
        (nerveEdges σ (fun e => bit dl e.val)) 0 with h' | ⟨uv, huv, hc, h'⟩
    · have h0 : nerveMax σ (fun e => bit dl e.val) = 0 := h'
      rw [hb, h0] at hD
      exact absurd hD (lt_irrefl 0)
    · have h1 : nerveMax σ (fun e => bit dl e.val) =
          nerveDeg σ (fun e => bit dl e.val) uv.1 + nerveDeg σ (fun e => bit dl e.val) uv.2 :=
        h'
      exact ⟨uv, huv, hc.1, hc.2.1, hc.2.2, by rw [hb, h1]⟩

/-! ### The upward walk -/

/-- A property holding at `a₀` and preserved by raising an entry of at least `5` holds at every
`a` above `a₀` that differs from it only in entries of at least `5`. -/
theorem walk_up (P : (Fin E → ℕ) → Prop) (a₀ : Fin E → ℕ) (h0 : P a₀)
    (hstep : ∀ b, P b → ∀ e, 5 ≤ b e → P (Function.update b e (b e + 1))) :
    ∀ a : Fin E → ℕ, (∀ e, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) → P a := by
  intro a ha
  have hle : ∀ e, a₀ e ≤ a e := fun e => (ha e).elim (fun h => h.le) (fun h => h.2.le)
  suffices H : ∀ n (b : Fin E → ℕ), (∑ e, b e) = n + ∑ e, a₀ e →
      (∀ e, a₀ e = b e ∨ (5 ≤ a₀ e ∧ a₀ e < b e)) → P b by
    have hsum : ∑ e, a₀ e ≤ ∑ e, a e := Finset.sum_le_sum fun e _ => hle e
    exact H (∑ e, a e - ∑ e, a₀ e) a (by omega) ha
  intro n
  induction n with
  | zero =>
    intro b hb hbm
    have hle' : ∀ e, a₀ e ≤ b e := fun e => (hbm e).elim (fun h => h.le) (fun h => h.2.le)
    have hb' : b = a₀ := by
      funext e
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun e _ => hle' e).1 (by omega)
      exact (this e (Finset.mem_univ e)).symm
    rw [hb']
    exact h0
  | succ n ih =>
    intro b hb hbm
    have hex : ∃ e, a₀ e < b e := by
      by_contra hcon
      push Not at hcon
      have : ∑ e, b e ≤ ∑ e, a₀ e := Finset.sum_le_sum fun e _ => hcon e
      omega
    obtain ⟨e, he⟩ := hex
    have h5 : 5 ≤ a₀ e := ((hbm e).resolve_left (by omega)).1
    obtain ⟨c, hce, hcne⟩ : ∃ c : Fin E → ℕ, c e = b e - 1 ∧ ∀ f, f ≠ e → c f = b f :=
      ⟨Function.update b e (b e - 1), by simp, fun f hf => by simp [hf]⟩
    have hcsum : (∑ f, c f) + 1 = ∑ f, b f := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ e)
      have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ e)
      have h3 : ∑ f ∈ Finset.univ.erase e, c f = ∑ f ∈ Finset.univ.erase e, b f :=
        Finset.sum_congr rfl fun f hf => hcne f (Finset.ne_of_mem_erase hf)
      omega
    have hcm : ∀ f, a₀ f = c f ∨ (5 ≤ a₀ f ∧ a₀ f < c f) := by
      intro f
      by_cases hf : f = e
      · rw [hf, hce]
        rcases Nat.lt_or_ge (a₀ e) (b e - 1) with h | h
        · exact Or.inr ⟨h5, h⟩
        · left; omega
      · rw [hcne f hf]
        exact hbm f
    have hPc := ih c (by omega) hcm
    have hstep' := hstep c hPc e (by rw [hce]; omega)
    have hcb : Function.update c e (c e + 1) = b := by
      funext f
      by_cases hf : f = e
      · rw [hf, Function.update_self, hce]
        omega
      · rw [Function.update_of_ne hf, hcne f hf]
    rwa [hcb] at hstep'

theorem bumpAt_ofFn (n : ℕ) (b : Fin n → ℕ) (e : Fin n) :
    bumpAt (List.ofFn b) e.val = List.ofFn (Function.update b e (b e + 1)) := by
  induction n with
  | zero => exact e.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    cases e using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, bumpAt, Function.update_self, List.cons.injEq, true_and]
      congr 1
    | succ e =>
      simp only [Fin.val_succ, bumpAt]
      rw [ih (fun i => b i.succ) e]
      rw [Function.update_of_ne (Fin.succ_ne_zero e).symm, List.cons.injEq]
      refine ⟨rfl, ?_⟩
      congr 1
      funext i
      by_cases hi : i = e
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (Fin.succ_inj.1 h))]

theorem getD_ofFn (b : Fin E → ℕ) (e : Fin E) : (List.ofFn b).getD e.val 0 = b e :=
  congrFun (rowFun_ofFn b) e

/-! ### Soundness of the sweep on one class map -/

/-- The nerve decides the datum: some compatible diagonal choice has a nerve edge with end
degrees at least `2` and degree sum `D ≤ 6·7 - 2`, and `τ` exceeds `B_7(D)`. -/
def NerveDecides (X : TaitDatum 7) : Prop :=
  ∃ diag : Fin 7 → Bool, CompatibleDiag X diag ∧ ∃ uv ∈ nerveEdges X.σ diag,
    2 ≤ nerveDeg X.σ diag uv.1 ∧ 2 ≤ nerveDeg X.σ diag uv.2 ∧
    nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2 ≤ 6 * 7 - 2 ∧
    nerveThreshold 7 (nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2) < X.tau

/-- Adams's bound decides the datum: `bcbUpper(a) < 2π log τ`. -/
def BCBDecides (X : TaitDatum 7) : Prop :=
  bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ)

theorem minimumSize_pos (σ : Equiv.Perm (Dart E)) (s : Fin E → EdgeLabel) (e : Fin E) :
    1 ≤ minimumSize σ s e := by
  unfold minimumSize
  split_ifs <;> omega

/-- A decision of the part at a lower bound `lo ≤ τ(b) ≤ τ(X)`, at sizes `b` with the datum's
Adams bound, decides the datum. -/
theorem decided_of_bound {nt : List (ℕ × ℕ)} {fl : NTree ℕ}
    (hnt : ∀ p ∈ nt, nerveThreshold 7 p.1 = p.2) (hnt0 : ∀ p ∈ nt, 0 < p.1)
    (hfl : checkFloors fl = true) (X : TaitDatum 7) (sl ol : List Bool)
    (hbit : ∀ e : Fin 7, bit ol e.val = decide (X.size e = 1))
    (hbitsl : ∀ e : Fin 7, bit sl e.val = decide (X.lab e = .bundle))
    {full : List ℕ} {lo : ℕ} (b : Fin 7 → ℕ) (hfull : full.Perm (List.ofFn b))
    (hbU : bcbUpper v3 v8 b = bcbUpper v3 v8 X.size)
    (hlo : lo ≤ weightedTauNat (mapTrees X.σ) X.lab b)
    (hτ : weightedTauNat (mapTrees X.σ) X.lab b ≤ X.tau)
    (hdec : decideBound nt fl (nerveBest X.σ sl ol) full lo = true) :
    NerveDecides X ∨ BCBDecides X := by
  unfold decideBound at hdec
  rw [cbvNat_eq, Bool.or_eq_true] at hdec
  rcases hdec with hn | hb
  · left
    have hlt := nerveOK_sound hnt hn
    have hD := nerveOK_pos hnt0 hn
    obtain ⟨dl, hdl, uv, huv, h1, h2, h3, h4⟩ := nerveBest_attained X.σ sl ol hD
    refine ⟨fun e => bit dl e.val, ?_, uv, huv, h1, h2, h3, ?_⟩
    · intro e he
      show bit dl e.val = _
      have := List.all_eq_true.1 hdl e (List.mem_finRange e)
      rw [hbit e, decide_eq_false he, Bool.false_or, beq_iff_eq] at this
      rw [this, hbitsl e]
    · rw [h4]
      exact lt_of_lt_of_le hlt (hlo.trans hτ)
  · right
    obtain ⟨hlo0, hU⟩ := bcbOK_sound hfl hb
    have hb1 := bcbUpper_le_bcbU b hfull
    have hτ0 : (0 : ℝ) < lo := by exact_mod_cast hlo0
    have hlog : Real.log (lo : ℝ) ≤ Real.log (X.tau : ℝ) := by
      apply Real.log_le_log hτ0
      exact_mod_cast hlo.trans hτ
    unfold BCBDecides
    rw [← hbU]
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith

theorem sigOf_A (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) :
    (sigOf σ sl ol).A = sigA σ sl ol := by
  unfold sigOf; rfl

theorem sigOf_B (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) :
    (sigOf σ sl ol).B = sigB σ sl ol := by
  unfold sigOf; rfl

theorem sigOf_D (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) :
    (sigOf σ sl ol).D = nerveBest σ sl ol := by
  unfold sigOf; rfl

set_option maxHeartbeats 1000000 in
/-- **Soundness of the sweep on a class map.** If the BCB floors, the signatures and the sweep of
the class map `σ` check, then every admissible datum on `σ` with at least `17` crossings is
decided by the nerve bound or by Adams's bound, or its sizes are a row left for SnapPy on its
labelling. -/
theorem checkRep_sound {nt : List (ℕ × ℕ)} {fl : NTree ℕ} {sigs : NTree (Sig × List (List ℕ))}
    {lefts : List (List Bool × List Bool × List (List ℕ))} {σ : Equiv.Perm (Dart 7)}
    (hnt : ∀ p ∈ nt, nerveThreshold 7 p.1 = p.2) (hnt0 : ∀ p ∈ nt, 0 < p.1)
    (hfl : checkFloors fl = true) (hsigs : checkSigs nt fl 7 sigs = true)
    (hrep : checkRep nt fl sigs lefts σ = true)
    (X : TaitDatum 7) (hσ : X.σ = σ) (hadm : Admissible X) (hc : 17 ≤ X.crossings) :
    NerveDecides X ∨ BCBDecides X ∨
      ∃ x ∈ lefts, x.1 = labList X.lab ∧ List.ofFn X.size ∈ x.2.2 := by
  subst hσ
  have hlab : labOf (labList X.lab) = X.lab := labOf_labList _
  have hbitsl : ∀ e : Fin 7, bit (labList X.lab) e.val = decide (X.lab e = .bundle) :=
    fun e => bit_ofFn _ e
  -- the labelling
  have h1 : checkLab nt fl sigs lefts X.σ (labList X.lab) = true :=
    List.all_eq_true.1 hrep (labList X.lab) (labList_mem _)
  unfold checkLab at h1
  simp only [hlab, hadm.merge_free, Bool.false_or] at h1
  -- the single crossings
  set sl := labList X.lab with hsl
  set ones := (eligible X.σ sl).filter (fun e => decide (X.size e = 1)) with hones
  set ol := maskOf 7 ones with hol
  have hmin : ∀ e, 1 ≤ minimumSize X.σ X.lab e := minimumSize_pos X.σ X.lab
  have hbit : ∀ e : Fin 7, bit ol e.val = decide (X.size e = 1) := by
    intro e
    rw [hol, maskOf, bit_ofFn]
    by_cases he : X.size e = 1
    · rw [decide_eq_true he]
      apply decide_eq_true
      rw [hones, List.mem_filter]
      refine ⟨?_, by simp [he]⟩
      rw [eligible, List.mem_filter]
      refine ⟨List.mem_finRange e, ?_⟩
      have hb := hadm.one_bundle e he
      have hm : minimumSize X.σ X.lab e = 1 :=
        le_antisymm (he ▸ hadm.size_ge e) (hmin e)
      rw [hlab, hbitsl, hb, hm]
      simp
    · rw [decide_eq_false he]
      apply decide_eq_false
      rw [hones, List.mem_filter]
      simp [he]
  have hol_mem : ol ∈ onesLists X.σ sl :=
    List.mem_map.2 ⟨ones, List.mem_sublists.2 List.filter_sublist, rfl⟩
  have h2 := List.all_eq_true.1 h1 ol hol_mem
  have htr : twistReduced X.σ X.lab (fun e => bit ol e.val) = true := by
    have : (fun e : Fin 7 => bit ol e.val) = fun e => decide (X.size e = 1) := funext hbit
    rw [this]
    exact hadm.twist_reduced
  rw [htr, Bool.not_true, Bool.false_or] at h2
  -- the part's signature
  unfold checkPart at h2
  obtain ⟨v, hv⟩ : ∃ v, sigs.find? (sigKey (sigOf X.σ sl ol)) = some v := by
    cases hv : sigs.find? (sigKey (sigOf X.σ sl ol)) with
    | none => rw [hv] at h2; simp at h2
    | some v => exact ⟨v, rfl⟩
  rw [hv] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨hv1, hv2⟩ := h2
  have hok : sigOK nt fl 7 v.1 v.2 = true := by
    have := NTree.all_find? hsigs hv
    simp only [Bool.and_eq_true] at this
    exact this.2
  -- the part
  have hS1 : ∀ e, e ∈ setOf 7 ol ↔ X.size e = 1 := by
    intro e
    rw [mem_setOf, hbit e, decide_eq_true_eq]
  have hpart : MatchesPart (setOf 7 ol) X.size := by
    refine ⟨fun e he => (hS1 e).1 he, fun e he => ?_⟩
    have hne : X.size e ≠ 1 := fun h => (Finset.mem_compl.1 he) ((hS1 e).2 h)
    have := (hmin e).trans (hadm.size_ge e)
    omega
  obtain ⟨a₀, hcrit, hle, hmod⟩ := critical_cell_lowering 17 (setOf 7 ol) X.size hpart hc
  have ha₀pos : ∀ e, 1 ≤ a₀ e := hcrit.1.pos
  have ha₀1 : ∀ e ∈ setOf 7 ol, a₀ e = 1 := hcrit.1.1
  -- the critical cell
  set cell := descSort ((freeEdges ol).map a₀) with hcell
  set n := (oneEdges (E := 7) ol).length with hn
  have hvn : v.1.n = n := by rw [hv1]; rfl
  have hperm_edges : (freeEdges (E := 7) ol ++ oneEdges ol).Perm (List.finRange 7) := by
    have := List.filter_append_perm (fun e : Fin 7 => !bit ol e.val) (List.finRange 7)
    simp only [Bool.not_not] at this
    exact this
  have hones_map : (oneEdges (E := 7) ol).map a₀ = List.replicate n 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hn], fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    apply ha₀1
    rw [mem_setOf]
    simpa [oneEdges] using he
  have hfull : (cell ++ List.replicate n 1).Perm (List.ofFn a₀) := by
    rw [← hones_map, List.ofFn_eq_map]
    refine ((descSort_perm _).append_right _).trans ?_
    rw [← List.map_append]
    exact hperm_edges.map a₀
  have hcell_len : cell.length + n = 7 := by
    have := hfull.length_eq
    simp only [List.length_append, List.length_replicate, List.length_ofFn] at this
    exact this
  have hsumcell : cell.sum + n = ∑ e, a₀ e := by
    have := hfull.sum_eq
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at this
    rw [this, List.sum_ofFn]
  have hcellmem : ∀ x ∈ cell, ∃ e, e ∉ setOf 7 ol ∧ a₀ e = x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((descSort_perm _).subset hx)
    exact ⟨e, mem_freeEdges.1 he, rfl⟩
  have hcrit_cell : cell ∈ critCells (7 - v.1.n) v.1.n := by
    rw [hvn, show 7 - n = cell.length by omega]
    apply mem_critCells cell n (descSort_pairwise _)
    · intro x hx
      obtain ⟨e, he, rfl⟩ := hcellmem x hx
      exact hcrit.1.2 e (Finset.mem_compl.2 he)
    · rw [hsumcell]; exact hcrit.2.1
    · rcases hcrit.2.2 with h | h
      · left
        intro x hx
        obtain ⟨e, he, rfl⟩ := hcellmem x hx
        exact h e (Finset.mem_compl.2 he)
      · right; rw [hsumcell, h]
  have hcellOK := List.all_eq_true.1 hok cell hcrit_cell
  rw [Bool.or_eq_true] at hcellOK
  have hτle : weightedTauNat (mapTrees X.σ) X.lab a₀ ≤ X.tau :=
    weightedTauNat_mono _ _ hle
  rcases hcellOK with hund | hdec
  · -- an undecided cell: the upward expansion
    rw [List.contains_iff_mem] at hund
    have hne : v.2.isEmpty = false := by
      cases hv2' : v.2 with
      | nil => rw [hv2'] at hund; simp at hund
      | cons _ _ => rfl
    rw [hne, Bool.false_or] at hv2
    obtain ⟨x, hx⟩ : ∃ x, lefts.find? (fun x => x.1 == sl && x.2.1 == ol) = some x := by
      cases hx : lefts.find? (fun x => x.1 == sl && x.2.1 == ol) with
      | none => rw [hx] at hv2; simp at hv2
      | some x => exact ⟨x, rfl⟩
    rw [hx] at hv2
    have hxmem := List.mem_of_find?_eq_some hx
    have hxsl : x.1 = sl := by
      have := List.find?_some hx
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    unfold expandOK at hv2
    simp only [Bool.and_eq_true] at hv2
    obtain ⟨⟨_, hcells⟩, hclosed⟩ := hv2
    set D := (sigOf X.σ sl ol).D
    set L := x.2.2
    let P : (Fin 7 → ℕ) → Prop := fun b =>
      rowDecided nt fl X.σ sl D (List.ofFn b) = true ∨ List.ofFn b ∈ L
    have hP0 : P a₀ := by
      have hrow := List.all_eq_true.1 (List.all_eq_true.1 hcells cell hund) (List.ofFn a₀)
        (mem_rowsOf ol cell a₀ (fun e he => ha₀1 e (mem_setOf.2 he)) (descSort_perm _).symm)
      rw [Bool.or_eq_true, List.contains_iff_mem] at hrow
      exact hrow
    have hstep : ∀ b, P b → ∀ e, 5 ≤ b e → P (Function.update b e (b e + 1)) := by
      intro b hb e he
      have hle' : ∀ f, b f ≤ Function.update b e (b e + 1) f := by
        intro f
        by_cases hf : f = e
        · rw [hf, Function.update_self]; omega
        · rw [Function.update_of_ne hf]
      have h5' : ∀ f, b f = Function.update b e (b e + 1) f ∨ 5 ≤ b f := by
        intro f
        by_cases hf : f = e
        · right; rw [hf]; exact he
        · left; rw [Function.update_of_ne hf]
      rcases hb with hb | hb
      · exact Or.inl (rowDecided_mono hle' h5' hb)
      · have hcl := List.all_eq_true.1 (List.all_eq_true.1 hclosed (List.ofFn b) hb) e.val
          (List.mem_range.2 e.isLt)
        rw [getD_ofFn, bumpAt_ofFn, decide_eq_false (show ¬ b e < 5 by omega), Bool.false_or,
          Bool.or_eq_true, List.contains_iff_mem] at hcl
        exact hcl
    have hPa := walk_up P a₀ hP0 hstep X.size hmod
    rcases hPa with hrow | hleft
    · unfold rowDecided at hrow
      rw [rowFun_ofFn, ← weightedTau_eq, hlab] at hrow
      rcases decided_of_bound hnt hnt0 hfl X sl ol hbit hbitsl X.size (List.Perm.refl _)
          rfl le_rfl le_rfl hrow with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, hxmem, hxsl, hleft⟩)
  · -- a decided cell
    unfold cellDecidedAt at hdec
    have hD : v.1.D = nerveBest X.σ sl ol := by rw [hv1, sigOf_D]
    have hvA : v.1.A = sigA X.σ sl ol := by rw [hv1, sigOf_A]
    have hvB : v.1.B = sigB X.σ sl ol := by rw [hv1, sigOf_B]
    rw [hD, hvA, hvB, hvn] at hdec
    cases hT : cellTarget (nerveCutoff nt (nerveBest X.σ sl ol)) fl
        (cell ++ List.replicate n 1) with
    | none => rw [hT] at hdec; simp at hdec
    | some T =>
      simp only [hT, cbvNat_eq, Bool.or_eq_true] at hdec
      have hdecT := cellTarget_sound hT
      have hTle : T ≤ weightedTauNat (mapTrees X.σ) X.lab a₀ := by
        rw [← hlab]
        rcases hdec with hA | hB
        · exact classGe_A_le X.σ sl ol a₀ ha₀pos ha₀1 hA
        · exact clsGe_B_le X.σ sl ol a₀ ha₀pos ha₀1 hB
      have hbcb : bcbUpper v3 v8 a₀ = bcbUpper v3 v8 X.size :=
        bcbUpper_eq_of_ge_five_mod v3 v8 X.size a₀ fun e =>
          (hmod e).imp id fun h => ⟨by omega, h.1⟩
      rcases decided_of_bound hnt hnt0 hfl X sl ol hbit hbitsl a₀ hfull hbcb hTle hτle hdecT with
        h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Sweep
end KnotVolume
