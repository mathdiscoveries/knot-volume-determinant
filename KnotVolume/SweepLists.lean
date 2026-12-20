/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.PlaneMaps
public import KnotVolume.TauBounds
public import Mathlib.Data.List.Sort

import KnotVolume.Tactics

/-!
# Lists for the kernel sweep, and their bridge to the `Finset` statements

The elimination sweep runs in the kernel on lists: labellings and edge sets are boolean lists,
spanning trees are boolean lists, critical cells are non-increasing lists of sizes. This module
defines those lists and proves that they compute the `Finset` objects of Lemmas 2 and 3:
`mapTrees_eq` (the spanning trees), `weightedTau_eq` (`τ`), `card_class_eq` and
`edgeActiveCount_class_eq` (the active-count classes of bound B), `mem_critCells` (every
critical multiset is listed) and `mem_rowsOf` (every placement of a cell is listed).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

variable {E : ℕ}

/-! ### Boolean lists as labellings and edge sets -/

/-- The `i`-th entry of a boolean list, `false` past its end. -/
def bit (l : List Bool) (i : ℕ) : Bool := l.getD i false

/-- All boolean lists of length `n`. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists_iff {n : ℕ} {l : List Bool} : l ∈ boolLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => cases l <;> simp [boolLists]
  | succ n ih =>
    cases l with
    | nil => simp [boolLists]
    | cons b l =>
      simp only [boolLists, List.mem_flatMap, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨l', hl', h⟩
        have := ih.1 hl'
        cases b <;> simp_all
      · intro h
        exact ⟨l, ih.2 h, by cases b <;> simp⟩

theorem boolLists_nodup (n : ℕ) : (boolLists n).Nodup := by
  induction n with
  | zero => simp [boolLists]
  | succ n ih =>
    simp only [boolLists]
    refine List.nodup_flatMap.2 ⟨fun l _ => by simp, ?_⟩
    refine ih.imp fun {a b} hab => ?_
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all

theorem bit_ofFn (f : Fin E → Bool) (e : Fin E) : bit (List.ofFn f) e.val = f e := by
  simp [bit, List.getD_eq_getElem?_getD]

theorem bit_eq_getElem {l : List Bool} {i : ℕ} (h : i < l.length) : bit l i = l[i] := by
  simp [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The labelling read from a boolean list: `true` is a bundle. -/
def labOf (l : List Bool) (e : Fin E) : EdgeLabel := if bit l e.val then .bundle else .path

/-- The boolean list of a labelling. -/
def labList (s : Fin E → EdgeLabel) : List Bool := List.ofFn fun e => decide (s e = .bundle)

theorem labOf_labList (s : Fin E → EdgeLabel) : labOf (labList s) = s := by
  funext e
  simp only [labOf, labList, bit_ofFn]
  cases h : s e <;> simp

theorem labList_mem (s : Fin E → EdgeLabel) : labList s ∈ boolLists E :=
  mem_boolLists_iff.2 (by simp [labList])

theorem labOf_eq_bundle {l : List Bool} {e : Fin E} : labOf l e = .bundle ↔ bit l e.val = true := by
  unfold labOf; cases bit l e.val <;> simp

/-- The edge set of a boolean list. -/
def setOf (E : ℕ) (l : List Bool) : Finset (Fin E) :=
  Finset.univ.filter fun e => bit l e.val = true

theorem mem_setOf {l : List Bool} {e : Fin E} : e ∈ setOf E l ↔ bit l e.val = true := by
  simp [setOf]

/-- The boolean list of an edge set. -/
def setList (T : Finset (Fin E)) : List Bool := List.ofFn fun e => decide (e ∈ T)

theorem setOf_setList (T : Finset (Fin E)) : setOf E (setList T) = T := by
  ext e; simp [mem_setOf, setList, bit_ofFn]

theorem setList_mem (T : Finset (Fin E)) : setList T ∈ boolLists E :=
  mem_boolLists_iff.2 (by simp [setList])

theorem setOf_injOn {l l' : List Bool} (hl : l.length = E) (hl' : l'.length = E)
    (h : setOf E l = setOf E l') : l = l' := by
  apply List.ext_getElem (hl.trans hl'.symm)
  intro i h1 h2
  have hi : i < E := hl ▸ h1
  have key : bit l i = bit l' i := by
    have := Finset.ext_iff.1 h ⟨i, hi⟩
    simp only [mem_setOf] at this
    cases hb : bit l i <;> cases hb' : bit l' i <;> simp_all
  rw [bit_eq_getElem h1, bit_eq_getElem h2] at key
  exact key

/-! ### `Finset.univ.filter` over `Fin E` as a list filter -/

theorem univ_filter_eq_toFinset (p : Fin E → Bool) :
    (Finset.univ.filter fun e => p e = true) = ((List.finRange E).filter p).toFinset := by
  ext e; simp

theorem prod_univ_filter {M : Type*} [CommMonoid M] (p : Fin E → Bool) (g : Fin E → M) :
    ∏ e ∈ Finset.univ.filter (fun e => p e = true), g e =
      (((List.finRange E).filter p).map g).prod := by
  rw [univ_filter_eq_toFinset, List.prod_toFinset _ ((List.nodup_finRange E).filter _)]

theorem card_univ_filter (p : Fin E → Bool) :
    (Finset.univ.filter fun e => p e = true).card = ((List.finRange E).filter p).length := by
  rw [univ_filter_eq_toFinset, List.toFinset_card_of_nodup ((List.nodup_finRange E).filter _)]

theorem sum_map_ite_one {α : Type*} (L : List α) (q : α → Bool) :
    (L.map fun x => if q x = true then 1 else 0).sum = (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : q x = true
    · simp [h, ih]; omega
    · simp [h, ih]

/-! ### Spanning trees as boolean lists -/

/-- Whether the boolean list `l` is a spanning tree of `σ`. -/
def isTreeList (σ : Equiv.Perm (Dart E)) (l : List Bool) : Bool :=
  ((List.finRange E).filter fun e => bit l e.val).length + 1 == numVertices σ &&
    connectsVertices σ (fun e => bit l e.val) (vertexIds σ)

/-- The spanning trees of `σ` as boolean lists. -/
def treeLists (σ : Equiv.Perm (Dart E)) : List (List Bool) := (boolLists E).filter (isTreeList σ)

theorem treeLists_length {σ : Equiv.Perm (Dart E)} {l : List Bool} (h : l ∈ treeLists σ) :
    l.length = E :=
  mem_boolLists_iff.1 (List.mem_filter.1 h).1

theorem treeLists_nodup (σ : Equiv.Perm (Dart E)) : (treeLists σ).Nodup :=
  (boolLists_nodup E).filter _

theorem mapTrees_eq (σ : Equiv.Perm (Dart E)) :
    mapTrees σ = (treeLists σ).toFinset.image (setOf E) := by
  ext T
  simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    List.mem_toFinset, treeLists, List.mem_filter, isTreeList, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, hconn⟩
    refine ⟨setList T, ⟨setList_mem T, ?_, ?_⟩, setOf_setList T⟩
    · rw [← card_univ_filter (fun e => bit (setList T) e.val)]
      show (setOf E (setList T)).card + 1 = numVertices σ
      rw [setOf_setList]; exact hc
    · have : (fun e : Fin E => bit (setList T) e.val) = fun e => decide (e ∈ T) := by
        funext e; simp [setList, bit_ofFn]
      rw [this]; exact hconn
  · rintro ⟨l, ⟨_, hc, hconn⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← card_univ_filter (fun e => bit l e.val)] at hc
      exact hc
    · have : (fun e : Fin E => decide (e ∈ setOf E l)) = fun e => bit l e.val := by
        funext e; simp [mem_setOf]
      rw [this]; exact hconn

theorem sum_mapTrees {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Dart E))
    (f : Finset (Fin E) → M) :
    ∑ T ∈ mapTrees σ, f T = ((treeLists σ).map fun l => f (setOf E l)).sum := by
  rw [mapTrees_eq, Finset.sum_image, List.sum_toFinset _ (treeLists_nodup σ)]
  intro l hl l' hl' h
  exact setOf_injOn (treeLists_length (List.mem_toFinset.1 hl))
    (treeLists_length (List.mem_toFinset.1 hl')) h

theorem card_filter_mapTrees (σ : Equiv.Perm (Dart E)) (p : Finset (Fin E) → Bool) :
    ((mapTrees σ).filter fun T => p T = true).card =
      ((treeLists σ).filter fun l => p (setOf E l)).length := by
  rw [Finset.card_filter, sum_mapTrees]
  exact sum_map_ite_one _ (fun l => p (setOf E l))

/-! ### Active sets, held edges, and the classes of bound B -/

/-- The free edge `e` holds its size in the term of tree `l`: it is free (not in `ol`), and a
bundle in the tree or a path off it. -/
def heldB (sl ol l : List Bool) (e : Fin E) : Bool :=
  !bit ol e.val && (bit sl e.val == bit l e.val)

/-- The number of free edges held by tree `l`. -/
def heldCount (E : ℕ) (sl ol l : List Bool) : ℕ := ((List.finRange E).filter (heldB sl ol l)).length

theorem activeSet_setOf (sl l : List Bool) :
    activeSet (labOf sl) (setOf E l) =
      Finset.univ.filter fun e => (bit sl e.val == bit l e.val) = true := by
  ext e
  simp only [activeSet, isActiveBool, labOf, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_setOf]
  cases h1 : bit sl e.val <;> cases h2 : bit l e.val <;> simp

theorem held_eq (sl ol l : List Bool) :
    activeSet (labOf sl) (setOf E l) ∩ (setOf E ol)ᶜ =
      Finset.univ.filter fun e => heldB sl ol l e = true := by
  rw [activeSet_setOf]
  ext e
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    mem_setOf, heldB]
  cases h : bit ol e.val <;> simp [h]

theorem held_card (sl ol l : List Bool) :
    (activeSet (labOf sl) (setOf E l) ∩ (setOf E ol)ᶜ).card = heldCount E sl ol l := by
  rw [held_eq, card_univ_filter]; rfl

theorem mem_activeSet_free {sl ol l : List Bool} {e : Fin E} (he : e ∉ setOf E ol) :
    e ∈ activeSet (labOf sl) (setOf E l) ↔ heldB sl ol l e = true := by
  have h := Finset.ext_iff.1 (held_eq (E := E) sl ol l) e
  simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and] at h
  rw [← h]
  exact ⟨fun h1 => ⟨h1, he⟩, fun h1 => h1.1⟩

/-- The trees of the class of `k` held free edges. -/
def classList (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (k : ℕ) : List (List Bool) :=
  (treeLists σ).filter fun l => heldCount E sl ol l == k

/-- The exponent `m_e` of a free edge in a list of trees: the number of trees holding it. -/
def expo (C : List (List Bool)) (sl ol : List Bool) (e : Fin E) : ℕ :=
  (C.filter fun l => heldB sl ol l e).length

/-- The free edges (not single crossings), in order. -/
def freeEdges (ol : List Bool) : List (Fin E) := (List.finRange E).filter fun e => !bit ol e.val

/-- The single crossings, in order. -/
def oneEdges (ol : List Bool) : List (Fin E) := (List.finRange E).filter fun e => bit ol e.val

theorem mem_freeEdges {ol : List Bool} {e : Fin E} : e ∈ freeEdges ol ↔ e ∉ setOf E ol := by
  simp [freeEdges, mem_setOf]

theorem freeEdges_nodup (ol : List Bool) : (freeEdges (E := E) ol).Nodup :=
  (List.nodup_finRange E).filter _

/-- Insert a natural number into a sorted list (exposed for `decide +kernel`). -/
def natInsert (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: natInsert a l

/-- Ascending insertion sort on `List ℕ` (exposed for `decide +kernel`). -/
def natSort : List ℕ → List ℕ
  | [] => []
  | a :: l => natInsert a (natSort l)

theorem natInsert_perm (a : ℕ) : ∀ l : List ℕ, (natInsert a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold natInsert
    split_ifs
    · exact List.Perm.refl _
    · exact ((natInsert_perm a l).cons b).trans (List.Perm.swap a b l)

theorem natSort_perm : ∀ l : List ℕ, (natSort l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (natInsert_perm a _).trans ((natSort_perm l).cons a)

theorem natInsert_pairwise (a : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (natInsert a l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ a
  | b :: l, h => by
    rw [List.pairwise_cons] at h
    unfold natInsert
    split_ifs with hab
    · exact List.pairwise_cons.2 ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hab
        · exact hab.trans (h.1 x hx), List.pairwise_cons.2 h⟩
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, natInsert_pairwise a h.2⟩
      rcases List.mem_cons.1 ((natInsert_perm a l).subset hx) with rfl | hx
      · omega
      · exact h.1 x hx

theorem natSort_pairwise : ∀ l : List ℕ, (natSort l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: l => natInsert_pairwise a (natSort_pairwise l)

/-- The data `(p, ms)` of a class of trees: its size and its free-edge exponents, ascending. -/
def classData (E : ℕ) (C : List (List Bool)) (sl ol : List Bool) : ℕ × List ℕ :=
  (C.length, natSort ((freeEdges (E := E) ol).map (expo C sl ol)))

/-- The held counts `k` whose class is nonempty. -/
def classKs (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : List ℕ :=
  (List.range (E + 1)).filter fun k => !(classList σ sl ol k).isEmpty

/-- Bound A's single class (every tree). -/
def sigA (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : List (ℕ × List ℕ) :=
  [classData E (treeLists σ) sl ol]

/-- Bound B's classes, by held count. -/
def sigB (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : List (ℕ × List ℕ) :=
  (classKs σ sl ol).map fun k => classData E (classList σ sl ol k) sl ol

/-- The `Finset` class of bound B for held count `k`. -/
abbrev classFin (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (k : ℕ) : Finset (Finset (Fin E)) :=
  activeCountClass (mapTrees σ) (labOf sl) (setOf E ol)ᶜ k

theorem card_class_eq (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (k : ℕ) :
    (classFin σ sl ol k).card = (classList σ sl ol k).length := by
  have h := card_filter_mapTrees σ (fun T => decide ((activeSet (labOf sl) T ∩ (setOf E ol)ᶜ).card = k))
  simp only [decide_eq_true_eq] at h
  rw [classFin, activeCountClass, h, classList]
  congr 1
  apply List.filter_congr
  intro l _
  rw [held_card, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]

theorem edgeActiveCount_class_eq (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) (k : ℕ)
    {e : Fin E} (he : e ∉ setOf E ol) :
    edgeActiveCount (classFin σ sl ol k) (labOf sl) e = expo (classList σ sl ol k) sl ol e := by
  unfold edgeActiveCount classFin activeCountClass
  rw [Finset.filter_filter]
  have h := card_filter_mapTrees σ (fun T => decide ((activeSet (labOf sl) T ∩ (setOf E ol)ᶜ).card = k ∧
    e ∈ activeSet (labOf sl) T))
  simp only [decide_eq_true_eq] at h
  rw [h, expo, classList, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro l _
  simp only [held_card, mem_activeSet_free he]
  rw [Bool.eq_iff_iff]
  simp [and_comm]

theorem card_all_eq (σ : Equiv.Perm (Dart E)) : (mapTrees σ).card = (treeLists σ).length := by
  have h := card_filter_mapTrees σ (fun _ => true)
  simpa using h

theorem edgeActiveCount_all_eq (σ : Equiv.Perm (Dart E)) (sl ol : List Bool)
    {e : Fin E} (he : e ∉ setOf E ol) :
    edgeActiveCount (mapTrees σ) (labOf sl) e = expo (treeLists σ) sl ol e := by
  unfold edgeActiveCount
  have h := card_filter_mapTrees σ (fun T => decide (e ∈ activeSet (labOf sl) T))
  simp only [decide_eq_true_eq] at h
  rw [h, expo]
  congr 1
  apply List.filter_congr
  intro l _
  simp only [mem_activeSet_free he]
  simp

/-! ### `τ` on lists -/

/-- The term of tree `l` at sizes `row`: the product of the sizes of its active edges. -/
def termL (sl l : List Bool) (row : Fin E → ℕ) : ℕ :=
  (((List.finRange E).filter fun e => bit sl e.val == bit l e.val).map row).prod

/-- `τ` at sizes `row`, summed over the tree lists. -/
def tauL (σ : Equiv.Perm (Dart E)) (sl : List Bool) (row : Fin E → ℕ) : ℕ :=
  ((treeLists σ).map fun l => termL sl l row).sum

theorem weightedTau_eq (σ : Equiv.Perm (Dart E)) (sl : List Bool) (row : Fin E → ℕ) :
    weightedTauNat (mapTrees σ) (labOf sl) row = tauL σ sl row := by
  unfold weightedTauNat tauL
  rw [sum_mapTrees]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [treeTermNat, activeSet_setOf, prod_univ_filter]
  rfl

/-! ### Critical cells -/

/-- Non-increasing lists of length `k` with entries in `[2, hi]`. -/
def descLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, hi => (List.range (hi + 1)).flatMap fun v =>
      if 2 ≤ v then (descLists k v).map (v :: ·) else []

/-- Non-increasing lists of length `k` with entries in `[2, hi]` summing to `total`. -/
def sumLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, total, _ => if total = 0 then [[]] else []
  | k + 1, total, hi => (List.range (min hi total + 1)).flatMap fun v =>
      if 2 ≤ v then (sumLists k (total - v) v).map (v :: ·) else []

theorem mem_descLists : ∀ (c : List ℕ) (hi : ℕ), c.Pairwise (· ≥ ·) → (∀ x ∈ c, 2 ≤ x ∧ x ≤ hi) →
    c ∈ descLists c.length hi
  | [], _, _, _ => by simp [descLists]
  | v :: c, hi, hc, hb => by
    rw [List.pairwise_cons] at hc
    have hv := hb v (by simp)
    have ih := mem_descLists c v hc.2 (fun x hx => ⟨(hb x (by simp [hx])).1, hc.1 x hx⟩)
    simp only [List.length_cons, descLists, List.mem_flatMap, List.mem_range]
    exact ⟨v, by omega, by simp [hv.1, ih]⟩

theorem mem_sumLists : ∀ (c : List ℕ) (hi : ℕ), c.Pairwise (· ≥ ·) → (∀ x ∈ c, 2 ≤ x ∧ x ≤ hi) →
    c ∈ sumLists c.length c.sum hi
  | [], _, _, _ => by simp [sumLists]
  | v :: c, hi, hc, hb => by
    rw [List.pairwise_cons] at hc
    have hv := hb v (by simp)
    have ih := mem_sumLists c v hc.2 (fun x hx => ⟨(hb x (by simp [hx])).1, hc.1 x hx⟩)
    simp only [List.length_cons, List.sum_cons, sumLists, List.mem_flatMap, List.mem_range]
    refine ⟨v, by omega, ?_⟩
    simp only [hv.1, ite_true, List.mem_map]
    exact ⟨c, by rwa [show v + c.sum - v = c.sum by omega], rfl⟩

/-- The critical cells of a part with `n` single crossings and `k` free edges: free sizes in
`[2, 5]` with `c ≥ 17`, and free sizes summing to `17 - n` with one above `5`. -/
def critCells (k n : ℕ) : List (List ℕ) :=
  (descLists k 5).filter (fun c => 17 ≤ c.sum + n) ++
    (sumLists k (17 - n) (17 - n)).filter (fun c => c.any (5 < ·))

theorem mem_critCells (c : List ℕ) (n : ℕ) (hc : c.Pairwise (· ≥ ·)) (h2 : ∀ x ∈ c, 2 ≤ x)
    (h17 : 17 ≤ c.sum + n) (hcrit : (∀ x ∈ c, x ≤ 5) ∨ c.sum + n = 17) :
    c ∈ critCells c.length n := by
  unfold critCells
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h5 : ∀ x ∈ c, x ≤ 5
  · left
    exact ⟨mem_descLists c 5 hc (fun x hx => ⟨h2 x hx, h5 x hx⟩), by simpa using h17⟩
  · right
    have hsum : c.sum + n = 17 := hcrit.resolve_left h5
    have hle : ∀ x ∈ c, x ≤ 17 - n := fun x hx => by
      have := List.le_sum_of_mem hx
      omega
    refine ⟨?_, ?_⟩
    · have := mem_sumLists c (17 - n) hc (fun x hx => ⟨h2 x hx, hle x hx⟩)
      rwa [show c.sum = 17 - n by omega] at this
    · push Not at h5
      obtain ⟨x, hx, hx5⟩ := h5
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨x, hx, hx5⟩

/-! ### Rows: every placement of a cell's sizes on the free edges -/

/-- A row (sizes of every edge) as a function. -/
def rowFun (row : List ℕ) (e : Fin E) : ℕ := row.getD e.val 0

theorem rowFun_ofFn (a : Fin E → ℕ) : rowFun (List.ofFn a) = a := by
  funext e; simp [rowFun, List.getD_eq_getElem?_getD]

/-- Deduplicate a list of naturals (exposed for `decide +kernel`). -/
def natDedup : List ℕ → List ℕ
  | [] => []
  | a :: l => let r := natDedup l; if r.contains a then r else a :: r

theorem mem_natDedup {a : ℕ} : ∀ {l : List ℕ}, a ∈ natDedup l ↔ a ∈ l
  | [] => by simp [natDedup]
  | b :: l => by
    simp only [natDedup, List.mem_cons]
    split_ifs with h
    · rw [List.contains_iff_mem] at h
      rw [mem_natDedup]
      exact ⟨Or.inr, fun h' => h'.elim (fun hab => hab ▸ (mem_natDedup.1 h)) id⟩
    · simp [mem_natDedup]

/-- Remove the first occurrence of `x` from `l`. -/
def eraseOne (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseOne x ys

theorem eraseOne_perm {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → (x :: eraseOne x l).Perm l
  | [], hx => by simp at hx
  | y :: ys, hx => by
    unfold eraseOne
    by_cases h : y = x
    · subst h; simp
    · have hne : (y == x) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ite_false]
      have hx' : x ∈ ys := (List.mem_cons.1 hx).resolve_left (Ne.symm h)
      exact (List.Perm.swap y x _).trans ((eraseOne_perm hx').cons y)

/-- Entries of `vs` at positions where the mask `bs` is `false`. -/
def freeAt : List Bool → List ℕ → List ℕ
  | true :: bs, _ :: vs => freeAt bs vs
  | false :: bs, v :: vs => v :: freeAt bs vs
  | _, _ => []

theorem freeAt_map {α : Type*} (p : α → Bool) (f : α → ℕ) :
    ∀ l : List α, freeAt (l.map p) (l.map f) = (l.filter fun x => !p x).map f
  | [] => rfl
  | x :: l => by cases hx : p x <;> simp [freeAt, hx, freeAt_map p f l]

/-- Exact placements of the multiset `rem` on the free positions of `bs` (`true` gets `1`,
`false` consumes one distinct element from `rem`). -/
def placeRows : List Bool → List ℕ → List (List ℕ)
  | [], _ => [[]]
  | true :: bs, rem => (placeRows bs rem).map (1 :: ·)
  | false :: bs, rem =>
    (natDedup rem).flatMap fun v => (placeRows bs (eraseOne v rem)).map (v :: ·)

theorem mem_placeRows :
    ∀ (bs : List Bool) (vs rem : List ℕ),
      bs.length = vs.length →
      (∀ i (h1 : i < bs.length) (h2 : i < vs.length), bs[i] = true → vs[i] = 1) →
      (freeAt bs vs).Perm rem →
      vs ∈ placeRows bs rem
  | [], [], _, _, _, _ => by simp [placeRows]
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | true :: bs, v :: vs, rem, hlen, h1, hperm => by
    have hv : v = 1 := h1 0 (by simp) (by simp) rfl
    subst hv
    simp only [placeRows, List.mem_map]
    refine ⟨vs, mem_placeRows bs vs rem (by simpa using hlen) (fun i hi1 hi2 hb =>
      h1 (i + 1) (by simpa using hi1) (by simpa using hi2) hb) hperm, rfl⟩
  | false :: bs, v :: vs, rem, hlen, h1, hperm => by
    simp only [freeAt] at hperm
    have hv_mem : v ∈ rem := hperm.subset (by simp)
    have hperm' : (freeAt bs vs).Perm (eraseOne v rem) :=
      (List.perm_cons v).1 (hperm.trans (eraseOne_perm hv_mem).symm)
    simp only [placeRows, List.mem_flatMap, List.mem_map]
    exact ⟨v, mem_natDedup.2 hv_mem, vs,
      mem_placeRows bs vs (eraseOne v rem) (by simpa using hlen)
        (fun i hi1 hi2 hb => h1 (i + 1) (by simpa using hi1) (by simpa using hi2) hb) hperm',
      rfl⟩

/-- The exact placements of `cell`'s sizes on the free edges (`1` on each single crossing). -/
def rowsOf (E : ℕ) (ol : List Bool) (cell : List ℕ) : List (List ℕ) :=
  placeRows ((List.finRange E).map fun e => bit ol e.val) cell

theorem mem_rowsOf (ol : List Bool) (cell : List ℕ) (a : Fin E → ℕ)
    (h1 : ∀ e, bit ol e.val = true → a e = 1)
    (hperm : ((freeEdges ol).map a).Perm cell) :
    List.ofFn a ∈ rowsOf E ol cell := by
  unfold rowsOf
  apply mem_placeRows
  · simp
  · intro i hi1 hi2 hb
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_finRange] at hb
    simp only [List.getElem_ofFn]
    exact h1 ⟨i, hi1⟩ hb
  · rw [List.ofFn_eq_map, freeAt_map]
    exact hperm

end Sweep
end KnotVolume
