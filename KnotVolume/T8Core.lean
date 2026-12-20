/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base

import KnotVolume.Tactics

/-!
# Core checkers and soundness for the `t = 8` terminal placement expansion

Defines the pure-kernel data structures and fast checkers for expanding all 717 survivor parts
of `Sweep.survivorParts8` / `Sweep.survivorCellGroups8`:
- `KeyTree`: balanced binary search tree of base-64 row keys (no eager row decoding);
- `ofGaps`: strict gap decoder rebuilding sorted key lists using `cbvNat`;
- `prodActive` / `tauFast`: fast `τ` evaluation over precomputed active edge masks;
- `placeSliceOKK` / `rowsSliceOKK` / `closeOKK` and `runPlaceChunks` / `runCloseChunks`:
  chunked placement and upward-closure checks with per-cell constant target thresholds;
- `keysValid`: single-pass strictness, range (`< 64^8`), crossing-sum (`≥ 17`), and
  single-crossing mask validation on gap-decoded key lists;
- `buildBoolTree` / `parityAtAux` / `countOddKeys`: depth-8 `GF(2)` parity table certifying exact
  `Odd τ` counts across all residual rows.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

/-! ### Key encoding, gap decoding, and balanced key trees -/

/-- Base-64 little-endian encoding of a length-8 size row. -/
def rowKey (row : List ℕ) : ℕ :=
  row.foldr (fun x acc => x + 64 * acc) 0

/-- Decode a base-64 key into an 8-entry size row. -/
def rowOfKey (k : ℕ) : List ℕ :=
  (List.range 8).map fun i => k / 64 ^ i % 64

/-- Little-endian 8-bit boolean list of a natural bitmask. -/
def bitsOf8 (m : ℕ) : List Bool :=
  (List.range 8).map fun i => (m / 2 ^ i) % 2 == 1

theorem bitsOf8_length (m : ℕ) : (bitsOf8 m).length = 8 := by
  simp [bitsOf8]

theorem bit_bitsOf8 (m : ℕ) (e : Fin 8) :
    bit (bitsOf8 m) e.val = ((m / 2 ^ e.val) % 2 == 1) := by
  simp [bitsOf8, bit, List.getD_eq_getElem?_getD, e.isLt]

theorem boolMask_bitsOf8 {m : ℕ} (hm : m < 256) : boolMask (bitsOf8 m) = m := by
  have h : bitsOf8 m = List.ofFn (fun e : Fin 8 => (m / 2 ^ e.val) % 2 == 1) := by
    apply List.ext_getElem (by simp [bitsOf8])
    intro i hi1 hi2
    rw [List.getElem_ofFn]
    simp [bitsOf8]
  rw [h, boolMask_ofFn]
  have hsplit : ∀ k : ℕ, k < 256 →
      (∑ e : Fin 8, if ((k / 2 ^ e.val) % 2 == 1) = true then 2 ^ e.val else 0) = k := by
    intro k hk
    have hsum : (∑ e : Fin 8, if ((k / 2 ^ e.val) % 2 == 1) = true then 2 ^ e.val else 0) =
        ∑ i ∈ Finset.range 8, (k / 2 ^ i % 2) * 2 ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if ((k / 2 ^ i) % 2 == 1) = true then 2 ^ i else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsum]
    have hrec : ∀ n x : ℕ, (∑ i ∈ Finset.range n, (x / 2 ^ i % 2) * 2 ^ i) = x % 2 ^ n := by
      intro n
      induction n with
      | zero => intro x; simp [Nat.mod_one]
      | succ n ih =>
        intro x
        rw [Finset.sum_range_succ, ih x]
        have hdiv := Nat.div_add_mod (x / 2 ^ n) 2
        have hdiv2 : x / 2 ^ (n + 1) = (x / 2 ^ n) / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        have hrem1 := Nat.div_add_mod x (2 ^ n)
        have hmul : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
        have hlt1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
        have hlt2 : x % 2 ^ n + (x / 2 ^ n % 2) * 2 ^ n < 2 ^ (n + 1) := by
          rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h0 | h1
          · rw [hmul, h0]; omega
          · rw [hmul, h1]; omega
        have heq : x = 2 ^ (n + 1) * (x / 2 ^ (n + 1)) + (x % 2 ^ n + (x / 2 ^ n % 2) * 2 ^ n) := by
          calc x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := hrem1.symm
            _ = 2 ^ n * (2 * (x / 2 ^ n / 2) + x / 2 ^ n % 2) + x % 2 ^ n := by rw [hdiv]
            _ = 2 ^ (n + 1) * (x / 2 ^ (n + 1)) + (x % 2 ^ n + (x / 2 ^ n % 2) * 2 ^ n) := by
                rw [hdiv2, hmul]; ring
        have := congrArg (· % 2 ^ (n + 1)) heq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at this
        exact this.symm
    rw [hrec 8 k, Nat.mod_eq_of_lt (by omega : k < 2 ^ 8)]
  exact hsplit m hm

theorem bitsOf8_eq_of_boolMask {l : List Bool} (hl : l.length = 8) :
    bitsOf8 (boolMask l) = l := by
  have hof : l = List.ofFn (fun e : Fin 8 => bit l e.val) := by
    apply List.ext_getElem (by simp [hl])
    intro i hi1 hi2
    rw [List.getElem_ofFn, bit_eq_getElem hi1]
  have hmask : boolMask l = ∑ e : Fin 8, if bit l e.val then 2 ^ e.val else 0 := by
    conv_lhs => rw [hof]
    exact boolMask_ofFn _
  apply List.ext_getElem (by simp [bitsOf8, hl])
  intro i hi1 hi2
  have hi : i < 8 := by simpa [bitsOf8] using hi1
  simp only [bitsOf8, List.getElem_map, List.getElem_range]
  rw [hmask]
  have hbit_extract : ∀ (f : Fin 8 → Bool) (k : Fin 8),
      ((∑ e : Fin 8, if f e then 2 ^ e.val else 0) / 2 ^ k.val) % 2 = if f k then 1 else 0 := by
    intro f k
    have hsplit : (∑ e : Fin 8, if f e then 2 ^ e.val else 0) =
        (∑ e ∈ Finset.univ.filter (fun e : Fin 8 => e.val < k.val),
          if f e then 2 ^ e.val else 0) +
        (if f k then 2 ^ k.val else 0) +
        (∑ e ∈ Finset.univ.filter (fun e : Fin 8 => k.val < e.val),
          if f e then 2 ^ e.val else 0) := by
      have h1 : Finset.univ =
          (Finset.univ.filter (fun e : Fin 8 => e.val < k.val)) ∪
          ({k} ∪ Finset.univ.filter (fun e : Fin 8 => k.val < e.val)) := by
        ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy e.val k.val with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inl (Fin.ext heq))
        · exact Or.inr (Or.inr hgt)
      have hd1 : Disjoint (Finset.univ.filter (fun e : Fin 8 => e.val < k.val))
          ({k} ∪ Finset.univ.filter (fun e : Fin 8 => k.val < e.val)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton] at he1 he2
        rcases he2 with rfl | he2 <;> omega
      have hd2 : Disjoint ({k} : Finset (Fin 8))
          (Finset.univ.filter (fun e : Fin 8 => k.val < e.val)) := by
        rw [Finset.disjoint_singleton_left]; simp
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
    have hlo : (∑ e ∈ Finset.univ.filter (fun e : Fin 8 => e.val < k.val),
        if f e then 2 ^ e.val else 0) < 2 ^ k.val := by
      have hle : (∑ e ∈ Finset.univ.filter (fun e : Fin 8 => e.val < k.val),
          if f e then 2 ^ e.val else 0) ≤
          ∑ i ∈ Finset.range k.val, 2 ^ i := by
        have hsub : (Finset.univ.filter (fun e : Fin 8 => e.val < k.val)).image Fin.val =
            Finset.range k.val := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨e, he, rfl⟩; exact he
          · intro hx; exact ⟨⟨x, lt_trans hx k.isLt⟩, hx, rfl⟩
        rw [← hsub, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · exact le_refl _
        · exact Nat.zero_le _
      have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom k.val
      omega
    have hhi : 2 ^ (k.val + 1) ∣
        ∑ e ∈ Finset.univ.filter (fun e : Fin 8 => k.val < e.val),
          if f e then 2 ^ e.val else 0 := by
      apply Finset.dvd_sum
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      split_ifs
      · exact Nat.pow_dvd_pow 2 (by omega)
      · exact dvd_zero _
    obtain ⟨q, hq⟩ := hhi
    rw [hsplit, hq]
    set lo := ∑ e ∈ Finset.univ.filter (fun e : Fin 8 => e.val < k.val),
      if f e then 2 ^ e.val else 0
    have h2pos : 0 < 2 ^ k.val := by positivity
    cases hfk : f k with
    | false =>
      simp only [Bool.false_eq_true, ite_false, add_zero]
      have : (lo + 2 ^ (k.val + 1) * q) = lo + 2 ^ k.val * (2 * q) := by
        rw [pow_succ]; ring
      rw [this, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hlo, zero_add]
      omega
    | true =>
      simp only [ite_true]
      have : lo + 2 ^ k.val + 2 ^ (k.val + 1) * q = lo + 2 ^ k.val * (2 * q + 1) := by
        rw [pow_succ]; ring
      rw [this, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt hlo, zero_add]
      omega
  have := hbit_extract (fun e => bit l e.val) ⟨i, hi⟩
  rw [this, bit_eq_getElem hi2]
  cases l[i] <;> rfl

/-- Decode prefix sums of gap list `ds` starting from accumulator `a`. -/
def ofGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, d :: ds => cbvNat (a + d) fun s => s :: ofGaps s ds
termination_by structural _ ds => ds

theorem ofGaps_length : ∀ (a : ℕ) (ds : List ℕ), (ofGaps a ds).length = ds.length
  | _, [] => rfl
  | a, d :: ds => by
    simp only [ofGaps, cbvNat_eq, List.length_cons, ofGaps_length (a + d) ds]

/-- Balanced binary search tree holding only base-64 row keys (no decoded rows). -/
inductive KeyTree where
  | leaf : KeyTree
  | node : KeyTree → ℕ → KeyTree → KeyTree

/-- Binary search membership in a `KeyTree`. -/
def KeyTree.mem : KeyTree → ℕ → Bool
  | .leaf, _ => false
  | .node l k r, q =>
    if q < k then l.mem q else if k < q then r.mem q else true

/-- Build a left-complete `KeyTree` of depth at most `d` from the front of `l`. -/
def takeKeyTree : ℕ → List ℕ → KeyTree × List ℕ
  | 0, l => (.leaf, l)
  | d + 1, l =>
    match takeKeyTree d l with
    | (lt, []) => (lt, [])
    | (lt, k :: r) =>
      match takeKeyTree d r with
      | (rt, r') => (.node lt k rt, r')

/-- Tree depth sufficient for `n` keys (bounded by `17`, holding up to `2^17 - 1 = 131071` keys). -/
def keyTreeDepth (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if n ≤ 3 then 2
  else if n ≤ 7 then 3
  else if n ≤ 15 then 4
  else if n ≤ 31 then 5
  else if n ≤ 63 then 6
  else if n ≤ 127 then 7
  else if n ≤ 255 then 8
  else if n ≤ 511 then 9
  else if n ≤ 1023 then 10
  else if n ≤ 2047 then 11
  else if n ≤ 4095 then 12
  else if n ≤ 8191 then 13
  else if n ≤ 16383 then 14
  else if n ≤ 32767 then 15
  else if n ≤ 65535 then 16
  else 17

/-- Build a balanced `KeyTree` from sorted key list `ks`. -/
def keyTree (ks : List ℕ) : KeyTree :=
  (takeKeyTree (keyTreeDepth ks.length) ks).1

theorem takeKeyTree_mem :
    ∀ (d : ℕ) (l : List ℕ) (t : KeyTree) (rest : List ℕ),
      takeKeyTree d l = (t, rest) →
      (∀ q, t.mem q = true → q ∈ l) ∧ (∀ x ∈ rest, x ∈ l)
  | 0, l, t, rest, h => by
    simp only [takeKeyTree, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ hq => by simp [KeyTree.mem] at hq, fun _ hx => hx⟩
  | d + 1, l, t, rest, h => by
    simp only [takeKeyTree] at h
    cases h1 : takeKeyTree d l with
    | mk lt r1 =>
      rw [h1] at h
      have ih1 := takeKeyTree_mem d l lt r1 h1
      cases r1 with
      | nil =>
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨ih1.1, fun _ hx => by simp at hx⟩
      | cons k r =>
        dsimp only at h
        cases h2 : takeKeyTree d r with
        | mk rt r' =>
          rw [h2] at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih2 := takeKeyTree_mem d r rt r' h2
          have hr_sub : ∀ x ∈ r, x ∈ l := fun x hx => ih1.2 x (List.mem_cons_of_mem k hx)
          refine ⟨fun q hq => ?_, fun x hx => hr_sub x (ih2.2 x hx)⟩
          simp only [KeyTree.mem] at hq
          split_ifs at hq with hlt hgt
          · exact ih1.1 q hq
          · exact hr_sub q (ih2.1 q hq)
          · have : q = k := by omega
            subst this
            exact ih1.2 q (List.mem_cons_self)

theorem keyTree_mem {ks : List ℕ} {q : ℕ} (h : (keyTree ks).mem q = true) : q ∈ ks :=
  (takeKeyTree_mem (keyTreeDepth ks.length) ks _ _ rfl).1 q h

/-! ### Base-64 round-trip and bump-key arithmetic -/

private theorem rowKey_div_pow64 :
    ∀ (row : List ℕ) (i : ℕ), (∀ x ∈ row, x < 64) → (hi : i < row.length) →
      rowKey row / 64 ^ i % 64 = row[i]
  | [], _, _, hi => by simp at hi
  | x :: xs, 0, hlt, _ => by
    have hx : x < 64 := hlt x (List.mem_cons_self)
    simp only [rowKey, List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  | x :: xs, i + 1, hlt, hi => by
    have hx : x < 64 := hlt x (List.mem_cons_self)
    have hxs : ∀ y ∈ xs, y < 64 := fun y hy => hlt y (List.mem_cons_of_mem x hy)
    have hi' : i < xs.length := by simpa using hi
    simp only [rowKey, List.foldr_cons, pow_succ', List.getElem_cons_succ]
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hx, zero_add]
    exact rowKey_div_pow64 xs i hxs hi'

theorem rowOfKey_rowKey {row : List ℕ} (hlen : row.length = 8) (hlt : ∀ x ∈ row, x < 64) :
    rowOfKey (rowKey row) = row := by
  apply List.ext_getElem (by simp [rowOfKey, hlen])
  intro i hi1 hi2
  simp only [rowOfKey, List.getElem_map, List.getElem_range]
  exact rowKey_div_pow64 row i hlt hi2

theorem rowOfKey_length (k : ℕ) : (rowOfKey k).length = 8 := by
  simp [rowOfKey]

theorem rowOfKey_getElem (k i : ℕ) (hi : i < 8) :
    (rowOfKey k)[i]'(by simp [rowOfKey, hi]) = k / 64 ^ i % 64 := by
  simp [rowOfKey]

theorem rowOfKey_getD (k i : ℕ) (hi : i < 8) :
    (rowOfKey k).getD i 0 = k / 64 ^ i % 64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rowOfKey, hi]),
    Option.getD_some, rowOfKey_getElem k i hi]

private theorem rowKey_aux_eq (k : ℕ) :
    ∀ (m j : ℕ),
      ((List.range m).map fun i => k / 64 ^ (j + i) % 64).foldr (fun x acc => x + 64 * acc) 0 =
        k / 64 ^ j % 64 ^ m
  | 0, j => by simp [Nat.mod_one]
  | m + 1, j => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
    have hmap : ((List.range m).map ((fun i => k / 64 ^ (j + i) % 64) ∘ Nat.succ)) =
        (List.range m).map (fun i => k / 64 ^ (j + 1 + i) % 64) := by
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap, rowKey_aux_eq k m (j + 1), Nat.add_zero]
    have hdiv : k / 64 ^ (j + 1) = (k / 64 ^ j) / 64 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, pow_succ']
    set q := k / 64 ^ j
    have h1 := Nat.div_add_mod q 64
    have h2 := Nat.div_add_mod (q / 64) (64 ^ m)
    have hlt : q % 64 + 64 * (q / 64 % 64 ^ m) < 64 * 64 ^ m := by
      have ha : q % 64 < 64 := Nat.mod_lt _ (by decide)
      have hb : q / 64 % 64 ^ m < 64 ^ m := Nat.mod_lt _ (by positivity)
      nlinarith
    have heq : q = 64 * 64 ^ m * (q / 64 / 64 ^ m) + (q % 64 + 64 * (q / 64 % 64 ^ m)) := by
      nlinarith
    have := congrArg (· % (64 * 64 ^ m)) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at this
    exact this.symm

theorem rowKey_rowOfKey {k : ℕ} (hk : k < 64 ^ 8) : rowKey (rowOfKey k) = k := by
  have h := rowKey_aux_eq k 8 0
  simp only [Nat.zero_add, pow_zero, Nat.div_one] at h
  rw [rowKey, rowOfKey, h, Nat.mod_eq_of_lt hk]

theorem rowOfKey_injOn {k₁ k₂ : ℕ} (h1 : k₁ < 64 ^ 8) (h2 : k₂ < 64 ^ 8)
    (heq : rowOfKey k₁ = rowOfKey k₂) : k₁ = k₂ := by
  have := congrArg rowKey heq
  rwa [rowKey_rowOfKey h1, rowKey_rowOfKey h2] at this

private theorem bumpAt_length : ∀ (l : List ℕ) (j : ℕ), (bumpAt l j).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by simp [bumpAt, bumpAt_length l j]

private theorem bumpAt_getElem : ∀ (l : List ℕ) (j i : ℕ) (hi : i < l.length),
    (bumpAt l j)[i]'(by rw [bumpAt_length]; exact hi) = if i = j then l[i] + 1 else l[i]
  | [], _, _, hi => by simp at hi
  | x :: l, 0, 0, _ => by simp [bumpAt]
  | x :: l, 0, i + 1, _ => by simp [bumpAt]
  | x :: l, j + 1, 0, _ => by simp [bumpAt]
  | x :: l, j + 1, i + 1, hi => by
    simp only [bumpAt, List.getElem_cons_succ, bumpAt_getElem l j i (by simpa using hi)]
    split_ifs with h1 h2 <;> first | rfl | omega

theorem rowOfKey_add_pow64 {k j : ℕ} (hj : j < 8) (hd : k / 64 ^ j % 64 < 63) :
    rowOfKey (k + 64 ^ j) = bumpAt (rowOfKey k) j := by
  apply List.ext_getElem (by rw [bumpAt_length, rowOfKey_length, rowOfKey_length])
  intro i hi1 hi2
  have hi : i < 8 := by simpa [rowOfKey] using hi1
  rw [rowOfKey_getElem _ i hi, bumpAt_getElem _ j i (by simp [rowOfKey, hi]),
    rowOfKey_getElem k i hi]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt.ne, ite_false]
    have hpow : 64 ^ j = 64 ^ i * 64 ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have hdiv : (k + 64 ^ j) / 64 ^ i = k / 64 ^ i + 64 ^ (j - i) := by
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
    have hdvd : 64 ∣ 64 ^ (j - i) := by
      obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
      rw [hm, pow_succ]
      exact dvd_mul_left 64 _
    obtain ⟨c, hc⟩ := hdvd
    rw [hdiv, hc, Nat.add_mul_mod_self_left]
  · simp only [ite_true]
    have hdiv : (k + 64 ^ i) / 64 ^ i = k / 64 ^ i + 1 := by
      have := Nat.add_mul_div_left k 1 (by positivity : 0 < 64 ^ i)
      rw [mul_one] at this
      exact this
    rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 64),
      Nat.mod_eq_of_lt (by omega : k / 64 ^ i % 64 + 1 < 64)]
  · simp only [hgt.ne', ite_false]
    have hpow : 64 ^ i = 64 ^ (j + 1) * 64 ^ (i - (j + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hstep : (k + 64 ^ j) / 64 ^ (j + 1) = k / 64 ^ (j + 1) := by
      have hdiv1 := Nat.div_add_mod k (64 ^ j)
      have hdiv2 := Nat.div_add_mod (k / 64 ^ j) 64
      have hrem_lt : k % 64 ^ j < 64 ^ j := Nat.mod_lt _ (by positivity)
      have hbase : 64 ^ (j + 1) = 64 ^ j * 64 := pow_succ 64 j
      have hq : k / 64 ^ (j + 1) = k / 64 ^ j / 64 := by
        rw [hbase, Nat.div_div_eq_div_mul]
      have hlt_r : k % 64 ^ j + (k / 64 ^ j % 64 + 1) * 64 ^ j < 64 ^ (j + 1) := by
        have hle63 : (k / 64 ^ j % 64 + 1) * 64 ^ j ≤ 63 * 64 ^ j :=
          Nat.mul_le_mul_right (64 ^ j) (by omega)
        rw [hbase]
        omega
      have heq : k + 64 ^ j =
          64 ^ (j + 1) * (k / 64 ^ (j + 1)) + (k % 64 ^ j + (k / 64 ^ j % 64 + 1) * 64 ^ j) := by
        calc k + 64 ^ j = 64 ^ j * (k / 64 ^ j) + k % 64 ^ j + 64 ^ j := by rw [hdiv1]
          _ = 64 ^ j * (64 * (k / 64 ^ j / 64) + k / 64 ^ j % 64) + k % 64 ^ j + 64 ^ j := by
              rw [hdiv2]
          _ = 64 ^ (j + 1) * (k / 64 ^ (j + 1)) +
              (k % 64 ^ j + (k / 64 ^ j % 64 + 1) * 64 ^ j) := by
              rw [hq, hbase]; ring
      rw [heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_r, add_zero]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]

/-! ### Fast precomputed-tree `τ` evaluation -/

/-- Active-edge masks of a list of spanning trees under labelling `sl`. -/
def activeLists (ts : List (List Bool)) (sl : List Bool) : List (List Bool) :=
  ts.map fun l => List.zipWith (· == ·) sl l

/-- Product of entries of `xs` selected by active mask `as`, forced via `cbvNat`. -/
def prodActive : List Bool → List ℕ → ℕ
  | [], _ => 1
  | false :: as, _ :: xs => prodActive as xs
  | true :: as, x :: xs => cbvNat (x * prodActive as xs) id
  | _, [] => 1

/-- Fast `τ` summing `prodActive` over precomputed active-edge masks `acts`. -/
def tauFast (acts : List (List Bool)) (row : List ℕ) : ℕ :=
  acts.foldl (fun acc as => cbvNat (acc + prodActive as row) id) 0

private theorem prodActive_ofFn :
    ∀ {n : ℕ} (p : Fin n → Bool) (a : Fin n → ℕ),
      prodActive (List.ofFn p) (List.ofFn a) =
        (((List.finRange n).filter p).map a).prod
  | 0, _, _ => by simp [prodActive]
  | n + 1, p, a => by
    rw [List.ofFn_succ, List.ofFn_succ, List.finRange_succ, List.filter_cons]
    cases hp : p 0 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, prodActive, List.filter_map, List.map_map,
        Function.comp_def]
      simpa using prodActive_ofFn (fun i : Fin n => p i.succ) (fun i : Fin n => a i.succ)
    | true =>
      simp only [ite_true, prodActive, cbvNat_eq, id_eq, List.map_cons, List.prod_cons,
        List.filter_map, List.map_map, Function.comp_def]
      congr 1
      simpa using prodActive_ofFn (fun i : Fin n => p i.succ) (fun i : Fin n => a i.succ)

private theorem zipWith_beq_eq_ofFn {E : ℕ} {sl l : List Bool}
    (hs : sl.length = E) (hl : l.length = E) :
    List.zipWith (· == ·) sl l = List.ofFn (fun e : Fin E => bit sl e.val == bit l e.val) := by
  apply List.ext_getElem (by simp [hs, hl])
  intro i hi1 hi2
  have hi : i < E := by simpa using hi2
  rw [List.getElem_zipWith, List.getElem_ofFn, bit_eq_getElem (hs.symm ▸ hi),
    bit_eq_getElem (hl.symm ▸ hi)]

private theorem foldl_add_cbv {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => cbvNat (acc + f x) id) init = init + (l.map f).sum := by
  have hfn : (fun acc x => cbvNat (acc + f x) id) = fun acc x => acc + f x := by
    funext acc x; exact cbvNat_eq _ _
  rw [hfn]
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem tauFast_eq_tauL {E : ℕ} (σ : Equiv.Perm (Dart E)) {sl : List Bool} (hs : sl.length = E)
    (a : Fin E → ℕ) :
    tauFast (activeLists (treeLists σ) sl) (List.ofFn a) = tauL σ sl a := by
  unfold tauFast activeLists tauL
  rw [foldl_add_cbv, zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l hl
  have hll : l.length = E := treeLists_length hl
  simp only [Function.comp_def, zipWith_beq_eq_ofFn hs hll, prodActive_ofFn, termL]

theorem list_ofFn_rowFun {E : ℕ} {row : List ℕ} (hrow : row.length = E) :
    List.ofFn (rowFun (E := E) row) = row := by
  apply List.ext_getElem (by simp [hrow])
  intro i hi1 hi2
  simp [rowFun, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

theorem tauFast_eq_tauL_row {E : ℕ} (σ : Equiv.Perm (Dart E)) {sl : List Bool} {row : List ℕ}
    (hs : sl.length = E) (hrow : row.length = E) :
    tauFast (activeLists (treeLists σ) sl) row = tauL σ sl (rowFun row) := by
  have := tauFast_eq_tauL σ hs (rowFun (E := E) row)
  rwa [list_ofFn_rowFun hrow] at this

/-! ### Fast bound decision, chunked placement, and chunked closure checkers -/

/-- Fast row bound decision using a precomputed nerve cutoff `tN = nerveCutoff nt D`. -/
def decideBoundFast (tN : Option ℕ) (fl : NTree ℕ) (row : List ℕ) (lo : ℕ) : Bool :=
  cbvNat lo fun lo' =>
    (match tN with | some cut => decide (cut ≤ lo') | none => false) ||
      bcbOK fl row lo'

theorem decideBoundFast_sound {nt : List (ℕ × ℕ)} {fl : NTree ℕ} {D : ℕ} {row : List ℕ} {lo : ℕ}
    (h : decideBoundFast (nerveCutoff nt D) fl row lo = true) :
    decideBound nt fl D row lo = true := by
  unfold decideBoundFast at h
  rw [cbvNat_eq, Bool.or_eq_true] at h
  unfold decideBound
  rw [cbvNat_eq, Bool.or_eq_true]
  rcases h with hn | hb
  · left
    unfold nerveCutoff at hn
    cases hf : nt.find? (fun p => p.1 == D) with
    | none => rw [hf] at hn; simp at hn
    | some p =>
      rw [hf] at hn
      simp only [Option.map_some, decide_eq_true_eq] at hn
      rw [nerveOK, List.any_eq_true]
      exact ⟨p, List.mem_of_find?_eq_some hf, by
        simp [List.find?_some hf]; omega⟩
  · exact Or.inr hb

/-- Check a batch of placement rows of a single cell with precomputed threshold `T`. -/
def rowsOKK (T : ℕ) (acts : List (List Bool)) (t : KeyTree) (rows : List (List ℕ)) : Bool :=
  rows.all fun row =>
    (row.all (fun x => decide (x < 64)) && t.mem (rowKey row)) ||
      decide (T ≤ tauFast acts row)

/-- Check one cell's placements using its constant `cellTarget` threshold. -/
def placeCellOKK (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool) (acts : List (List Bool))
    (t : KeyTree) (cell : List ℕ) : Bool :=
  match cellTarget tN fl (cell ++ List.replicate (oneEdges (E := 8) ol).length 1) with
  | none => false
  | some T => cbvNat T fun T' => rowsOKK T' acts t (rowsOf 8 ol cell)

/-- Check a slice of cells `(cells.drop a).take n`. -/
def placeSliceOKK (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool) (acts : List (List Bool))
    (t : KeyTree) (cells : List (List ℕ)) (a n : ℕ) : Bool :=
  ((cells.drop a).take n).all (placeCellOKK tN fl ol acts t)

/-- Check a slice of placements of one cell `cells.getD j []` (`n = 0` takes the tail from `a`). -/
def rowsSliceOKK (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool) (acts : List (List Bool))
    (t : KeyTree) (cell : List ℕ) (a n : ℕ) : Bool :=
  match cellTarget tN fl (cell ++ List.replicate (oneEdges (E := 8) ol).length 1) with
  | none => false
  | some T =>
    cbvNat T fun T' =>
      let rows := rowsOf 8 ol cell
      let sl := if n == 0 then rows.drop a else (rows.drop a).take n
      rowsOKK T' acts t sl

/-- One placement-work chunk: a slice of cells, or a slice of one cell's placements. -/
inductive PlaceChunk where
  | cells (a n : ℕ)
  | rows (j a n : ℕ)

/-- Run a single placement chunk against precomputed `(tN, fl, ol, acts, t, cells)`. -/
def runPlaceChunk (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool) (acts : List (List Bool))
    (t : KeyTree) (cells : List (List ℕ)) : PlaceChunk → Bool
  | .cells a n => placeSliceOKK tN fl ol acts t cells a n
  | .rows j a n => rowsSliceOKK tN fl ol acts t (cells.getD j []) a n

/-- Run a batch of placement chunks sharing one `KeyTree` and one `activeLists` table. -/
def runPlaceChunks (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool) (ts : List (List Bool))
    (sl : List Bool) (cells : List (List ℕ)) (ks : List ℕ) (chunks : List PlaceChunk) : Bool :=
  let acts := activeLists ts sl
  let t := keyTree ks
  chunks.all (runPlaceChunk tN fl ol acts t cells)

/-- Single-digit upward closure step for base-64 key `k` at coordinate `j` (`p = 64^j`, `d = k/64^j % 64`). -/
def closeKeyStep (tN : Option ℕ) (fl : NTree ℕ) (acts : List (List Bool)) (t : KeyTree)
    (k j d p : ℕ) : Bool :=
  decide (d < 5) ||
    (decide (d < 63) &&
      (t.mem (k + p) ||
        let r := bumpAt (rowOfKey k) j
        decideBoundFast tN fl r (tauFast acts r)))

/-- Check all `steps` coordinates starting at `(j, q = k / 64^j, p = 64^j)` for key `k`. -/
def closeKeyAux (tN : Option ℕ) (fl : NTree ℕ) (acts : List (List Bool)) (t : KeyTree)
    (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, j, q, p =>
    cbvNat (q % 64) fun d =>
      closeKeyStep tN fl acts t k j d p &&
        cbvNat (q / 64) fun q' =>
          cbvNat (p * 64) fun p' =>
            closeKeyAux tN fl acts t k steps (j + 1) q' p'

/-- Check upward closure on a list of keys `ks`. -/
def closeOKK (tN : Option ℕ) (fl : NTree ℕ) (acts : List (List Bool)) (t : KeyTree)
    (ks : List ℕ) : Bool :=
  ks.all fun k => closeKeyAux tN fl acts t k 8 0 k 1

/-- Run a batch of closure slices `(a, n)` sharing one `KeyTree` and one `activeLists` table. -/
def runCloseChunks (tN : Option ℕ) (fl : NTree ℕ) (ts : List (List Bool)) (sl : List Bool)
    (ks : List ℕ) (slices : List (ℕ × ℕ)) : Bool :=
  let acts := activeLists ts sl
  let t := keyTree ks
  slices.all fun s => closeOKK tN fl acts t ((ks.drop s.1).take s.2)

theorem runPlaceChunks_append (tN : Option ℕ) (fl : NTree ℕ) (ol : List Bool)
    (ts : List (List Bool)) (sl : List Bool) (cells : List (List ℕ)) (ks : List ℕ)
    (a b : List PlaceChunk) :
    runPlaceChunks tN fl ol ts sl cells ks (a ++ b) =
      (runPlaceChunks tN fl ol ts sl cells ks a && runPlaceChunks tN fl ol ts sl cells ks b) := by
  simp [runPlaceChunks, List.all_append]

theorem runCloseChunks_append (tN : Option ℕ) (fl : NTree ℕ)
    (ts : List (List Bool)) (sl : List Bool) (ks : List ℕ)
    (a b : List (ℕ × ℕ)) :
    runCloseChunks tN fl ts sl ks (a ++ b) =
      (runCloseChunks tN fl ts sl ks a && runCloseChunks tN fl ts sl ks b) := by
  simp [runCloseChunks, List.all_append]

/-! ### Slice-coverage checkers and proofs -/

/-- Consume consecutive `.rows j` slices from offset `next` until the tail slice `n = 0`. -/
def rowsCont (j : ℕ) : ℕ → List PlaceChunk → Option (List PlaceChunk)
  | next, .rows j' a n :: rest =>
    if j' == j && a == next then
      if n == 0 then some rest else rowsCont j (next + n) rest
    else none
  | _, _ => none

theorem rowsCont_length_le (j : ℕ) :
    ∀ (next : ℕ) (chunks rest' : List PlaceChunk),
      rowsCont j next chunks = some rest' → rest'.length < chunks.length
  | _, [], _, h => by simp [rowsCont] at h
  | next, .cells _ _ :: _, _, h => by simp [rowsCont] at h
  | next, .rows j' a n :: rest, rest', h => by
    simp only [rowsCont] at h
    split_ifs at h with h1 h2
    · cases h; simp
    · exact Nat.lt_trans (rowsCont_length_le j (next + n) rest rest' h) (Nat.lt_succ_self _)

/-- Check that `chunks` covers cell indices `[cur, total)` completely. -/
def placeCover (total : ℕ) : ℕ → List PlaceChunk → Bool
  | cur, [] => decide (total ≤ cur)
  | cur, .cells a n :: rest =>
    decide (a == cur) && placeCover total (cur + n) rest
  | cur, .rows j a n :: rest =>
    if j == cur && a == 0 then
      if n == 0 then placeCover total (cur + 1) rest
      else match h : rowsCont j n rest with
        | some rest' =>
          have _ : rest'.length < rest.length := rowsCont_length_le j n rest rest' h
          placeCover total (cur + 1) rest'
        | none => false
    else false
termination_by _ chunks => chunks.length

/-- Check that closure slices `(a, n)` cover key indices `[cur, total)` completely. -/
def closeCover (total : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => decide (total ≤ cur)
  | cur, (a, n) :: rest =>
    decide (a == cur) && closeCover total (cur + n) rest

theorem list_all_drop_of_take {α : Type*} {P : α → Bool} {l : List α} {a n : ℕ}
    (h1 : ((l.drop a).take n).all P = true) (h2 : (l.drop (a + n)).all P = true) :
    (l.drop a).all P = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.drop_drop]
  exact h2

theorem closeCover_sound {α : Type*} {P : α → Bool} {l : List α} :
    ∀ (cur : ℕ) (slices : List (ℕ × ℕ)),
      closeCover l.length cur slices = true →
      (∀ s ∈ slices, ((l.drop s.1).take s.2).all P = true) →
      (l.drop cur).all P = true
  | cur, [], hcov, _ => by
    simp only [closeCover, decide_eq_true_eq] at hcov
    rw [List.drop_eq_nil_of_le hcov]
    rfl
  | cur, (a, n) :: rest, hcov, hall => by
    simp only [closeCover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
    rcases hcov with ⟨rfl, hrest⟩
    have hhead := hall (a, n) List.mem_cons_self
    have htail := closeCover_sound (a + n) rest hrest
      (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    exact list_all_drop_of_take hhead htail

private theorem rowsCont_sound {tN fl ol acts t cells} {j : ℕ} :
    ∀ (next : ℕ) (chunks rest' : List PlaceChunk),
      rowsCont j next chunks = some rest' →
      chunks.all (runPlaceChunk tN fl ol acts t cells) = true →
      (match cellTarget tN fl (cells.getD j [] ++ List.replicate (oneEdges (E := 8) ol).length 1) with
        | none => false
        | some T => cbvNat T fun T' =>
            rowsOKK T' acts t ((rowsOf 8 ol (cells.getD j [])).drop next)) = true ∧
        rest'.all (runPlaceChunk tN fl ol acts t cells) = true
  | _, [], _, h, _ => by simp [rowsCont] at h
  | _, .cells _ _ :: _, _, h, _ => by simp [rowsCont] at h
  | next, .rows j' a n :: rest, rest', h, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hhead, hrest⟩
    simp only [rowsCont] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      cases h
      refine ⟨?_, hrest⟩
      simpa [runPlaceChunk, rowsSliceOKK, h2] using hhead
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hn0 : (n == 0) = false := Bool.eq_false_iff.2 h2
      obtain ⟨htail, hrest'⟩ := rowsCont_sound (a + n) rest rest' h hrest
      refine ⟨?_, hrest'⟩
      simp only [runPlaceChunk, rowsSliceOKK, hn0, Bool.false_eq_true, ite_false] at hhead
      cases hT : cellTarget tN fl
          (cells.getD j' [] ++ List.replicate (oneEdges (E := 8) ol).length 1) with
      | none => rw [hT] at hhead; simp at hhead
      | some T =>
        rw [hT] at hhead htail
        simp only [rowsOKK, cbvNat_eq] at hhead htail ⊢
        exact list_all_drop_of_take hhead htail

theorem placeCover_sound {tN fl ol acts t} {cells : List (List ℕ)} :
    ∀ (chunks : List PlaceChunk) (cur : ℕ),
      placeCover cells.length cur chunks = true →
      chunks.all (runPlaceChunk tN fl ol acts t cells) = true →
      (cells.drop cur).all (placeCellOKK tN fl ol acts t) = true := by
  intro chunks
  induction hlen : chunks.length using Nat.strong_induction_on generalizing chunks with
  | _ m ih =>
    intro cur hcov hall
    cases chunks with
    | nil =>
      simp only [placeCover, decide_eq_true_eq] at hcov
      rw [List.drop_eq_nil_of_le hcov]
      rfl
    | cons ch rest =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      rcases hall with ⟨hhead, hrest⟩
      cases ch with
      | cells a n =>
        rw [placeCover] at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
        rcases hcov with ⟨rfl, hcov_rest⟩
        have htail := ih rest.length (by simp [← hlen]) rest rfl (a + n) hcov_rest hrest
        exact list_all_drop_of_take hhead htail
      | rows j a n =>
        rw [placeCover] at hcov
        split_ifs at hcov with h1 h2
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩
          have hcur_ok : placeCellOKK tN fl ol acts t (cells.getD j []) = true := by
            simpa [runPlaceChunk, rowsSliceOKK, placeCellOKK, h2] using hhead
          have htail := ih rest.length (by simp [← hlen]) rest rfl (j + 1) hcov hrest
          by_cases hlt : j < cells.length
          · rw [← List.cons_getElem_drop_succ (h := hlt), List.all_cons, Bool.and_eq_true]
            refine ⟨?_, htail⟩
            have hget : cells.getD j [] = cells[j] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            rwa [← hget]
          · rw [List.drop_eq_nil_of_le (by omega)]; rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hn0 : (n == 0) = false := Bool.eq_false_iff.2 h2
          split at hcov
          · rename_i rest' hrc
            have hlt_len : rest'.length < rest.length := rowsCont_length_le j n rest rest' hrc
            obtain ⟨hrows_tail, hrest'⟩ := rowsCont_sound n rest rest' hrc hrest
            have hcur_ok : placeCellOKK tN fl ol acts t (cells.getD j []) = true := by
              simp only [runPlaceChunk, rowsSliceOKK, hn0, Bool.false_eq_true, ite_false] at hhead
              unfold placeCellOKK
              cases hT : cellTarget tN fl
                  (cells.getD j [] ++ List.replicate (oneEdges (E := 8) ol).length 1) with
              | none => rw [hT] at hhead; simp at hhead
              | some T =>
                rw [hT] at hhead hrows_tail
                simp only [rowsOKK, cbvNat_eq] at hhead hrows_tail ⊢
                have := list_all_drop_of_take (a := 0) (n := n) hhead (by simpa using hrows_tail)
                simpa using this
            have htail := ih rest'.length (by rw [← hlen]; simp; omega) rest' rfl (j + 1)
              hcov hrest'
            by_cases hlt : j < cells.length
            · rw [← List.cons_getElem_drop_succ (h := hlt), List.all_cons, Bool.and_eq_true]
              refine ⟨?_, htail⟩
              have hget : cells.getD j [] = cells[j] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              rwa [← hget]
            · rw [List.drop_eq_nil_of_le (by omega)]; rfl
          · simp at hcov

/-! ### Key-list validity (`< 64^8`, strict increasing, `1 ≤ x`, `17 ≤ sum`, matching `ol`) -/

/-- Validate one key `k` against single-crossing mask `ol` in one pass of 8 divisions by 64. -/
def keyRowValidAux : List Bool → ℕ → ℕ → Bool
  | [], q, acc => decide (q == 0) && decide (17 ≤ acc)
  | o :: os, q, acc =>
    cbvNat (q % 64) fun d =>
      decide (1 ≤ d) && ((d == 1) == o) &&
        cbvNat (q / 64) fun q' =>
          cbvNat (acc + d) fun acc' =>
            keyRowValidAux os q' acc'

/-- Validate key `k` as a valid 8-entry row matching `ol` with entries `≥ 1` and sum `≥ 17`. -/
def keyRowValid (ol : List Bool) (k : ℕ) : Bool :=
  keyRowValidAux ol k 0

/-- Check strict increasing order and per-key validity across a sorted key list. -/
def keysValidAux (ol : List Bool) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | k :: rest => decide (prev < k) && keyRowValid ol k && keysValidAux ol k rest

/-- Full single-pass validation of a key list `ks` against single-crossing mask `ol`. -/
def keysValid (ol : List Bool) : List ℕ → Bool
  | [] => true
  | k :: rest => keyRowValid ol k && keysValidAux ol k rest

private theorem keyRowValidAux_sound :
    ∀ (os : List Bool) (q acc : ℕ),
      keyRowValidAux os q acc = true →
      q < 64 ^ os.length ∧
      17 ≤ acc + ((List.range os.length).map fun i => q / 64 ^ i % 64).sum ∧
      ∀ (i : ℕ) (hi : i < os.length),
        1 ≤ q / 64 ^ i % 64 ∧ ((q / 64 ^ i % 64 == 1) = os[i])
  | [], q, acc, h => by
    simp only [keyRowValidAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨rfl, hacc⟩
    exact ⟨by simp, by simpa using hacc, fun i hi => by simp at hi⟩
  | o :: os, q, acc, h => by
    simp only [keyRowValidAux, cbvNat_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hd1, hdo⟩, hrest⟩
    obtain ⟨hqlt, hsum, hall⟩ := keyRowValidAux_sound os (q / 64) (acc + q % 64) hrest
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_cons, pow_succ']
      have := Nat.div_add_mod q 64
      have := Nat.mod_lt q (by decide : 0 < 64)
      nlinarith
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        pow_zero, Nat.div_one, List.map_map]
      have hmap : ((List.range os.length).map ((fun i => q / 64 ^ i % 64) ∘ Nat.succ)) =
          (List.range os.length).map (fun i => q / 64 / 64 ^ i % 64) := by
        apply List.map_congr_left
        intro i _
        simp [pow_succ', Nat.div_div_eq_div_mul]
      rw [hmap]
      omega
    · intro i hi
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, List.getElem_cons_zero]
        exact ⟨hd1, hdo⟩
      | succ i =>
        have hi' : i < os.length := by simpa using hi
        obtain ⟨h1, h2⟩ := hall i hi'
        simp only [pow_succ', ← Nat.div_div_eq_div_mul, List.getElem_cons_succ]
        exact ⟨h1, h2⟩

theorem keyRowValid_sound {ol : List Bool} {k : ℕ} (hol : ol.length = 8)
    (h : keyRowValid ol k = true) :
    k < 64 ^ 8 ∧
    (∀ e : Fin 8, 1 ≤ (rowOfKey k).getD e.val 0) ∧
    17 ≤ (rowOfKey k).sum ∧
    (∀ e : Fin 8, decide ((rowOfKey k).getD e.val 0 = 1) = bit ol e.val) := by
  obtain ⟨hlt, hsum, hall⟩ := keyRowValidAux_sound ol k 0 h
  rw [hol] at hlt hsum
  refine ⟨hlt, ?_, by simpa [rowOfKey] using hsum, ?_⟩
  · intro e
    rw [rowOfKey_getD k e.val e.isLt]
    exact (hall e.val (hol.symm ▸ e.isLt)).1
  · intro e
    rw [rowOfKey_getD k e.val e.isLt, bit_eq_getElem (hol.symm ▸ e.isLt)]
    have h2 := (hall e.val (hol.symm ▸ e.isLt)).2
    rw [← h2]
    by_cases heq : k / 64 ^ e.val % 64 = 1 <;> simp [heq]

private theorem keysValidAux_sound {ol : List Bool} :
    ∀ (prev : ℕ) (ks : List ℕ),
      keysValidAux ol prev ks = true →
      (∀ k ∈ ks, prev < k ∧ keyRowValid ol k = true) ∧ ks.Nodup
  | _, [], _ => ⟨fun _ hk => by simp at hk, List.nodup_nil⟩
  | prev, k :: rest, h => by
    simp only [keysValidAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hlt, hv⟩, hrest⟩
    obtain ⟨hall, hnd⟩ := keysValidAux_sound k rest hrest
    refine ⟨fun x hx => ?_, List.nodup_cons.2 ⟨fun hk => ?_, hnd⟩⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hlt, hv⟩
      · exact ⟨lt_trans hlt (hall x hx).1, (hall x hx).2⟩
    · exact lt_irrefl k (hall k hk).1

theorem keysValid_sound {ol : List Bool} {ks : List ℕ} (h : keysValid ol ks = true) :
    ks.Nodup ∧ ∀ k ∈ ks, keyRowValid ol k = true := by
  cases ks with
  | nil => exact ⟨List.nodup_nil, fun _ hk => by simp at hk⟩
  | cons k rest =>
    simp only [keysValid, Bool.and_eq_true] at h
    rcases h with ⟨hv, hrest⟩
    obtain ⟨hall, hnd⟩ := keysValidAux_sound k rest hrest
    refine ⟨List.nodup_cons.2 ⟨fun hk => lt_irrefl k (hall k hk).1, hnd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact (hall x hx).2

/-! ### Fast `GF(2)` parity table for exact odd-`τ` counts -/

/-- Build a depth-`k` boolean decision tree whose leaf at path `p` holds `f (acc.reverse ++ p)`. -/
def buildBoolTree (f : List Bool → Bool) : ℕ → List Bool → BTree Bool
  | 0, acc => .leaf (f acc.reverse)
  | k + 1, acc => .node (buildBoolTree f k (false :: acc)) (buildBoolTree f k (true :: acc))

/-- Evaluate a boolean decision tree along path `bs`. -/
def getBoolTree : BTree Bool → List Bool → Bool
  | .leaf v, _ => v
  | .node l r, b :: bs => if b then getBoolTree r bs else getBoolTree l bs
  | .node l _, [] => getBoolTree l []

theorem getBoolTree_build (f : List Bool → Bool) :
    ∀ (k : ℕ) (acc bs : List Bool), bs.length = k →
      getBoolTree (buildBoolTree f k acc) bs = f (acc.reverse ++ bs)
  | 0, acc, [], _ => by simp [buildBoolTree, getBoolTree]
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | k + 1, acc, b :: bs, h => by
    have h' : bs.length = k := by simpa using h
    cases b
    · simp only [buildBoolTree, getBoolTree, Bool.false_eq_true, ite_false,
        getBoolTree_build f k (false :: acc) bs h', List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · simp only [buildBoolTree, getBoolTree, ite_true,
        getBoolTree_build f k (true :: acc) bs h', List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- Parity (`mod 2`) of one active-mask product given edge parities `bs`. -/
def termMod2 : List Bool → List Bool → Bool
  | [], _ => true
  | false :: as, _ :: bs => termMod2 as bs
  | true :: as, b :: bs => b && termMod2 as bs
  | _, [] => true

/-- Parity (`mod 2`) of `tauFast acts` given edge parities `bs`. -/
def tauMod2 (acts : List (List Bool)) (bs : List Bool) : Bool :=
  acts.foldl (fun acc as => xor acc (termMod2 as bs)) false

/-- Precomputed 256-leaf parity table of `tauFast acts`. -/
def parityTree (acts : List (List Bool)) : BTree Bool :=
  buildBoolTree (tauMod2 acts) 8 []

/-- Fused 8-step parity lookup for base-64 key `k` (zero intermediate list allocation). -/
def parityAtAux : BTree Bool → ℕ → ℕ → Bool
  | .leaf v, _, _ => v
  | .node l _, 0, _ => getBoolTree l []
  | .node l r, n + 1, q =>
    if q % 2 == 1 then cbvNat (q / 64) (parityAtAux r n)
    else cbvNat (q / 64) (parityAtAux l n)

/-- Parity (`Odd τ`) of base-64 key `k` from precomputed `ptbl`. -/
def keyOddTau (ptbl : BTree Bool) (k : ℕ) : Bool :=
  parityAtAux ptbl 8 k

/-- Count odd-`τ` keys in `ks` using `ptbl`. -/
def countOddKeys (ptbl : BTree Bool) (ks : List ℕ) : ℕ :=
  ks.foldl (fun acc k => if keyOddTau ptbl k then cbvNat (acc + 1) id else acc) 0

private theorem prodActive_mod2 :
    ∀ (as : List Bool) (xs : List ℕ),
      (prodActive as xs % 2 == 1) = termMod2 as (xs.map fun x => x % 2 == 1)
  | [], _ => by simp [prodActive, termMod2]
  | false :: as, [] => by simp [prodActive, termMod2]
  | true :: as, [] => by simp [prodActive, termMod2]
  | false :: as, _ :: xs => by
    simp only [prodActive, List.map_cons, termMod2]
    exact prodActive_mod2 as xs
  | true :: as, x :: xs => by
    simp only [prodActive, cbvNat_eq, id_eq, List.map_cons, termMod2]
    have ih := prodActive_mod2 as xs
    have hx := Nat.mod_two_eq_zero_or_one x
    have hp := Nat.mod_two_eq_zero_or_one (prodActive as xs)
    rw [Nat.mul_mod]
    rcases hx with h1 | h1 <;> rcases hp with h2 | h2 <;> simp_all

private theorem tauFast_foldl_mod2 (acts : List (List Bool)) (xs : List ℕ) (init : ℕ) :
    (acts.foldl (fun acc as => cbvNat (acc + prodActive as xs) id) init % 2 == 1) =
      acts.foldl (fun acc as => xor acc (termMod2 as (xs.map fun x => x % 2 == 1)))
        (init % 2 == 1) := by
  have hfn : (fun acc as => cbvNat (acc + prodActive as xs) id) =
      fun acc as => acc + prodActive as xs := by
    funext acc as; exact cbvNat_eq _ _
  rw [hfn]
  induction acts generalizing init with
  | nil => rfl
  | cons as rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    have h1 := prodActive_mod2 as xs
    have hi := Nat.mod_two_eq_zero_or_one init
    have hp := Nat.mod_two_eq_zero_or_one (prodActive as xs)
    rw [Nat.add_mod]
    rcases hi with h2 | h2 <;> rcases hp with h3 | h3 <;> simp_all

theorem tauFast_mod2 (acts : List (List Bool)) (xs : List ℕ) :
    (tauFast acts xs % 2 == 1) = tauMod2 acts (xs.map fun x => x % 2 == 1) :=
  tauFast_foldl_mod2 acts xs 0

private theorem parityAtAux_eq_getBoolTree :
    ∀ (t : BTree Bool) (n q : ℕ),
      parityAtAux t n q = getBoolTree t ((List.range n).map fun i => (q / 64 ^ i) % 2 == 1)
  | .leaf v, _, _ => by simp [parityAtAux, getBoolTree]
  | .node l r, 0, _ => by simp [parityAtAux, getBoolTree]
  | .node l r, n + 1, q => by
    rw [List.range_succ_eq_map, List.map_cons, pow_zero, Nat.div_one, List.map_map]
    have hmap : ((List.range n).map ((fun i => (q / 64 ^ i) % 2 == 1) ∘ Nat.succ)) =
        (List.range n).map (fun i => (q / 64 / 64 ^ i) % 2 == 1) := by
      apply List.map_congr_left
      intro i _
      simp [pow_succ', Nat.div_div_eq_div_mul]
    rw [hmap, parityAtAux, getBoolTree]
    split_ifs <;> simp [cbvNat_eq, parityAtAux_eq_getBoolTree]

theorem keyOddTau_iff (acts : List (List Bool)) (k : ℕ) :
    keyOddTau (parityTree acts) k = true ↔ Odd (tauFast acts (rowOfKey k)) := by
  unfold keyOddTau parityTree
  rw [parityAtAux_eq_getBoolTree, getBoolTree_build _ 8 [] _ (by simp), List.reverse_nil,
    List.nil_append]
  have hmap : ((List.range 8).map fun i => (k / 64 ^ i) % 2 == 1) =
      (rowOfKey k).map (fun x => x % 2 == 1) := by
    simp only [rowOfKey, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 64)]
  rw [hmap, ← tauFast_mod2, beq_iff_eq, Nat.odd_iff]

theorem countOddKeys_eq_filter_length (ptbl : BTree Bool) (ks : List ℕ) :
    countOddKeys ptbl ks = (ks.filter (keyOddTau ptbl)).length := by
  unfold countOddKeys
  have hfn : (fun a k => if keyOddTau ptbl k then cbvNat (a + 1) id else a) =
      fun a k => if keyOddTau ptbl k then a + 1 else a := by
    funext a k; split_ifs <;> simp [cbvNat_eq]
  rw [hfn]
  suffices ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a k => if keyOddTau ptbl k then a + 1 else a) acc =
        acc + (l.filter (keyOddTau ptbl)).length by
    simpa using this ks 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases hk : keyOddTau ptbl k
    · simp [ih]
    · simp only [ite_true, List.length_cons, ih]
      omega

/-! ### Per-part raw check bundle and batch assembly -/

/-- Complete pure-kernel raw verification record for one survivor part `p = (i, lab, ones, g)`. -/
def PartRawOK (p : ℕ × ℕ × ℕ × ℕ) (ks : List ℕ) (nAll nKnot : ℕ) : Prop :=
  let sl := bitsOf8 p.2.1
  let ol := bitsOf8 p.2.2.1
  let ts := treeLists (rep8 p.1)
  let acts := activeLists ts sl
  let D := nerveBest (rep8 p.1) sl ol
  let tN := nerveCutoff nerveTable8 D
  let cells := survivorCellGroups8.getD p.2.2.2 []
  p.1 < 62 ∧ p.2.1 < 256 ∧ p.2.2.1 < 256 ∧
  keysValid ol ks = true ∧
  ks.length = nAll ∧
  countOddKeys (parityTree acts) ks = nKnot ∧
  cells.all (placeCellOKK tN bcbFloor8 ol acts (keyTree ks)) = true ∧
  closeOKK tN bcbFloor8 acts (keyTree ks) ks = true

/-- Assemble `PartRawOK` from precomputed tree/nerve tables and covered placement/closure chunks. -/
theorem partRawOK_of_chunks {i lab ones g D nAll nKnot : ℕ}
    {ts : List (List Bool)} {ntree : BTree ℕ} {ks : List ℕ}
    {pchunks : List PlaceChunk} {cchunks : List (ℕ × ℕ)}
    (hi : i < 62) (hlab : lab < 256) (hones : ones < 256)
    (hts : treeLists (rep8 i) = ts)
    (hntree : nerveTree (rep8 i) = ntree)
    (hD : maxCompat ntree (bitsOf8 lab) (bitsOf8 ones) = D)
    (hvalid : keysValid (bitsOf8 ones) ks = true)
    (hlen : ks.length = nAll)
    (hodd : countOddKeys (parityTree (activeLists ts (bitsOf8 lab))) ks = nKnot)
    (hpcov : placeCover (survivorCellGroups8.getD g []).length 0 pchunks = true)
    (hpchk : runPlaceChunks (nerveCutoff nerveTable8 D) bcbFloor8 (bitsOf8 ones) ts (bitsOf8 lab)
      (survivorCellGroups8.getD g []) ks pchunks = true)
    (hccov : closeCover ks.length 0 cchunks = true)
    (hcchk : runCloseChunks (nerveCutoff nerveTable8 D) bcbFloor8 ts (bitsOf8 lab) ks cchunks = true) :
    PartRawOK (i, lab, ones, g) ks nAll nKnot := by
  have hDeq : nerveBest (rep8 i) (bitsOf8 lab) (bitsOf8 ones) = D := by
    rw [← maxCompat_nerveTree_eq (rep8 i) (bitsOf8_length lab) (bitsOf8_length ones), hntree, hD]
  unfold PartRawOK
  dsimp only
  rw [hts, hDeq]
  refine ⟨hi, hlab, hones, hvalid, hlen, hodd, ?_, ?_⟩
  · have hp := placeCover_sound pchunks 0 hpcov hpchk
    simpa using hp
  · unfold runCloseChunks at hcchk
    have hc := closeCover_sound (P := fun k =>
      closeKeyAux (nerveCutoff nerveTable8 D) bcbFloor8 (activeLists ts (bitsOf8 lab))
        (keyTree ks) k 8 0 k 1) 0 cchunks hccov (fun s hs => List.all_eq_true.1 hcchk s hs)
    simpa [closeOKK] using hc

end Sweep
end KnotVolume
