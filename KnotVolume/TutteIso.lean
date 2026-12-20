/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.TutteData

import KnotVolume.Tactics

/-!
# Computable Rooted-Map Isomorphism Checker and Edge-Insertion Witness Soundness

Defines:
* `isRootedIsoB`: linear-time BFS rooted-isomorphism finder with explicit two-sided inverse
  verification (`checkIsoPair`), and its soundness theorem `isRootedIsoB_sound`;
* `insEdgePerm` and `tableInsEdge`: edge insertion across a face of a rotation system
  `τ : Equiv.Perm (Dart E)` (matched pointwise with `tableInsEdge` in `dartCode_insEdgePerm_table`);
* `tableFaceRest` and `mem_tableFaceRest_of_sameCycle`: enumerates every non-root dart on the
  `facePerm τ`-orbit of a root dart `r`;
* `checkStep` / `checkStepSlice` and `checkStep_sound`: kernel-checkable witnesses showing every
  face-orbit edge insertion `(insEdgePerm τ r b, d₀)` and its dual `(dualPerm (insEdgePerm τ r b), d₀)`
  from a parent level `src` is `RootedIso` to an entry of the next level `dst`.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

/-! ### Dart-code arithmetic helpers -/

theorem dartCode_lt {E : ℕ} (d : Dart E) : dartCode d < 2 * E := by
  rcases d with ⟨e, b⟩
  unfold dartCode
  cases b <;> simp <;> omega

theorem dartCode_dartOfCode_lt {E : ℕ} (hE : 0 < E) {n : ℕ} (hn : n < 2 * E) :
    dartCode (dartOfCode hE n) = n := by
  unfold dartCode dartOfCode
  have hdiv : n / 2 < E := by omega
  simp only [Nat.mod_eq_of_lt hdiv]
  by_cases hmod : n % 2 = 1
  · simp only [hmod, decide_true, Bool.toNat_true]; omega
  · simp only [hmod, decide_false, Bool.toNat_false]; omega

theorem two_mul_xor_one (n : ℕ) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (1 : ℕ) / 2 = 0 := by decide
    have h2 : (2 * n) / 2 = n := by omega
    have h3 : (2 * n + 1) / 2 = n := by omega
    rw [h1, h2, h3, Nat.zero_testBit, Bool.xor_false]

theorem two_mul_add_one_xor_one (n : ℕ) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem dartCode_oppositeDart {E : ℕ} (d : Dart E) :
    dartCode (oppositeDart d) = dartCode d ^^^ 1 := by
  rcases d with ⟨e, b⟩
  unfold oppositeDart dartCode
  cases b
  · simpa using (two_mul_xor_one e.val).symm
  · simpa using (two_mul_add_one_xor_one e.val).symm

theorem xor_one_lt {n : ℕ} {c : ℕ} (hc : c < 2 * n) : c ^^^ 1 < 2 * n := by
  have hne : 0 < n := by omega
  have h := dartCode_lt (oppositeDart (dartOfCode hne c))
  rwa [dartCode_oppositeDart, dartCode_dartOfCode_lt hne hc] at h

theorem dartOfCode_xor_one {E : ℕ} (hE : 0 < E) {c : ℕ} (hc : c < 2 * E) :
    dartOfCode hE (c ^^^ 1) = oppositeDart (dartOfCode hE c) := by
  apply dartCode_injective
  rw [dartCode_oppositeDart, dartCode_dartOfCode_lt hE hc,
    dartCode_dartOfCode_lt hE (xor_one_lt hc)]

/-! ### Table representations of permutations -/

/-- A table `t` represents `σ : Equiv.Perm (Dart E)` if it has length `2 * E` and matches
`dartCode (σ d)` at every dart `d`. -/
def TableRepresents {E : ℕ} (t : List ℕ) (σ : Equiv.Perm (Dart E)) : Prop :=
  t.length = 2 * E ∧ ∀ d : Dart E, dartCode (σ d) = t.getD (dartCode d) 0

/-- Valid table predicate for `E` edges. -/
def tableValid {E : ℕ} (hE : 0 < E) (t : List ℕ) : Bool :=
  t.length == 2 * E && t.all (· < 2 * E) && tableOK hE t

theorem tableValid_len {E : ℕ} {hE : 0 < E} {t : List ℕ} (hv : tableValid hE t = true) :
    t.length = 2 * E := by
  simp only [tableValid, Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1

theorem tableValid_ok {E : ℕ} {hE : 0 < E} {t : List ℕ} (hv : tableValid hE t = true) :
    tableOK hE t = true := by
  simp only [tableValid, Bool.and_eq_true] at hv; exact hv.2

theorem tableValid_getD_lt {E : ℕ} {hE : 0 < E} {t : List ℕ} (hv : tableValid hE t = true)
    {c : ℕ} (hc : c < 2 * E) : t.getD c 0 < 2 * E := by
  simp only [tableValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  have hlt : c < t.length := by rw [hv.1.1]; exact hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hv.1.2 _ (List.getElem_mem hlt)

theorem tableRepresents_permOfTable {E : ℕ} {hE : 0 < E} {t : List ℕ}
    (hv : tableValid hE t = true) :
    TableRepresents t (permOfTable hE t (tableValid_ok hv)) := by
  refine ⟨tableValid_len hv, fun d => ?_⟩
  change dartCode (dartOfCode hE (t.getD (dartCode d) 0)) = _
  exact dartCode_dartOfCode_lt hE (tableValid_getD_lt hv (dartCode_lt d))

/-- The exact table of any permutation `σ : Equiv.Perm (Dart E)` (`0 < E`). -/
def tableOfPerm {E : ℕ} (hE : 0 < E) (σ : Equiv.Perm (Dart E)) : List ℕ :=
  (List.range (2 * E)).map fun c => dartCode (σ (dartOfCode hE c))

theorem tableRepresents_tableOfPerm {E : ℕ} (hE : 0 < E) (σ : Equiv.Perm (Dart E)) :
    TableRepresents (tableOfPerm hE σ) σ := by
  refine ⟨by simp [tableOfPerm], fun d => ?_⟩
  have hc := dartCode_lt d
  have hlt : dartCode d < (tableOfPerm hE σ).length := by simp [tableOfPerm, hc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [tableOfPerm, List.getElem_map, List.getElem_range, dartOfCode_dartCode]

/-- The dual table `t*[c] = t[c ^^^ 1]`, matching `dualPerm σ d = σ (oppositeDart d)`. -/
def tableDual (t : List ℕ) : List ℕ :=
  (List.range t.length).map fun c => t.getD (c ^^^ 1) 0

theorem tableDual_getD {E : ℕ} {t : List ℕ} (hlen : t.length = 2 * E) {c : ℕ} (hc : c < 2 * E) :
    (tableDual t).getD c 0 = t.getD (c ^^^ 1) 0 := by
  unfold tableDual
  have hlt : c < ((List.range t.length).map fun c => t.getD (c ^^^ 1) 0).length := by
    simp [hlen, hc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_range]

theorem tableRepresents_tableDual {E : ℕ} {t : List ℕ} {σ : Equiv.Perm (Dart E)}
    (ht : TableRepresents t σ) : TableRepresents (tableDual t) (dualPerm σ) := by
  refine ⟨by simp [tableDual, ht.1], fun d => ?_⟩
  rw [tableDual_getD ht.1 (dartCode_lt d), ← dartCode_oppositeDart, ← ht.2 (oppositeDart d)]
  rfl

/-- Table corresponding to `classOp op σ`: `0 ↦ σ`, `1 ↦ dualPerm σ`, `2 ↦ σ⁻¹`, `3 ↦ (dualPerm σ)⁻¹`. -/
def tableClassOp (op : ℕ) (t : List ℕ) : List ℕ :=
  match op with
  | 0 => t
  | 1 => tableDual t
  | 2 => tableInv t
  | _ => tableInv (tableDual t)

theorem tableRepresents_tableInv {E : ℕ} (hE : 0 < E) {t : List ℕ} {σ : Equiv.Perm (Dart E)}
    (ht : TableRepresents t σ) : TableRepresents (tableInv t) σ⁻¹ := by
  refine ⟨by simp [tableInv, ht.1], fun d => ?_⟩
  have hlt : dartCode d < (tableInv t).length := by simp [tableInv, ht.1, dartCode_lt d]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [tableInv, List.getElem_map, List.getElem_range]
  have hnodup : t.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < 2 * E := ht.1 ▸ i.isLt
    have hj : j.val < 2 * E := ht.1 ▸ j.isLt
    have h1 : dartCode (σ (dartOfCode hE i.val)) = t[i.val]'i.isLt := by
      have := ht.2 (dartOfCode hE i.val)
      rw [dartCode_dartOfCode_lt hE hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.isLt, Option.getD_some] at this
      exact this
    have h2 : dartCode (σ (dartOfCode hE j.val)) = t[j.val]'j.isLt := by
      have := ht.2 (dartOfCode hE j.val)
      rw [dartCode_dartOfCode_lt hE hj, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem j.isLt, Option.getD_some] at this
      exact this
    have hdeq := σ.injective (dartCode_injective (h1.trans (hij.trans h2.symm)))
    have hceq := congrArg dartCode hdeq
    rw [dartCode_dartOfCode_lt hE hi, dartCode_dartOfCode_lt hE hj] at hceq
    exact Fin.ext hceq
  have hy_lt : dartCode (σ⁻¹ d) < t.length := by rw [ht.1]; exact dartCode_lt _
  have hy_eq : t[dartCode (σ⁻¹ d)]'hy_lt = dartCode d := by
    have := ht.2 (σ⁻¹ d)
    rw [perm_apply_inv_self, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hy_lt, Option.getD_some] at this
    exact this.symm
  rw [← hy_eq]
  have hmem : t[dartCode (σ⁻¹ d)]'hy_lt ∈ t := List.getElem_mem hy_lt
  have hlt_idx : t.idxOf (t[dartCode (σ⁻¹ d)]'hy_lt) < t.length := List.idxOf_lt_length_iff.2 hmem
  have hget_idx : t[t.idxOf (t[dartCode (σ⁻¹ d)]'hy_lt)]'hlt_idx = t[dartCode (σ⁻¹ d)]'hy_lt :=
    List.getElem_idxOf hlt_idx
  exact (congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnodup)
    (a₁ := ⟨_, hlt_idx⟩) (a₂ := ⟨_, hy_lt⟩) hget_idx)).symm

theorem tableRepresents_tableClassOp {E : ℕ} (hE : 0 < E) (op : ℕ) {t : List ℕ}
    {σ : Equiv.Perm (Dart E)} (ht : TableRepresents t σ) :
    TableRepresents (tableClassOp op t) (classOp op σ) := by
  match op with
  | 0 => exact ht
  | 1 => exact tableRepresents_tableDual ht
  | 2 => exact tableRepresents_tableInv hE ht
  | op + 3 => exact tableRepresents_tableInv hE (tableRepresents_tableDual ht)

/-! ### Edge insertion (`insEdgePerm` and `tableInsEdge`) -/

/-- Embed `Dart E` into `Dart (E + 1)` via `Fin.castSucc`. -/
def castDart {E : ℕ} (d : Dart E) : Dart (E + 1) := (d.1.castSucc, d.2)

theorem castDart_injective {E : ℕ} : Function.Injective (castDart (E := E)) := by
  rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
  simp only [castDart, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castSucc_injective E h.1) h.2

theorem dartCode_castDart {E : ℕ} (d : Dart E) : dartCode (castDart d) = dartCode d := by
  rcases d with ⟨e, b⟩; rfl

theorem castDart_oppositeDart {E : ℕ} (d : Dart E) :
    castDart (oppositeDart d) = oppositeDart (castDart d) := rfl

/-- The two new darts of edge `Fin.last E` in `Dart (E + 1)`. -/
def lastDart0 (E : ℕ) : Dart (E + 1) := (Fin.last E, false)
def lastDart1 (E : ℕ) : Dart (E + 1) := (Fin.last E, true)

theorem dartCode_lastDart0 (E : ℕ) : dartCode (lastDart0 E) = 2 * E := by
  simp [lastDart0, dartCode]

theorem dartCode_lastDart1 (E : ℕ) : dartCode (lastDart1 E) = 2 * E + 1 := by
  simp [lastDart1, dartCode]

theorem castDart_ne_lastDart0 {E : ℕ} (d : Dart E) : castDart d ≠ lastDart0 E := by
  intro h; have := congrArg (fun x => x.1.val) h; simp [castDart, lastDart0] at this; omega

theorem castDart_ne_lastDart1 {E : ℕ} (d : Dart E) : castDart d ≠ lastDart1 E := by
  intro h; have := congrArg (fun x => x.1.val) h; simp [castDart, lastDart1] at this; omega

theorem lastDart0_ne_lastDart1 (E : ℕ) : lastDart0 E ≠ lastDart1 E := by
  intro h; have := congrArg Prod.snd h; simp [lastDart0, lastDart1] at this

theorem dart_succ_cases {E : ℕ} (d : Dart (E + 1)) :
    (∃ d' : Dart E, d = castDart d') ∨ d = lastDart0 E ∨ d = lastDart1 E := by
  rcases d with ⟨e, b⟩
  by_cases h : e.val < E
  · left; exact ⟨(⟨e.val, h⟩, b), Prod.ext (Fin.ext rfl) rfl⟩
  · right
    have he : e = Fin.last E := Fin.ext (by have := e.isLt; simp [Fin.last]; omega)
    subst he
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Lift `τ : Equiv.Perm (Dart E)` to `Equiv.Perm (Dart (E + 1))` fixing `lastDart0 E` and `lastDart1 E`. -/
def liftPerm {E : ℕ} (τ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart (E + 1)) where
  toFun d :=
    if h : d.1.val < E then castDart (τ (⟨d.1.val, h⟩, d.2)) else d
  invFun d :=
    if h : d.1.val < E then castDart (τ⁻¹ (⟨d.1.val, h⟩, d.2)) else d
  left_inv d := by
    rcases d with ⟨⟨v, hv⟩, b⟩
    dsimp only
    by_cases h : v < E
    · simp only [h, ↓reduceDIte, castDart, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      have h1 : (τ⁻¹ ((τ (⟨v, h⟩, b)).1, (τ (⟨v, h⟩, b)).2)) = (⟨v, h⟩, b) := by
        simpa using perm_inv_apply_self τ (⟨v, h⟩, b)
      rw [h1]; rfl
    · simp only [h, ↓reduceDIte]
  right_inv d := by
    rcases d with ⟨⟨v, hv⟩, b⟩
    dsimp only
    by_cases h : v < E
    · simp only [h, ↓reduceDIte, castDart, Fin.val_castSucc, Fin.is_lt, Fin.eta]
      have h1 : (τ ((τ⁻¹ (⟨v, h⟩, b)).1, (τ⁻¹ (⟨v, h⟩, b)).2)) = (⟨v, h⟩, b) := by
        simpa using perm_apply_inv_self τ (⟨v, h⟩, b)
      rw [h1]; rfl
    · simp only [h, ↓reduceDIte]

@[simp] theorem liftPerm_castDart {E : ℕ} (τ : Equiv.Perm (Dart E)) (d : Dart E) :
    liftPerm τ (castDart d) = castDart (τ d) := by
  rcases d with ⟨e, b⟩
  simp [liftPerm, castDart, e.isLt]

@[simp] theorem liftPerm_lastDart0 {E : ℕ} (τ : Equiv.Perm (Dart E)) :
    liftPerm τ (lastDart0 E) = lastDart0 E := by
  simp [liftPerm, lastDart0]

@[simp] theorem liftPerm_lastDart1 {E : ℕ} (τ : Equiv.Perm (Dart E)) :
    liftPerm τ (lastDart1 E) = lastDart1 E := by
  simp [liftPerm, lastDart1]

/-- Insert edge `Fin.last E` into `τ : Equiv.Perm (Dart E)` with `d₀ ↦ a` and `d₁ ↦ b`. -/
def insEdgePerm {E : ℕ} (τ : Equiv.Perm (Dart E)) (a b : Dart E) : Equiv.Perm (Dart (E + 1)) :=
  Equiv.swap (lastDart0 E) (castDart a) * Equiv.swap (lastDart1 E) (castDart b) * liftPerm τ

/-- Table version of `insEdgePerm`: replace `a` by `2E`, `b` by `2E + 1`, and append `[a, b]`. -/
def tableInsEdge (t : List ℕ) (a b : ℕ) : List ℕ :=
  let n := t.length
  (t.map fun v => if v == a then n else if v == b then n + 1 else v) ++ [a, b]

theorem tableRepresents_tableInsEdge {E : ℕ} {t : List ℕ} {τ : Equiv.Perm (Dart E)}
    (ht : TableRepresents t τ) {a b : Dart E} (hab : a ≠ b) :
    TableRepresents (tableInsEdge t (dartCode a) (dartCode b)) (insEdgePerm τ a b) := by
  refine ⟨by simp [tableInsEdge, ht.1]; omega, fun d => ?_⟩
  unfold tableInsEdge insEdgePerm
  rw [ht.1]
  have ha0 : castDart a ≠ lastDart0 E := castDart_ne_lastDart0 a
  have ha1 : castDart a ≠ lastDart1 E := castDart_ne_lastDart1 a
  have hb0 : castDart b ≠ lastDart0 E := castDart_ne_lastDart0 b
  have hb1 : castDart b ≠ lastDart1 E := castDart_ne_lastDart1 b
  have hab' : castDart a ≠ castDart b := fun h => hab (castDart_injective h)
  have h01 : lastDart0 E ≠ lastDart1 E := lastDart0_ne_lastDart1 E
  rcases dart_succ_cases d with ⟨d', rfl⟩ | rfl | rfl
  · have hlt : dartCode d' < t.length := by rw [ht.1]; exact dartCode_lt d'
    let gmap : ℕ → ℕ := fun v =>
      if v == dartCode a then 2 * E else if v == dartCode b then 2 * E + 1 else v
    have hlt_map : dartCode d' < (t.map gmap).length := by simp [hlt]
    have hlt_app : dartCode d' < (t.map gmap ++ [dartCode a, dartCode b]).length := by
      simp [hlt]; omega
    rw [dartCode_castDart, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt_app, Option.getD_some,
      List.getElem_append_left hlt_map, List.getElem_map]
    have htv : t[dartCode d']'hlt = dartCode (τ d') := by
      have := ht.2 d'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this
      exact this.symm
    rw [htv]
    simp only [Equiv.Perm.mul_apply, liftPerm_castDart]
    by_cases hda : τ d' = a
    · rw [hda, Equiv.swap_apply_of_ne_of_ne ha1 hab', Equiv.swap_apply_right,
        dartCode_lastDart0]
      simp [gmap]
    · by_cases hdb : τ d' = b
      · rw [hdb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm ha1.symm,
          dartCode_lastDart1]
        have hba : dartCode b ≠ dartCode a := fun h => hab (dartCode_injective h).symm
        simp [gmap, hba]
      · have hc1 : castDart (τ d') ≠ lastDart1 E := castDart_ne_lastDart1 _
        have hc0 : castDart (τ d') ≠ lastDart0 E := castDart_ne_lastDart0 _
        have hca : castDart (τ d') ≠ castDart a := fun h => hda (castDart_injective h)
        have hcb : castDart (τ d') ≠ castDart b := fun h => hdb (castDart_injective h)
        rw [Equiv.swap_apply_of_ne_of_ne hc1 hcb, Equiv.swap_apply_of_ne_of_ne hc0 hca,
          dartCode_castDart]
        have h1 : dartCode (τ d') ≠ dartCode a := fun h => hda (dartCode_injective h)
        have h2 : dartCode (τ d') ≠ dartCode b := fun h => hdb (dartCode_injective h)
        simp [gmap, h1, h2]
  · have hlt0 : 2 * E < ((t.map fun v => if v == dartCode a then 2 * E
        else if v == dartCode b then 2 * E + 1 else v) ++ [dartCode a, dartCode b]).length := by
      simp [ht.1]
    rw [dartCode_lastDart0, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt0, Option.getD_some,
      List.getElem_append_right (by simp [ht.1])]
    simp only [List.length_map, ht.1, Nat.sub_self, List.getElem_cons_zero,
      Equiv.Perm.mul_apply, liftPerm_lastDart0,
      Equiv.swap_apply_of_ne_of_ne h01 hb0.symm, Equiv.swap_apply_left, dartCode_castDart]
  · have hlt1 : 2 * E + 1 < ((t.map fun v => if v == dartCode a then 2 * E
        else if v == dartCode b then 2 * E + 1 else v) ++ [dartCode a, dartCode b]).length := by
      simp [ht.1]
    rw [dartCode_lastDart1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, Option.getD_some,
      List.getElem_append_right (by simp [ht.1])]
    simp only [List.length_map, ht.1, show 2 * E + 1 - 2 * E = 1 by omega,
      List.getElem_cons_succ, List.getElem_cons_zero,
      Equiv.Perm.mul_apply, liftPerm_lastDart1,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hab'.symm, dartCode_castDart]

/-! ### Face-orbit enumeration on tables -/

/-- Walk the face orbit of `r` in table `t` (starting at `fp[r]`), stopping on return to `r`. -/
def tableFaceRestAux (fp : List ℕ) (r : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur == r then [] else cur :: tableFaceRestAux fp r fuel (fp.getD cur 0)

def tableFaceRest (t : List ℕ) (r : ℕ) : List ℕ :=
  let fp := tableDual t
  tableFaceRestAux fp r t.length (fp.getD r 0)

theorem mem_tableFaceRestAux_of_iter {E : ℕ} {fp : List ℕ} {φ : Equiv.Perm (Dart E)}
    (hfp : TableRepresents fp φ) (r : Dart E) :
    ∀ (fuel k : ℕ) (cur : Dart E), k < fuel →
      (∀ j ≤ k, φ^[j] cur ≠ r) →
      dartCode (φ^[k] cur) ∈ tableFaceRestAux fp (dartCode r) fuel (dartCode cur)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | fuel + 1, 0, cur, _, hne => by
    unfold tableFaceRestAux
    have h0 : cur ≠ r := hne 0 le_rfl
    have hbeq : (dartCode cur == dartCode r) = false :=
      beq_false_of_ne (fun h => h0 (dartCode_injective h))
    simp [hbeq]
  | fuel + 1, k + 1, cur, hk, hne => by
    unfold tableFaceRestAux
    have h0 : cur ≠ r := hne 0 (Nat.zero_le _)
    have hbeq : (dartCode cur == dartCode r) = false :=
      beq_false_of_ne (fun h => h0 (dartCode_injective h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
    right
    rw [← hfp.2 cur, Function.iterate_succ_apply]
    exact mem_tableFaceRestAux_of_iter hfp r fuel k (φ cur) (Nat.lt_of_succ_lt_succ hk)
      (fun j hj => by
        rw [← Function.iterate_succ_apply]
        exact hne (j + 1) (Nat.succ_le_succ hj))

theorem mem_tableFaceRest_of_iter {E : ℕ} {t : List ℕ} {τ : Equiv.Perm (Dart E)}
    (ht : TableRepresents t τ) {r b : Dart E} (hbr : b ≠ r)
    (hiter : ∃ k : ℕ, (facePerm τ)^[k] r = b) :
    dartCode b ∈ tableFaceRest t (dartCode r) := by
  have hfp : TableRepresents (tableDual t) (facePerm τ) := tableRepresents_tableDual ht
  -- Find minimal positive m with (facePerm τ)^[m] r = b
  have hex : ∃ m : ℕ, (facePerm τ)^[m] r = b := hiter
  let m := Nat.find hex
  have hm_eq : (facePerm τ)^[m] r = b := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Function.iterate_zero_apply] at hm_eq
    exact hbr hm_eq.symm
  -- No j with 1 ≤ j ≤ m has (facePerm τ)^[j] r = r (by minimality of m)
  have hno_ret : ∀ j, 0 < j → j ≤ m → (facePerm τ)^[j] r ≠ r := by
    intro j hjpos hjle hret
    have hlt : m - j < m := by omega
    have hstep : (facePerm τ)^[m - j] r = b := by
      have : (facePerm τ)^[m - j] ((facePerm τ)^[j] r) = (facePerm τ)^[m] r := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjle]
      rw [hret, hm_eq] at this
      exact this
    exact Nat.find_min hex hlt hstep
  -- All (facePerm τ)^[j] r for 0 ≤ j < m are distinct, so m ≤ 2 * E
  have hm_lt : m < 2 * E := by
    by_contra hge
    have hcard : Fintype.card (Dart E) < Fintype.card (Fin (2 * E + 1)) := by
      simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun s : Fin (2 * E + 1) => (facePerm τ)^[s.val] r) hcard
    wlog hlt_ij : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hper : (facePerm τ)^[j.val - i.val] r = r := by
      have hcomp : (facePerm τ)^[i.val] ((facePerm τ)^[j.val - i.val] r) =
          (facePerm τ)^[i.val] r := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt_ij)]
        exact heq.symm
      exact ((facePerm τ).bijective.iterate i.val).injective hcomp
    have h1 : 0 < j.val - i.val := by omega
    have h2 : j.val - i.val ≤ m := by have := j.isLt; omega
    exact hno_ret (j.val - i.val) h1 h2 hper
  unfold tableFaceRest
  dsimp only
  rw [ht.1, ← hfp.2 r]
  have hm_sub : m - 1 < 2 * E := by omega
  have hmem := mem_tableFaceRestAux_of_iter hfp r (2 * E) (m - 1) (facePerm τ r) hm_sub
    (fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hno_ret (j + 1) (Nat.succ_pos j) (by omega))
  have hstep_eq : (facePerm τ)^[m - 1] (facePerm τ r) = b := by
    rw [← Function.iterate_succ_apply, show (m - 1).succ = m by omega, hm_eq]
  rw [hstep_eq] at hmem
  exact hmem

/-! ### Linear-time BFS rooted-isomorphism finder and soundness -/

/-- Queue-based BFS constructing a candidate isomorphism `(f, finv)` sending `r1 ↦ r2`. -/
def bfsIsoAux (n2 : ℕ) (t1 t2 : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, f, finv => (f, finv)
  | _ + 1, [], f, finv => (f, finv)
  | fuel + 1, x :: q, f, finv =>
    let fx := f.getD x n2
    let nx1 := t1.getD x 0
    let nfx1 := t2.getD fx 0
    let (f1, finv1, q1) :=
      if f.getD nx1 n2 == n2 then
        (f.set nx1 nfx1, finv.set nfx1 nx1, q ++ [nx1])
      else (f, finv, q)
    let nx2 := x ^^^ 1
    let nfx2 := fx ^^^ 1
    let (f2, finv2, q2) :=
      if f1.getD nx2 n2 == n2 then
        (f1.set nx2 nfx2, finv1.set nfx2 nx2, q1 ++ [nx2])
      else (f1, finv1, q1)
    bfsIsoAux n2 t1 t2 fuel q2 f2 finv2

/-- Verify directly that `(f, finv)` is a `CommutesAlpha` rooted isomorphism `(t1, r1) → (t2, r2)`. -/
def checkIsoPair (n2 : ℕ) (t1 : List ℕ) (r1 : ℕ) (t2 : List ℕ) (r2 : ℕ)
    (f finv : List ℕ) : Bool :=
  f.getD r1 n2 == r2 &&
  (List.range n2).all fun c =>
    let fc := f.getD c n2
    let ic := finv.getD c n2
    fc < n2 && ic < n2 &&
    finv.getD fc n2 == c &&
    f.getD ic n2 == c &&
    f.getD (c ^^^ 1) n2 == (fc ^^^ 1) &&
    f.getD (t1.getD c 0) n2 == t2.getD fc 0

/-- Computable rooted-isomorphism test between two dart-table rooted maps. -/
def isRootedIsoB (t1 : List ℕ) (r1 : ℕ) (t2 : List ℕ) (r2 : ℕ) : Bool :=
  let n2 := t1.length
  if t2.length != n2 then false
  else
    let init := List.replicate n2 n2
    let (f, finv) := bfsIsoAux n2 t1 t2 n2 [r1] (init.set r1 r2) (init.set r2 r1)
    checkIsoPair n2 t1 r1 t2 r2 f finv

theorem checkIsoPair_sound {E : ℕ} (hE : 0 < E)
    {σ₁ σ₂ : Equiv.Perm (Dart E)} {t₁ t₂ : List ℕ} {r₁ r₂ : ℕ} {f finv : List ℕ}
    (ht₁ : ∀ d : Dart E, dartCode (σ₁ d) = t₁.getD (dartCode d) 0)
    (ht₂ : ∀ d : Dart E, dartCode (σ₂ d) = t₂.getD (dartCode d) 0)
    (hr₁ : r₁ < 2 * E) (hr₂ : r₂ < 2 * E)
    (hchk : checkIsoPair (2 * E) t₁ r₁ t₂ r₂ f finv = true) :
    RootedIso (σ₁, dartOfCode hE r₁) (σ₂, dartOfCode hE r₂) := by
  simp only [checkIsoPair, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  obtain ⟨hroot, hall⟩ := hchk
  let fPerm : Equiv.Perm (Dart E) :=
    { toFun := fun d => dartOfCode hE (f.getD (dartCode d) (2 * E))
      invFun := fun d => dartOfCode hE (finv.getD (dartCode d) (2 * E))
      left_inv := fun d => by
        have hd := hall (dartCode d) (dartCode_lt d)
        apply dartCode_injective
        dsimp only
        rw [dartCode_dartOfCode_lt hE hd.1.1.1.1.1,
          hd.1.1.1.2, dartCode_dartOfCode_lt hE (dartCode_lt d)]
      right_inv := fun d => by
        have hd := hall (dartCode d) (dartCode_lt d)
        apply dartCode_injective
        dsimp only
        rw [dartCode_dartOfCode_lt hE hd.1.1.1.1.2,
          hd.1.1.2, dartCode_dartOfCode_lt hE (dartCode_lt d)] }
  refine ⟨fPerm, ?_, ?_, ?_⟩
  · intro d
    have hd := hall (dartCode d) (dartCode_lt d)
    have hopp := hall (dartCode (oppositeDart d)) (dartCode_lt _)
    apply dartCode_injective
    change dartCode (dartOfCode hE (f.getD (dartCode (oppositeDart d)) (2 * E))) =
      dartCode (oppositeDart (dartOfCode hE (f.getD (dartCode d) (2 * E))))
    rw [dartCode_dartOfCode_lt hE hopp.1.1.1.1.1, dartCode_oppositeDart,
      dartCode_oppositeDart, dartCode_dartOfCode_lt hE hd.1.1.1.1.1, hd.1.2]
  · intro d
    have hd := hall (dartCode d) (dartCode_lt d)
    have hsd := hall (dartCode (σ₁ d)) (dartCode_lt _)
    apply dartCode_injective
    change dartCode (dartOfCode hE (f.getD (dartCode (σ₁ d)) (2 * E))) =
      dartCode (σ₂ (dartOfCode hE (f.getD (dartCode d) (2 * E))))
    rw [dartCode_dartOfCode_lt hE hsd.1.1.1.1.1, ht₁ d, ht₂,
      dartCode_dartOfCode_lt hE hd.1.1.1.1.1, hd.2]
  · apply dartCode_injective
    change dartCode (dartOfCode hE (f.getD (dartCode (dartOfCode hE r₁)) (2 * E))) =
      dartCode (dartOfCode hE r₂)
    rw [dartCode_dartOfCode_lt hE hr₁, hroot]

theorem isRootedIsoB_sound {E : ℕ} (hE : 0 < E)
    {σ₁ σ₂ : Equiv.Perm (Dart E)} {t₁ t₂ : List ℕ} {r₁ r₂ : ℕ}
    (ht₁ : TableRepresents t₁ σ₁) (ht₂ : TableRepresents t₂ σ₂)
    (hr₁ : r₁ < 2 * E) (hr₂ : r₂ < 2 * E)
    (hiso : isRootedIsoB t₁ r₁ t₂ r₂ = true) :
    RootedIso (σ₁, dartOfCode hE r₁) (σ₂, dartOfCode hE r₂) := by
  unfold isRootedIsoB at hiso
  rw [ht₁.1, ht₂.1] at hiso
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hiso
  exact checkIsoPair_sound hE ht₁.2 ht₂.2 hr₁ hr₂ hiso

/-! ### Step-witness checker and soundness -/

/-- Check one parent `(t, r)` against its row of target index pairs `row` into `dst`. -/
def checkParentRow (E : ℕ) (t : List ℕ) (r : ℕ) (dst : List (List ℕ × ℕ))
    (row : List (ℕ × ℕ)) : Bool :=
  let bs := tableFaceRest t r
  let d0 := 2 * E
  bs.length == row.length &&
  (bs.zip row).all fun (b, (j1, j2)) =>
    let s1 := tableInsEdge t r b
    let s2 := tableDual s1
    let dst1 := dst.getD j1 ([], 0)
    let dst2 := dst.getD j2 ([], 0)
    decide (j1 < dst.length) && decide (j2 < dst.length) &&
    isRootedIsoB s1 d0 dst1.1 dst1.2 &&
    isRootedIsoB s2 d0 dst2.1 dst2.2

/-- Check a slice `[lo, hi)` of parents in `src` against `wit` and `dst`. -/
def checkStepSlice (E lo hi : ℕ) (src dst : List (List ℕ × ℕ))
    (wit : List (List (ℕ × ℕ))) : Bool :=
  ((src.zip wit).drop lo |>.take (hi - lo)).all fun ((t, r), row) =>
    checkParentRow E t r dst row

/-- Check all parents in `src` against `wit` and `dst`. -/
def checkStep (E : ℕ) (src dst : List (List ℕ × ℕ)) (wit : List (List (ℕ × ℕ))) : Bool :=
  src.length == wit.length &&
  (src.zip wit).all fun ((t, r), row) => checkParentRow E t r dst row

theorem checkParentRow_sound {E : ℕ}
    {t : List ℕ} {r : ℕ} {τ : Equiv.Perm (Dart E)}
    {dst : List (List ℕ × ℕ)} {row : List (ℕ × ℕ)}
    {dstPerm : ∀ p ∈ dst, Equiv.Perm (Dart (E + 1))}
    (ht : TableRepresents t τ) (hr : r < 2 * E)
    (hdst_rep : ∀ p (hp : p ∈ dst), TableRepresents p.1 (dstPerm p hp) ∧ p.2 < 2 * (E + 1))
    (hchk : checkParentRow E t r dst row = true) :
    ∀ b : Dart E, b ≠ dartOfCode (by omega) r →
      (∃ k : ℕ, (facePerm τ)^[k] (dartOfCode (by omega) r) = b) →
      (∃ p, ∃ hp : p ∈ dst,
        RootedIso (insEdgePerm τ (dartOfCode (by omega) r) b, lastDart0 E)
          (dstPerm p hp, dartOfCode (Nat.succ_pos E) p.2)) ∧
      (∃ p, ∃ hp : p ∈ dst,
        RootedIso (dualPerm (insEdgePerm τ (dartOfCode (by omega) r) b), lastDart0 E)
          (dstPerm p hp, dartOfCode (Nat.succ_pos E) p.2)) := by
  have hE : 0 < E := by omega
  have hE1 : 0 < E + 1 := Nat.succ_pos E
  simp only [checkParentRow, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hlen, hall⟩ := hchk
  intro b hbr hiter
  have hb_mem : dartCode b ∈ tableFaceRest t r := by
    have hr_code : dartCode (dartOfCode hE r) = r := dartCode_dartOfCode_lt hE hr
    rw [← hr_code]
    exact mem_tableFaceRest_of_iter ht hbr hiter
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.1 hb_mem
  have hk_row : k < row.length := by omega
  have hk_zip : k < ((tableFaceRest t r).zip row).length := by simp [hk_lt, hk_row]
  have hpair_mem : (dartCode b, row[k]'hk_row) ∈ (tableFaceRest t r).zip row := by
    rw [List.mem_iff_getElem]
    exact ⟨k, hk_zip, by simp [hk_eq]⟩
  have hpair := List.all_eq_true.1 hall _ hpair_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
  set j1 := (row[k]'hk_row).1
  set j2 := (row[k]'hk_row).2
  obtain ⟨⟨⟨hj1, hj2⟩, hiso1⟩, hiso2⟩ := hpair
  have hr_code : dartCode (dartOfCode hE r) = r := dartCode_dartOfCode_lt hE hr
  have hs1_rep : TableRepresents (tableInsEdge t r (dartCode b))
      (insEdgePerm τ (dartOfCode hE r) b) := by
    have h0 := tableRepresents_tableInsEdge ht hbr.symm
    rwa [hr_code] at h0
  have hs2_rep : TableRepresents (tableDual (tableInsEdge t r (dartCode b)))
      (dualPerm (insEdgePerm τ (dartOfCode hE r) b)) :=
    tableRepresents_tableDual hs1_rep
  have hd0 : dartOfCode hE1 (2 * E) = lastDart0 E := by
    apply dartCode_injective
    rw [dartCode_dartOfCode_lt hE1 (by omega), dartCode_lastDart0]
  have hget1 : dst.getD j1 ([], 0) = dst[j1]'hj1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
  have hget2 : dst.getD j2 ([], 0) = dst[j2]'hj2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  rw [hget1] at hiso1
  rw [hget2] at hiso2
  constructor
  · have hp1 : dst[j1]'hj1 ∈ dst := List.getElem_mem hj1
    obtain ⟨hrep1, hr1⟩ := hdst_rep _ hp1
    refine ⟨dst[j1]'hj1, hp1, ?_⟩
    rw [← hd0]
    exact isRootedIsoB_sound hE1 hs1_rep hrep1 (by omega) hr1 hiso1
  · have hp2 : dst[j2]'hj2 ∈ dst := List.getElem_mem hj2
    obtain ⟨hrep2, hr2⟩ := hdst_rep _ hp2
    refine ⟨dst[j2]'hj2, hp2, ?_⟩
    rw [← hd0]
    exact isRootedIsoB_sound hE1 hs2_rep hrep2 (by omega) hr2 hiso2

theorem checkStep_of_slices {E : ℕ} {src dst : List (List ℕ × ℕ)} {wit : List (List (ℕ × ℕ))}
    (hlen : src.length = wit.length)
    (hcover : ∀ i < src.length,
      ∃ lo hi, lo ≤ i ∧ i < hi ∧ checkStepSlice E lo hi src dst wit = true) :
    checkStep E src dst wit = true := by
  unfold checkStep
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨hlen, ?_⟩
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi_src : i < src.length := by simp at hi; omega
  obtain ⟨lo, hi', hlo, hhi, hsl⟩ := hcover i hi_src
  have hmem : (src.zip wit)[i]'hi ∈ ((src.zip wit).drop lo).take (hi' - lo) := by
    rw [List.mem_iff_getElem]
    refine ⟨i - lo, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  exact List.all_eq_true.1 hsl _ hmem

/-- Explicit table-list representation of `census7` (`408` entries). -/
noncomputable def census7Tables : List (List ℕ × ℕ) :=
  census7.map fun c => (tableClassOp c.2.1 (rep7Tables.getD c.1 []), c.2.2)

/-- Explicit table-list representation of `census8` (`1,938` entries). -/
noncomputable def census8Tables : List (List ℕ × ℕ) :=
  census8.map fun c => (tableClassOp c.2.1 (rep8Tables.getD c.1 []), c.2.2)

end Sweep
end KnotVolume
