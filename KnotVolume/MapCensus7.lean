/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep7

import KnotVolume.Tactics

/-!
# The census of rooted nonseparable planar maps with 7 edges

The 408 entries of `census7` are rooted maps `(classOp op (rep7 i), root)`: the 18 class maps
of the sweep, their duals and mirror images, each with a root. The kernel checks that every
entry is a nonseparable planar map and that their heap codes, an invariant of rooted
isomorphism (`heapCode_iso`), are strictly increasing, so the entries are pairwise
non-isomorphic. Given Tutte's count of the rooted nonseparable planar maps with 7 edges (408),
every such map is isomorphic to an entry (`census7_complete`).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

variable {E : ℕ}

/-! ### Rooted isomorphism -/

theorem commutesAlpha_one : CommutesAlpha (1 : Equiv.Perm (Dart E)) := fun _ => rfl

theorem CommutesAlpha.inv {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f) :
    CommutesAlpha f⁻¹ := by
  intro d
  apply f.injective
  rw [perm_apply_inv_self, hf, perm_apply_inv_self]

theorem CommutesAlpha.mul {f g : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (hg : CommutesAlpha g) : CommutesAlpha (f * g) := by
  intro d
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, hf]

theorem rootedIso_refl (x : Equiv.Perm (Dart E) × Dart E) : RootedIso x x :=
  ⟨1, commutesAlpha_one, fun _ => rfl, rfl⟩

theorem RootedIso.symm {x y : Equiv.Perm (Dart E) × Dart E} (h : RootedIso x y) :
    RootedIso y x := by
  obtain ⟨f, hf, hσ, hr⟩ := h
  refine ⟨f⁻¹, CommutesAlpha.inv hf, fun d => ?_, ?_⟩
  · apply f.injective
    rw [perm_apply_inv_self, hσ, perm_apply_inv_self]
  · rw [← hr, perm_inv_apply_self]

theorem RootedIso.trans {x y z : Equiv.Perm (Dart E) × Dart E} (h1 : RootedIso x y)
    (h2 : RootedIso y z) : RootedIso x z := by
  obtain ⟨f, hf, hσ, hr⟩ := h1
  obtain ⟨g, hg, hσ', hr'⟩ := h2
  refine ⟨g * f, CommutesAlpha.mul hg hf, fun d => ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, hσ']
  · rw [Equiv.Perm.mul_apply, hr, hr']

/-- The rooted nonseparable planar maps with `E` edges. -/
abbrev RootedPNS (E : ℕ) : Type := {x : Equiv.Perm (Dart E) × Dart E // PlanarNonsep x.1}

/-- Rooted isomorphism of rooted nonseparable planar maps. -/
def rootedPNSSetoid (E : ℕ) : Setoid (RootedPNS E) where
  r x y := RootedIso x.1 y.1
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => rfl, fun _ => rfl, rfl⟩,
     fun ⟨f, hf, hσ, hr⟩ =>
       ⟨f⁻¹,
        fun d => f.injective ((f.apply_symm_apply (oppositeDart d)).trans
          ((congrArg oppositeDart (f.apply_symm_apply d).symm).trans (hf (f⁻¹ d)).symm)),
        fun d => f.injective ((f.apply_symm_apply _).trans
          ((congrArg _ (f.apply_symm_apply d).symm).trans (hσ (f⁻¹ d)).symm)),
        (congrArg (⇑f⁻¹) hr.symm).trans (f.symm_apply_apply _)⟩,
     fun ⟨f, hf, hσ, hr⟩ ⟨g, hg, hσ', hr'⟩ =>
       ⟨g * f,
        fun d => (congrArg g (hf d)).trans (hg (f d)),
        fun d => (congrArg g (hσ d)).trans (hσ' (f d)),
        (congrArg g hr).trans hr'⟩⟩

/-- The number of rooted nonseparable planar maps with `E` edges, up to rooted isomorphism
(Tutte's census counts them: `2 (3E - 3)! / (E! (2E - 1)!)`, which is `408` at `E = 7`). -/
noncomputable def rootedPNSCount (E : ℕ) : ℕ := Nat.card (Quotient (rootedPNSSetoid E))

/-! ### Heap codes -/

/-- The next level of the heap: each position `p` has the children `σ p` and `α p`. -/
def nextLevel (σ : Equiv.Perm (Dart E)) : List (Dart E) → List (Dart E)
  | [] => []
  | p :: l => σ p :: oppositeDart p :: nextLevel σ l

/-- Level `d` of the heap of `(σ, r)`: the `2^d` darts reached from the root by `d` steps,
each `σ` or `α`. -/
def heapLevel (σ : Equiv.Perm (Dart E)) (r : Dart E) : ℕ → List (Dart E)
  | 0 => [r]
  | d + 1 => nextLevel σ (heapLevel σ r d)

/-- The first `D` levels of the heap (position `0` is the root, position `2i + 1` is `σ` of
position `i`, position `2i + 2` is `α` of position `i`). -/
def heapList (σ : Equiv.Perm (Dart E)) (r : Dart E) : ℕ → List (Dart E)
  | 0 => []
  | D + 1 => heapList σ r D ++ heapLevel σ r D

/-- Discovery labels: each position gets the label of its dart, the darts being numbered in
order of first appearance (`seen` lists the darts already numbered). -/
def discCode : List (Dart E) → List (Dart E) → List ℕ
  | _, [] => []
  | seen, d :: l =>
    if seen.idxOf d < seen.length then seen.idxOf d :: discCode seen l
    else seen.length :: discCode (seen ++ [d]) l

/-- The heap code of `(σ, r)` over `D` levels. -/
def heapCode (σ : Equiv.Perm (Dart E)) (r : Dart E) (D : ℕ) : List ℕ :=
  discCode [] (heapList σ r D)

theorem nextLevel_map {σ σ' f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (hσ : ∀ d, f (σ d) = σ' (f d)) : ∀ l, nextLevel σ' (l.map f) = (nextLevel σ l).map f
  | [] => rfl
  | p :: l => by
    have hf' : ∀ d, f (oppositeDart d) = oppositeDart (f d) := hf
    simp only [List.map_cons, nextLevel, nextLevel_map hf hσ l, hσ, hf']

theorem heapLevel_iso {σ σ' f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (hσ : ∀ d, f (σ d) = σ' (f d)) (r : Dart E) :
    ∀ d, heapLevel σ' (f r) d = (heapLevel σ r d).map f
  | 0 => rfl
  | d + 1 => by
    rw [heapLevel, heapLevel, heapLevel_iso hf hσ r d, nextLevel_map hf hσ]

theorem heapList_iso {σ σ' f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (hσ : ∀ d, f (σ d) = σ' (f d)) (r : Dart E) :
    ∀ D, heapList σ' (f r) D = (heapList σ r D).map f
  | 0 => rfl
  | D + 1 => by
    rw [heapList, heapList, heapList_iso hf hσ r D, heapLevel_iso hf hσ r D, List.map_append]

theorem idxOf_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {g : α → β}
    (hg : Function.Injective g) (l : List α) (a : α) :
    (l.map g).idxOf (g a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : b = a
    · subst h
      simp
    · have h' : g b ≠ g a := hg.ne h
      simp [h, h']

theorem discCode_map {f : Dart E → Dart E} (hf : Function.Injective f) :
    ∀ (l seen : List (Dart E)), discCode (seen.map f) (l.map f) = discCode seen l
  | [], _ => by simp [discCode]
  | d :: l, seen => by
    rw [List.map_cons, discCode, discCode, idxOf_map_inj hf, List.length_map]
    split_ifs
    · rw [discCode_map hf l seen]
    · have hmap : seen.map f ++ [f d] = (seen ++ [d]).map f := by simp
      rw [hmap, discCode_map hf l]

/-- The heap code is an invariant of rooted isomorphism. -/
theorem heapCode_iso {x y : Equiv.Perm (Dart E) × Dart E} (h : RootedIso x y) (D : ℕ) :
    heapCode x.1 x.2 D = heapCode y.1 y.2 D := by
  obtain ⟨f, hf, hσ, hr⟩ := h
  unfold heapCode
  rw [← hr, heapList_iso hf hσ]
  exact (discCode_map f.injective _ []).symm

/-! ### Strictly increasing codes -/

/-- Lexicographic order on lists of naturals. -/
def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLt as bs)

theorem lexLt_irrefl : ∀ l : List ℕ, lexLt l l = false
  | [] => rfl
  | a :: l => by simp [lexLt, lexLt_irrefl l]

theorem lexLt_trans : ∀ (l₁ l₂ l₃ : List ℕ), lexLt l₁ l₂ = true → lexLt l₂ l₃ = true →
    lexLt l₁ l₃ = true
  | [], [], _, h, _ => by simp [lexLt] at h
  | [], _ :: _, [], _, h => by simp [lexLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLt_trans as bs cs h1 h2⟩

/-- Consecutive entries are in increasing lexicographic order. -/
def chainLt : List (List ℕ) → Bool
  | a :: b :: l => lexLt a b && chainLt (b :: l)
  | _ => true

theorem chainLt_pairwise :
    ∀ l : List (List ℕ), chainLt l = true → l.Pairwise (fun a b => lexLt a b = true)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    simp only [chainLt, Bool.and_eq_true] at h
    have ih := chainLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact lexLt_trans _ _ _ h.1 (List.rel_of_pairwise_cons ih hc)

theorem chainLt_nodup {l : List (List ℕ)} (h : chainLt l = true) : l.Nodup := by
  refine (chainLt_pairwise l h).imp ?_
  intro a b hab heq
  rw [heq, lexLt_irrefl] at hab
  exact Bool.false_ne_true hab

/-! ### The census -/

/-- The map of a census entry `(i, op, root)`. -/
noncomputable def censusMap (c : ℕ × ℕ × ℕ) : Equiv.Perm (Dart 7) := classOp c.2.1 (rep7 c.1)

/-- The root of a census entry. -/
def censusRoot (c : ℕ × ℕ × ℕ) : Dart 7 := dartOfCode seven_pos c.2.2

/-- The heap code of a census entry (7 levels, 127 positions). -/
noncomputable def censusCode (c : ℕ × ℕ × ℕ) : List ℕ := heapCode (censusMap c) (censusRoot c) 7

/-- The class maps, their duals and their mirror images are nonseparable planar maps. -/
noncomputable def classMapsOK : Bool :=
  (List.range 18).all fun i => (List.range 4).all fun op => isPlanarNonsepB (classOp op (rep7 i))

/-- The census has 408 entries, each on a checked class map, with increasing heap codes. -/
noncomputable def censusOK : Bool :=
  census7.length == 408 && census7.all (fun c => decide (c.1 < 18) && decide (c.2.1 < 4)) &&
    chainLt (census7.map censusCode)

theorem census_pns (hmaps : classMapsOK = true) {c : ℕ × ℕ × ℕ} (h1 : c.1 < 18)
    (h2 : c.2.1 < 4) : PlanarNonsep (censusMap c) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 hmaps c.1 (List.mem_range.2 h1)) c.2.1
    (List.mem_range.2 h2)
  exact this

/-- **Completeness of the census.** Given Tutte's count, every rooted nonseparable planar map
with 7 edges is isomorphic to a census entry. -/
theorem census7_complete (hcount : rootedPNSCount 7 = 408) (hmaps : classMapsOK = true)
    (hok : censusOK = true) (σ : Equiv.Perm (Dart 7)) (hσ : PlanarNonsep σ) (r : Dart 7) :
    ∃ c ∈ census7, RootedIso (σ, r) (censusMap c, censusRoot c) := by
  simp only [censusOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hlen, hbd⟩, hchain⟩ := hok
  have hnodup := chainLt_nodup hchain
  have hpns : ∀ c ∈ census7, PlanarNonsep (censusMap c) := by
    intro c hc
    have := List.all_eq_true.1 hbd c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact census_pns hmaps this.1 this.2
  let entry : Fin 408 → ℕ × ℕ × ℕ := fun i => census7[i.val]'(by rw [hlen]; exact i.isLt)
  have hmem : ∀ i, entry i ∈ census7 := fun i => List.getElem_mem _
  let g : Fin 408 → Quotient (rootedPNSSetoid 7) := fun i =>
    Quotient.mk (rootedPNSSetoid 7) ⟨(censusMap (entry i), censusRoot (entry i)),
      hpns _ (hmem i)⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hiso : RootedIso (censusMap (entry i), censusRoot (entry i))
        (censusMap (entry j), censusRoot (entry j)) := Quotient.exact hij
    have hcode : censusCode (entry i) = censusCode (entry j) := heapCode_iso hiso 7
    have hi : i.val < (census7.map censusCode).length := by
      rw [List.length_map, hlen]; exact i.isLt
    have hj : j.val < (census7.map censusCode).length := by
      rw [List.length_map, hlen]; exact j.isLt
    have := (hnodup.getElem_inj_iff (hi := hi) (hj := hj)).1 (by
      rw [List.getElem_map, List.getElem_map]; exact hcode)
    exact Fin.ext this
  have hcard : Nat.card (Quotient (rootedPNSSetoid 7)) ≠ 0 := by
    rw [show Nat.card (Quotient (rootedPNSSetoid 7)) = 408 from hcount]; norm_num
  have := Nat.finite_of_card_ne_zero hcard
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [show Nat.card (Quotient (rootedPNSSetoid 7)) = 408 from hcount]; simp)
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (rootedPNSSetoid 7) ⟨(σ, r), hσ⟩)
  have hiso : RootedIso (censusMap (entry i), censusRoot (entry i)) (σ, r) := Quotient.exact hi
  exact ⟨entry i, hmem i, RootedIso.symm hiso⟩

end Sweep
end KnotVolume
