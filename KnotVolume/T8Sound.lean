/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.HeadlineSpec

import KnotVolume.Tactics

/-!
# Soundness and 717-part assembly for the `t = 8` terminal placement expansion

Bridges `PartRawOK` (from `KnotVolume.T8Core`) to the headline `prop_t8_terminal_reduction`
statement:
- `partRawOK_sound`: proves every admissible `TaitDatum 8` matching a checked survivor part and
  critical cell is eliminated by the nerve bound (`46 - D`), eliminated by Adams's BCB bound, or
  lies in the part's finite residual key set `ks` (with even-`τ` entries proved to have
  `linkComponentCount X ≠ 1` via `odd_tau_iff_linkComponentCount_eq_one`, and odd-`τ` entries
  certified in the part's exact `Odd τ` subset);
- `t8_terminal_of_entries`: assembles the disjoint union over all 717 entries of
  `Sweep.survivorParts8` into `R_all` (`card = 417,798`) and `R_knot` (`card = 173,628`),
  witnessing every element of `R_all` by a concrete `TaitDatum 8` with `r ∈ R_knot ↔ Odd X.tau`.
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

private theorem bcbU_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : bcbU l₁ = bcbU l₂ := by
  unfold bcbU
  rw [(h.map wUp).sum_eq, foldr_max_perm h]

private theorem closeKeyAux_sound {tN fl acts t k} :
    ∀ (steps j q p : ℕ),
      q = k / 64 ^ j → p = 64 ^ j →
      closeKeyAux tN fl acts t k steps j q p = true →
      ∀ j', j ≤ j' → j' < j + steps →
        closeKeyStep tN fl acts t k j' (k / 64 ^ j' % 64) (64 ^ j') = true
  | 0, _, _, _, _, _, _, j', hj1, hj2 => by omega
  | steps + 1, j, q, p, hq, hp, h, j', hj1, hj2 => by
    simp only [closeKeyAux, cbvNat_eq, Bool.and_eq_true] at h
    rcases h with ⟨hstep, hrest⟩
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
    · simpa [hq, hp] using hstep
    · have hq' : q / 64 = k / 64 ^ (j + 1) := by
        rw [hq, pow_succ, Nat.div_div_eq_div_mul]
      have hp' : p * 64 = 64 ^ (j + 1) := by
        rw [hp, pow_succ]
      exact closeKeyAux_sound steps (j + 1) (q / 64) (p * 64) hq' hp' hrest j'
        (by omega) (by omega)

/-- Build the finite residual tuple set of one part `p = (i, lab, ones, g)` from key list `ks`. -/
def partAllSet (p : ℕ × ℕ × ℕ × ℕ) (ks : List ℕ) : Finset (ℕ × ℕ × ℕ × List ℕ) :=
  (ks.map fun k => (p.1, p.2.1, p.2.2.1, rowOfKey k)).toFinset

/-- Build the finite odd-`τ` knot residual tuple set of one part `p` from key list `ks`. -/
noncomputable def partKnotSet (p : ℕ × ℕ × ℕ × ℕ) (ks : List ℕ) : Finset (ℕ × ℕ × ℕ × List ℕ) :=
  let acts := activeLists (treeLists (rep8 p.1)) (bitsOf8 p.2.1)
  ((ks.filter (keyOddTau (parityTree acts))).map
    fun k => (p.1, p.2.1, p.2.2.1, rowOfKey k)).toFinset

theorem partKnotSet_subset (p : ℕ × ℕ × ℕ × ℕ) (ks : List ℕ) :
    partKnotSet p ks ⊆ partAllSet p ks := by
  intro r hr
  simp only [partKnotSet, partAllSet, List.mem_toFinset, List.mem_map, List.mem_filter] at hr ⊢
  obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hr
  exact ⟨k, hk, rfl⟩

theorem partAllSet_card {p : ℕ × ℕ × ℕ × ℕ} {ks : List ℕ} {nAll nKnot : ℕ}
    (h : PartRawOK p ks nAll nKnot) :
    (partAllSet p ks).card = nAll := by
  obtain ⟨_, _, _, hvalid, hlen, _, _, _⟩ := h
  obtain ⟨hnd, hall⟩ := keysValid_sound hvalid
  have hmap_nd : (ks.map fun k => (p.1, p.2.1, p.2.2.1, rowOfKey k)).Nodup := by
    refine hnd.map_on fun k₁ hk₁ k₂ hk₂ heq => ?_
    simp only [Prod.mk.injEq] at heq
    have hlt1 := (keyRowValid_sound (bitsOf8_length p.2.2.1) (hall k₁ hk₁)).1
    have hlt2 := (keyRowValid_sound (bitsOf8_length p.2.2.1) (hall k₂ hk₂)).1
    exact rowOfKey_injOn hlt1 hlt2 heq.2.2.2
  rw [partAllSet, List.toFinset_card_of_nodup hmap_nd, List.length_map, hlen]

theorem partKnotSet_card {p : ℕ × ℕ × ℕ × ℕ} {ks : List ℕ} {nAll nKnot : ℕ}
    (h : PartRawOK p ks nAll nKnot) :
    (partKnotSet p ks).card = nKnot := by
  obtain ⟨_, _, _, hvalid, _, hodd, _, _⟩ := h
  obtain ⟨hnd, hall⟩ := keysValid_sound hvalid
  set acts := activeLists (treeLists (rep8 p.1)) (bitsOf8 p.2.1)
  have hfnd : (ks.filter (keyOddTau (parityTree acts))).Nodup := hnd.filter _
  have hmap_nd : ((ks.filter (keyOddTau (parityTree acts))).map
      fun k => (p.1, p.2.1, p.2.2.1, rowOfKey k)).Nodup := by
    refine hfnd.map_on fun k₁ hk₁ k₂ hk₂ heq => ?_
    simp only [Prod.mk.injEq] at heq
    have hlt1 := (keyRowValid_sound (bitsOf8_length p.2.2.1)
      (hall k₁ (List.mem_filter.1 hk₁).1)).1
    have hlt2 := (keyRowValid_sound (bitsOf8_length p.2.2.1)
      (hall k₂ (List.mem_filter.1 hk₂).1)).1
    exact rowOfKey_injOn hlt1 hlt2 heq.2.2.2
  rw [partKnotSet, List.toFinset_card_of_nodup hmap_nd, List.length_map,
    ← countOddKeys_eq_filter_length, hodd]

theorem partAllSet_witness {p : ℕ × ℕ × ℕ × ℕ} {ks : List ℕ} {nAll nKnot : ℕ}
    (h : PartRawOK p ks nAll nKnot) {r : ℕ × ℕ × ℕ × List ℕ} (hr : r ∈ partAllSet p ks) :
    r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ r.2.2.1 = p.2.2.1 ∧
    r.2.2.2.length = 8 ∧
    ∃ X : TaitDatum 8, MatchesRepTable8 r.1 X.σ ∧
      r.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
      r.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
      List.ofFn X.size = r.2.2.2 ∧
      (∀ e, 1 ≤ X.size e) ∧ 17 ≤ X.crossings ∧
      (r ∈ partKnotSet p ks ↔ Odd X.tau) := by
  obtain ⟨hi, hlab, hones, hvalid, _, _, _, _⟩ := h
  obtain ⟨_, hall⟩ := keysValid_sound hvalid
  simp only [partAllSet, List.mem_toFinset, List.mem_map] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  obtain ⟨hlt, hpos, hsum, h1s⟩ := keyRowValid_sound (bitsOf8_length p.2.2.1) (hall k hk)
  refine ⟨rfl, rfl, rfl, rowOfKey_length k, ?_⟩
  let X : TaitDatum 8 := ⟨rep8 p.1, labOf (bitsOf8 p.2.1), rowFun (rowOfKey k)⟩
  have hof : List.ofFn X.size = rowOfKey k := list_ofFn_rowFun (rowOfKey_length k)
  have hlab_eq : p.2.1 = ∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0 := by
    have h1 := boolMask_bitsOf8 hlab
    have h2 : bitsOf8 p.2.1 = List.ofFn (fun e : Fin 8 => decide (X.lab e = .bundle)) := by
      apply List.ext_getElem (by simp [bitsOf8])
      intro j hj1 hj2
      have hj : j < 8 := by simpa [bitsOf8] using hj1
      rw [List.getElem_ofFn]
      refine (bit_eq_getElem hj1).symm.trans ?_
      show bit (bitsOf8 p.2.1) (⟨j, hj⟩ : Fin 8).val = decide (labOf (bitsOf8 p.2.1) ⟨j, hj⟩ = .bundle)
      unfold labOf
      cases bit (bitsOf8 p.2.1) j <;> simp
    rw [← h1, h2, boolMask_ofFn]
    refine Finset.sum_congr rfl fun e _ => by simp
  have hones_eq : p.2.2.1 = ∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0 := by
    have h1 := boolMask_bitsOf8 hones
    have h2 : bitsOf8 p.2.2.1 = List.ofFn (fun e : Fin 8 => decide (X.size e = 1)) := by
      apply List.ext_getElem (by simp [bitsOf8])
      intro j hj1 hj2
      have hj : j < 8 := by simpa [bitsOf8] using hj1
      rw [List.getElem_ofFn, ← bit_eq_getElem hj1]
      exact (h1s ⟨j, hj⟩).symm
    rw [← h1, h2, boolMask_ofFn]
    refine Finset.sum_congr rfl fun e _ => by simp
  have hcross : 17 ≤ X.crossings := by
    show 17 ≤ ∑ e : Fin 8, X.size e
    rw [← List.sum_ofFn, hof]
    exact hsum
  have htau_eq : X.tau = tauFast (activeLists (treeLists (rep8 p.1)) (bitsOf8 p.2.1)) (rowOfKey k) := by
    show weightedTauNat (mapTrees (rep8 p.1)) (labOf (bitsOf8 p.2.1)) (rowFun (rowOfKey k)) = _
    rw [weightedTau_eq, ← tauFast_eq_tauL_row (rep8 p.1) (bitsOf8_length p.2.1) (rowOfKey_length k)]
  refine ⟨X, matchesRepTable8_rep8 hi, hlab_eq, hones_eq, hof, hpos, hcross, ?_⟩
  simp only [partKnotSet, List.mem_toFinset, List.mem_map, List.mem_filter, Prod.mk.injEq,
    true_and]
  rw [htau_eq, ← keyOddTau_iff]
  constructor
  · rintro ⟨k', ⟨hk', hodd'⟩, heq⟩
    have hlt' := (keyRowValid_sound (bitsOf8_length p.2.2.1) (hall k' hk')).1
    have := rowOfKey_injOn hlt' hlt heq
    subst this
    exact hodd'
  · intro hodd
    exact ⟨k, ⟨hk, hodd⟩, rfl⟩

/-- Soundness of one verified survivor part: every admissible `TaitDatum 8` matching `p` and a
listed critical cell is nerve-eliminated, Adams-eliminated, or lands in `partAllSet p ks`
(and either is an even-`τ` multi-component link or lands in `partKnotSet p ks`). -/
theorem partRawOK_sound {p : ℕ × ℕ × ℕ × ℕ} {ks : List ℕ} {nAll nKnot : ℕ}
    (h : PartRawOK p ks nAll nKnot)
    (X : TaitDatum 8) (hσ : MatchesRepTable8 p.1 X.σ)
    (_hpos : ∀ e, 1 ≤ X.size e) (_h1 : ∀ e, X.size e = 1 → X.lab e = .bundle)
    (_htr : twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
    (_hcross : 17 ≤ X.crossings)
    (a₀ : Fin 8 → ℕ)
    (hcrit : IsCriticalCell 17 (Finset.univ.filter fun e => X.size e = 1) a₀)
    (hle : ∀ e, a₀ e ≤ X.size e)
    (hmod : ∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e))
    (hlab_m : p.2.1 = ∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0)
    (hones_m : p.2.2.1 = ∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0)
    (cell : List ℕ) (hcell : cell ∈ survivorCellGroups8.getD p.2.2.2 [])
    (hperm : (cell ++ List.replicate (Finset.univ.filter fun e => X.size e = 1).card 1).Perm
      (List.ofFn a₀)) :
    (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
      ∃ vStar : NerveEdgeId 8,
        let uv := nerveEdgeEndpoints X.σ diag vStar
        let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
        (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
        nerveThreshold 8 D < X.tau) ∨
    bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
    ((p.1, p.2.1, p.2.2.1, List.ofFn X.size) ∈ partAllSet p ks ∧
      ((X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
        (p.1, p.2.1, p.2.2.1, List.ofFn X.size) ∈ partKnotSet p ks)) := by
  obtain ⟨hi, hlab_lt, hones_lt, hvalid, _, _, hplace, hclose⟩ := h
  have hchk := checks8
  have hσeq : X.σ = rep8 p.1 := (matchesRepTable8_iff_eq_rep8 hi X.σ).1 hσ
  have hplanarX : PlanarNonsep X.σ := by
    rw [hσeq]
    exact census8_pns hchk.maps (c := (p.1, 0, 0)) hi (by simp)
  set sl := bitsOf8 p.2.1
  set ol := bitsOf8 p.2.2.1
  have hsl_len : sl.length = 8 := bitsOf8_length p.2.1
  have hol_len : ol.length = 8 := bitsOf8_length p.2.2.1
  have hsl_eq : sl = labList X.lab := by
    have hmask : boolMask (labList X.lab) = p.2.1 := by
      rw [labList, boolMask_ofFn, hlab_m]
      refine Finset.sum_congr rfl fun e _ => by simp
    show bitsOf8 p.2.1 = labList X.lab
    rw [← hmask]
    exact bitsOf8_eq_of_boolMask (by simp [labList])
  have hol_eq : ol = List.ofFn (fun e : Fin 8 => decide (X.size e = 1)) := by
    have hmask : boolMask (List.ofFn (fun e : Fin 8 => decide (X.size e = 1))) = p.2.2.1 := by
      rw [boolMask_ofFn, hones_m]
      refine Finset.sum_congr rfl fun e _ => by simp
    show bitsOf8 p.2.2.1 = List.ofFn (fun e : Fin 8 => decide (X.size e = 1))
    rw [← hmask]
    exact bitsOf8_eq_of_boolMask (by simp)
  have hbitsl : ∀ e : Fin 8, bit sl e.val = decide (X.lab e = .bundle) := by
    intro e; rw [hsl_eq, labList, bit_ofFn]
  have hbit : ∀ e : Fin 8, bit ol e.val = decide (X.size e = 1) := by
    intro e; rw [hol_eq, bit_ofFn]
  have hlabX : labOf sl = X.lab := by rw [hsl_eq, labOf_labList]
  set S₁ : Finset (Fin 8) := Finset.univ.filter fun e => X.size e = 1
  have hS1_eq : setOf 8 ol = S₁ := by
    ext e; simp [mem_setOf, S₁, hbit e]
  set n := (oneEdges (E := 8) ol).length with hn
  have hn_eq : n = S₁.card := by
    rw [← hS1_eq, setOf, card_univ_filter]; rfl
  have ha₀1 : ∀ e, bit ol e.val = true → a₀ e = 1 := by
    intro e he
    exact hcrit.1.1 e (by rw [← hS1_eq, mem_setOf]; exact he)
  have hones_map : (oneEdges (E := 8) ol).map a₀ = List.replicate n 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hn], fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ha₀1 e (by simpa [oneEdges] using he)
  have hperm_edges : (freeEdges (E := 8) ol ++ oneEdges ol).Perm (List.finRange 8) := by
    unfold freeEdges oneEdges
    have := List.filter_append_perm (fun e : Fin 8 => !bit ol e.val) (List.finRange 8)
    simpa only [Bool.not_not] using this
  have hfree_perm : ((freeEdges (E := 8) ol).map a₀).Perm cell := by
    have h1 : ((freeEdges (E := 8) ol).map a₀ ++ List.replicate n 1).Perm (List.ofFn a₀) := by
      rw [← hones_map, ← List.map_append, List.ofFn_eq_map]
      exact hperm_edges.map a₀
    have h2 : (cell ++ List.replicate n 1).Perm (List.ofFn a₀) := by
      rwa [hn_eq]
    exact (List.perm_append_right_iff (List.replicate n 1)).1 (h1.trans h2.symm)
  set D := nerveBest (rep8 p.1) sl ol
  set acts := activeLists (treeLists (rep8 p.1)) sl
  let P : (Fin 8 → ℕ) → Prop := fun b =>
    rowDecided nerveTable8 bcbFloor8 X.σ sl D (List.ofFn b) = true ∨
      ∃ k ∈ ks, rowOfKey k = List.ofFn b
  have hP0 : P a₀ := by
    have hcell_ok := List.all_eq_true.1 hplace cell hcell
    unfold placeCellOKK at hcell_ok
    cases hT : cellTarget (nerveCutoff nerveTable8 D) bcbFloor8
        (cell ++ List.replicate n 1) with
    | none => rw [hT] at hcell_ok; simp at hcell_ok
    | some T =>
      rw [hT] at hcell_ok
      simp only [cbvNat_eq, rowsOKK] at hcell_ok
      have hmem_a₀ : List.ofFn a₀ ∈ rowsOf 8 ol cell :=
        mem_rowsOf ol cell a₀ ha₀1 hfree_perm
      have hrow := List.all_eq_true.1 hcell_ok (List.ofFn a₀) hmem_a₀
      rw [Bool.or_eq_true] at hrow
      rcases hrow with hleft | hdec
      · right
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hleft
        refine ⟨rowKey (List.ofFn a₀), keyTree_mem hleft.2, ?_⟩
        exact rowOfKey_rowKey (by simp) hleft.1
      · left
        simp only [decide_eq_true_eq] at hdec
        have hdecT : decideBound nerveTable8 bcbFloor8 D (cell ++ List.replicate n 1) T = true :=
          cellTarget_sound hT
        have hU : bcbU (cell ++ List.replicate n 1) = bcbU (List.ofFn a₀) :=
          bcbU_perm (hn_eq ▸ hperm)
        rw [decideBound_congr hU] at hdecT
        unfold rowDecided
        rw [rowFun_ofFn, hσeq, ← tauFast_eq_tauL (rep8 p.1) hsl_len a₀]
        exact decideBound_mono hdec hdecT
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
    rcases hb with hdec | ⟨k, hk, hkeq⟩
    · exact Or.inl (rowDecided_mono hle' h5' hdec)
    · have hcl_k := List.all_eq_true.1 hclose k hk
      have hstep_e := closeKeyAux_sound 8 0 k 1 (by simp) (by simp) hcl_k e.val
        (Nat.zero_le _) e.isLt
      have hbe : k / 64 ^ e.val % 64 = b e := by
        have h1 := rowOfKey_getD k e.val e.isLt
        rw [hkeq, getD_ofFn] at h1
        exact h1.symm
      unfold closeKeyStep at hstep_e
      rw [hbe, decide_eq_false (by omega : ¬ b e < 5), Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true] at hstep_e
      rcases hstep_e with ⟨h63, hmem | hdec⟩
      · right
        refine ⟨k + 64 ^ e.val, keyTree_mem hmem, ?_⟩
        rw [rowOfKey_add_pow64 e.isLt (by omega), hkeq, bumpAt_ofFn]
      · left
        have hdec' := decideBoundFast_sound hdec
        have hbump_eq : bumpAt (rowOfKey k) e.val = List.ofFn (Function.update b e (b e + 1)) := by
          rw [hkeq, bumpAt_ofFn]
        rw [hbump_eq] at hdec'
        unfold rowDecided
        rw [rowFun_ofFn, hσeq, ← tauFast_eq_tauL (rep8 p.1) hsl_len _]
        exact hdec'
  have hPa : P X.size := walk_up P a₀ hP0 hstep X.size hmod
  rcases hPa with hrow | ⟨k, hk, hkeq⟩
  · have hnt : ∀ q ∈ nerveTable8, nerveThreshold 8 q.1 = q.2 := fun q hq => nerveTable8_sound hq
    have hnt0 : ∀ q ∈ nerveTable8, 0 < q.1 := by decide
    unfold rowDecided at hrow
    rw [rowFun_ofFn, ← weightedTau_eq, hlabX] at hrow
    have hD_X : D = nerveBest X.σ sl ol := by rw [hσeq]
    rw [hD_X] at hrow
    rcases decided_of_bound8 hnt hnt0 hchk.floors X sl ol hbit hbitsl X.size (List.Perm.refl _)
        rfl le_rfl le_rfl hrow with hN | hB
    · obtain ⟨diag, hdiag, uv, huv, _, _, _, h4⟩ := hN
      obtain ⟨vStar, hvStar⟩ := exists_nerveEdgeId_of_mem_nerveEdges X.σ diag huv
      have hcard := hemisphereEdges_card (by omega) X.σ hplanarX diag vStar
      refine Or.inl ⟨diag, hdiag, vStar, hcard, ?_⟩
      rw [hvStar]
      exact h4
    · exact Or.inr (Or.inl hB)
  · right; right
    have hall_mem : (p.1, p.2.1, p.2.2.1, List.ofFn X.size) ∈ partAllSet p ks := by
      simp only [partAllSet, List.mem_toFinset, List.mem_map]
      exact ⟨k, hk, by rw [hkeq]⟩
    refine ⟨hall_mem, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one X.tau with heven | hodd
    · left
      refine ⟨heven, fun hcomp => ?_⟩
      have h1 := (odd_tau_iff_linkComponentCount_eq_one (by omega) X hplanarX).2 hcomp
      rw [Nat.odd_iff] at h1
      omega
    · right
      have hodd_tau : Odd X.tau := Nat.odd_iff.2 hodd
      have htau_fast : tauFast acts (rowOfKey k) = X.tau := by
        rw [hkeq, tauFast_eq_tauL (rep8 p.1) hsl_len X.size, ← hσeq, ← weightedTau_eq, hlabX]
        rfl
      have hkey_odd : keyOddTau (parityTree acts) k = true :=
        (keyOddTau_iff acts k).2 (htau_fast.symm ▸ hodd_tau)
      simp only [partKnotSet, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨k, ⟨hk, hkey_odd⟩, by rw [hkeq]⟩

/-! ### Full 717-part disjoint-union assembly -/

private theorem biUnion_card_of_disjoint_triples
    (entries : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ))
    (f : ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) → Finset (ℕ × ℕ × ℕ × List ℕ))
    (c : ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) → ℕ)
    (hnd : (entries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1)).Nodup)
    (htag : ∀ e ∈ entries, ∀ r ∈ f e, (r.1, r.2.1, r.2.2.1) = (e.1.1, e.1.2.1, e.1.2.2.1))
    (hcard : ∀ e ∈ entries, (f e).card = c e) :
    (entries.toFinset.biUnion f).card = (entries.map c).sum := by
  have hent_nd : entries.Nodup := List.Nodup.of_map _ hnd
  rw [Finset.card_biUnion]
  · rw [List.sum_toFinset _ hent_nd]
    exact congrArg List.sum (List.map_congr_left hcard)
  · intro e₁ he₁ e₂ he₂ hne
    show Disjoint (f e₁) (f e₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have ht1 := htag e₁ (List.mem_toFinset.1 he₁) r hr₁
    have ht2 := htag e₂ (List.mem_toFinset.1 he₂) r hr₂
    have heq_t : (e₁.1.1, e₁.1.2.1, e₁.1.2.2.1) = (e₂.1.1, e₂.1.2.1, e₂.1.2.2.1) :=
      ht1.symm.trans ht2
    have hmem1 := List.mem_toFinset.1 he₁
    have hmem2 := List.mem_toFinset.1 he₂
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem2
    have hmap_eq : (entries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1))[i]'(by simp [hi]) =
        (entries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1))[j]'(by simp [hj]) := by
      simp [heq_t]
    have hij : i = j := (hnd.getElem_inj_iff (hi := by simp [hi]) (hj := by simp [hj])).1 hmap_eq
    subst hij
    exact hne rfl

/-- Assemble `prop_t8_terminal_reduction` from the complete verified 717-part entry list
(in any order covering `survivorParts8` with distinct `(i, lab, ones)` triples). -/
theorem t8_terminal_of_entries
    (entries : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ))
    (hsub : ∀ e ∈ entries, e.1 ∈ survivorParts8)
    (hsup : ∀ p ∈ survivorParts8, p ∈ entries.map Prod.fst)
    (hnd_e : (entries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1)).Nodup)
    (hsumAll : (entries.map fun e => e.2.2.1).sum = 417798)
    (hsumKnot : (entries.map fun e => e.2.2.2).sum = 173628)
    (hall : ∀ e ∈ entries, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2) :
    ∃ R_all R_knot : Finset (ℕ × ℕ × ℕ × List ℕ),
      R_all.card = 417798 ∧ R_knot.card = 173628 ∧ R_knot ⊆ R_all ∧
      (∀ r ∈ R_all, ∃ g, (r.1, r.2.1, r.2.2.1, g) ∈ survivorParts8 ∧
        r.2.2.2.length = 8 ∧
        ∃ X : TaitDatum 8, MatchesRepTable8 r.1 X.σ ∧
          r.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          r.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          List.ofFn X.size = r.2.2.2 ∧
          (∀ e, 1 ≤ X.size e) ∧ 17 ≤ X.crossings ∧
          (r ∈ R_knot ↔ Odd X.tau)) ∧
      (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
        (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
        17 ≤ X.crossings →
        ∀ a₀ : Fin 8 → ℕ,
          let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
          IsCriticalCell 17 S₁ a₀ → (∀ e, a₀ e ≤ X.size e) →
          (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
          ∀ p ∈ survivorParts8,
            p.1 = i →
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) →
            p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
            ∀ cell ∈ survivorCellGroups8.getD p.2.2.2 [],
              (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) →
              (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
                ∃ vStar : NerveEdgeId 8,
                  let uv := nerveEdgeEndpoints X.σ diag vStar
                  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
                  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
                  nerveThreshold 8 D < X.tau) ∨
              bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
              ((i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_all ∧
                ((X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
                  (i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_knot))) := by
  let R_all : Finset (ℕ × ℕ × ℕ × List ℕ) :=
    entries.toFinset.biUnion fun e => partAllSet e.1 e.2.1
  let R_knot : Finset (ℕ × ℕ × ℕ × List ℕ) :=
    entries.toFinset.biUnion fun e => partKnotSet e.1 e.2.1
  have htagAll : ∀ e ∈ entries, ∀ r ∈ partAllSet e.1 e.2.1,
      (r.1, r.2.1, r.2.2.1) = (e.1.1, e.1.2.1, e.1.2.2.1) := by
    intro e _ r hr
    simp only [partAllSet, List.mem_toFinset, List.mem_map] at hr
    obtain ⟨k, _, rfl⟩ := hr
    rfl
  have htagKnot : ∀ e ∈ entries, ∀ r ∈ partKnotSet e.1 e.2.1,
      (r.1, r.2.1, r.2.2.1) = (e.1.1, e.1.2.1, e.1.2.2.1) := fun e he r hr =>
    htagAll e he r (partKnotSet_subset e.1 e.2.1 hr)
  refine ⟨R_all, R_knot, ?_, ?_, ?_, ?_, ?_⟩
  · rw [biUnion_card_of_disjoint_triples entries (fun e => partAllSet e.1 e.2.1)
        (fun e => e.2.2.1) hnd_e htagAll (fun e he => partAllSet_card (hall e he)), hsumAll]
  · rw [biUnion_card_of_disjoint_triples entries (fun e => partKnotSet e.1 e.2.1)
        (fun e => e.2.2.2) hnd_e htagKnot (fun e he => partKnotSet_card (hall e he)), hsumKnot]
  · intro r hr
    rw [Finset.mem_biUnion] at hr ⊢
    obtain ⟨e, he, hre⟩ := hr
    exact ⟨e, he, partKnotSet_subset e.1 e.2.1 hre⟩
  · intro r hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨e, he_fin, hre⟩ := hr
    have he := List.mem_toFinset.1 he_fin
    obtain ⟨hr1, hr2, hr3, hlen, X, hσX, hlabX, honesX, hszX, hposX, hcrossX, hiff⟩ :=
      partAllSet_witness (hall e he) hre
    have hp_mem : e.1 ∈ survivorParts8 := hsub e he
    refine ⟨e.1.2.2.2, ?_, hlen, X, hσX, hlabX, honesX, hszX, hposX, hcrossX, ?_⟩
    · rw [hr1, hr2, hr3]
      exact hp_mem
    · rw [← hiff]
      constructor
      · intro hrk
        rw [Finset.mem_biUnion] at hrk
        obtain ⟨e', he'_fin, hre'⟩ := hrk
        have he' := List.mem_toFinset.1 he'_fin
        have ht1 := htagAll e he r hre
        have ht2 := htagKnot e' he' r hre'
        have heq_t : (e.1.1, e.1.2.1, e.1.2.2.1) = (e'.1.1, e'.1.2.1, e'.1.2.2.1) :=
          ht1.symm.trans ht2
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
        have hmap_eq : (entries.map fun x => (x.1.1, x.1.2.1, x.1.2.2.1))[i]'(by simp [hi]) =
            (entries.map fun x => (x.1.1, x.1.2.1, x.1.2.2.1))[j]'(by simp [hj]) := by
          simp [heq_t]
        have hij : i = j :=
          (hnd_e.getElem_inj_iff (hi := by simp [hi]) (hj := by simp [hj])).1 hmap_eq
        subst hij
        exact hre'
      · intro hrk
        exact Finset.mem_biUnion.2 ⟨e, he_fin, hrk⟩
  · intro i hi X hσ hpos h1 htr hcross a₀ S₁ hcrit hle hmod p hp hp1 hp2 hp3 cell hcell hperm
    have hp_map : p ∈ entries.map Prod.fst := hsup p hp
    obtain ⟨e, he, hep⟩ := List.mem_map.1 hp_map
    have hraw := hall e he
    rw [hep] at hraw
    have hσp : MatchesRepTable8 p.1 X.σ := hp1.symm ▸ hσ
    rcases partRawOK_sound hraw X hσp hpos h1 htr hcross a₀ hcrit hle hmod hp2 hp3 cell hcell
        hperm with hN | hB | ⟨hmemA, hpar⟩
    · exact Or.inl hN
    · exact Or.inr (Or.inl hB)
    · right; right
      rw [hp1] at hmemA hpar
      refine ⟨Finset.mem_biUnion.2 ⟨e, List.mem_toFinset.2 he, hep ▸ hmemA⟩, ?_⟩
      rcases hpar with hev | hmemK
      · exact Or.inl hev
      · exact Or.inr (Finset.mem_biUnion.2 ⟨e, List.mem_toFinset.2 he, hep ▸ hmemK⟩)

end Sweep
end KnotVolume
