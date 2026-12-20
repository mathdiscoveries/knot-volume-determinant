/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteCheck7
public import KnotVolume.TutteCheck8A
public import KnotVolume.TutteCheck8B
public import KnotVolume.TutteCheck8C
public import KnotVolume.TutteCheck8D
public import KnotVolume.Sweep8Census0
public import KnotVolume.Sweep8Census1
public import KnotVolume.Sweep8Census2
public import KnotVolume.Sweep8Census3

import KnotVolume.Tactics

/-!
# Unconditional Pure-Kernel Proofs of Tutte's Counts `R(7) = 408` and `R(8) = 1938`

Combines:
* deletion–contraction completeness (`census7_surjective` and `census8_surjective`), and
* heap-code strict monotonicity / injectivity (`classMapsOK`/`censusOK` for `E = 7`, and
  `Sweep8Census0`–`Sweep8Census3` for `E = 8`),
to prove `rootedPNSCount_seven : Sweep.rootedPNSCount 7 = 408` and
`rootedPNSCount_eight : Sweep.rootedPNSCount 8 = 1938` unconditionally in pure-kernel Lean 4
(`0 sorry`, `0 native_decide`, standard axioms only).
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Sweep

theorem rep8Tables_valid :
    (List.range 62).all (fun i => tableValid eight_pos (rep8Tables.getD i [])) = true := by
  decide +kernel

theorem census8_bounds :
    census8.all (fun c => decide (c.1 < 62) && decide (c.2.1 < 4) && decide (c.2.2 < 16)) = true := by
  decide +kernel

theorem tableRepresents_rep8 {i : ℕ} (hi : i < 62) :
    TableRepresents (rep8Tables.getD i []) (rep8 i) := by
  have hv : tableValid eight_pos (rep8Tables.getD i []) = true :=
    List.all_eq_true.1 rep8Tables_valid i (List.mem_range.2 hi)
  have hok := tableValid_ok hv
  have hrep : rep8 i = permOfTable eight_pos (rep8Tables.getD i []) hok := by
    unfold rep8; exact dif_pos hok
  rw [hrep]
  exact tableRepresents_permOfTable hv

/-- Extract the underlying `census8Map` for any entry of `census8Tables`. -/
noncomputable def census8TablesPerm (p : List ℕ × ℕ) (hp : p ∈ census8Tables) :
    Equiv.Perm (Dart 8) :=
  census8Map (Classical.choose (List.mem_map.1 hp))

theorem census8TablesPerm_rep (p : List ℕ × ℕ) (hp : p ∈ census8Tables) :
    TableRepresents p.1 (census8TablesPerm p hp) ∧ p.2 < 2 * 8 := by
  have hsp := Classical.choose_spec (List.mem_map.1 hp)
  set c := Classical.choose (List.mem_map.1 hp)
  have hbd := List.all_eq_true.1 census8_bounds c hsp.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hrep_c : TableRepresents (tableClassOp c.2.1 (rep8Tables.getD c.1 [])) (census8Map c) :=
    tableRepresents_tableClassOp eight_pos c.2.1 (tableRepresents_rep8 hbd.1.1)
  have hp1 : p.1 = tableClassOp c.2.1 (rep8Tables.getD c.1 []) := (congrArg Prod.fst hsp.2).symm
  have hp2 : p.2 = c.2.2 := (congrArg Prod.snd hsp.2).symm
  rw [hp1, hp2]
  exact ⟨hrep_c, hbd.2⟩

theorem checkStep78_ok : checkStep 7 census7Tables census8Tables tutteWit7 = true := by
  have hlen : census7Tables.length = tutteWit7.length := by decide +kernel
  have hlen408 : census7Tables.length = 408 := by decide +kernel
  refine checkStep_of_slices hlen fun i hi => ?_
  rw [hlen408] at hi
  by_cases h1 : i < 102
  · exact ⟨0, 102, by omega, h1, checkStep78_slice0⟩
  · by_cases h2 : i < 204
    · exact ⟨102, 204, by omega, h2, checkStep78_slice1⟩
    · by_cases h3 : i < 306
      · exact ⟨204, 306, by omega, h3, checkStep78_slice2⟩
      · exact ⟨306, 408, by omega, hi, checkStep78_slice3⟩

theorem level8_complete (σ : Equiv.Perm (Dart 8)) (hσ : PlanarNonsep σ) (r : Dart 8) :
    ∃ p, ∃ hp : p ∈ census8Tables,
      RootedIso (σ, r) (census8TablesPerm p hp, dartOfCode eight_pos p.2) :=
  level_complete_step (E := 7) (by decide)
    census7TablesPerm_rep census8TablesPerm_rep
    level7_complete checkStep78_ok σ hσ r

/-- **Unconditional surjectivity of `census8`**: every rooted nonseparable planar map on 8 edges
is `RootedIso` to an entry of `census8`. -/
theorem census8_surjective (σ : Equiv.Perm (Dart 8)) (hσ : PlanarNonsep σ) (r : Dart 8) :
    ∃ c ∈ census8, RootedIso (σ, r) (census8Map c, census8Root c) := by
  obtain ⟨p, hp, hiso⟩ := level8_complete σ hσ r
  have hsp := Classical.choose_spec (List.mem_map.1 hp)
  set c := Classical.choose (List.mem_map.1 hp)
  have hp2 : p.2 = c.2.2 := (congrArg Prod.snd hsp.2).symm
  refine ⟨c, hsp.1, ?_⟩
  change RootedIso (σ, r) (census8Map c, dartOfCode eight_pos p.2) at hiso
  rw [hp2] at hiso
  exact hiso

/-! ### Unconditional cardinality theorems `R(7) = 408` and `R(8) = 1938` -/

private theorem tutte_classMaps7OK : classMapsOK = true := by decide +kernel
private theorem tutte_census7OK : censusOK = true := by decide +kernel

private theorem tutte_classMaps8OK : classMaps8OK = true :=
  classMaps8OK_of_slices checks8_maps_0 checks8_maps_1

private theorem tutte_census8_meta :
    (census8.length == 1938 && census8.all (fun c => decide (c.1 < 62) && decide (c.2.1 < 4))) =
      true := by
  decide +kernel

private theorem tutte_census8_chain : chainLt (census8.map census8Code) = true := by
  have hlen : (census8.map census8Code).length = 1938 := by
    rw [List.length_map]
    have := tutte_census8_meta
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have s0 := (census8SliceOK_eq 0 243).symm.trans checks8_census_0
  have s1 := (census8SliceOK_eq 242 485).symm.trans checks8_census_1
  have s2 := (census8SliceOK_eq 484 727).symm.trans checks8_census_2
  have s3 := (census8SliceOK_eq 726 969).symm.trans checks8_census_3
  have s4 := (census8SliceOK_eq 968 1211).symm.trans checks8_census_4
  have s5 := (census8SliceOK_eq 1210 1453).symm.trans checks8_census_5
  have s6 := (census8SliceOK_eq 1452 1695).symm.trans checks8_census_6
  have s7 := (census8SliceOK_eq 1694 1938).symm.trans checks8_census_7
  have h01 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) s0 s1
  have h02 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h01 s2
  have h03 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h02 s3
  have h04 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h03 s4
  have h05 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h04 s5
  have h06 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h05 s6
  have h07 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]) h06 s7
  rw [List.drop_zero, show 1938 - 0 = (census8.map census8Code).length from hlen.symm,
    List.take_length] at h07
  exact h07

private theorem tutte_census8OK : census8OK = true := by
  unfold census8OK
  rw [Bool.and_eq_true]
  exact ⟨tutte_census8_meta, tutte_census8_chain⟩

/-- **Pure-kernel proof of Tutte's count `R(7) = 408`**: the rooted nonseparable planar maps on
7 edges have exact cardinality `408` up to orientation-preserving rooted isomorphism. -/
theorem rootedPNSCount_seven : rootedPNSCount 7 = 408 := by
  have hok := tutte_census7OK
  simp only [censusOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hlen, hbd⟩, hchain⟩ := hok
  have hnodup := chainLt_nodup hchain
  have hpns : ∀ c ∈ census7, PlanarNonsep (censusMap c) := by
    intro c hc
    have h1 := List.all_eq_true.1 hbd c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact census_pns tutte_classMaps7OK h1.1 h1.2
  let entry : Fin 408 → ℕ × ℕ × ℕ := fun i => census7[i.val]'(by rw [hlen]; exact i.isLt)
  have hmem : ∀ i, entry i ∈ census7 := fun i => List.getElem_mem _
  let g : Fin 408 → Quotient (rootedPNSSetoid 7) := fun i =>
    Quotient.mk (rootedPNSSetoid 7) ⟨(censusMap (entry i), censusRoot (entry i)), hpns _ (hmem i)⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hiso : RootedIso (censusMap (entry i), censusRoot (entry i))
        (censusMap (entry j), censusRoot (entry j)) := Quotient.exact hij
    have hcode : censusCode (entry i) = censusCode (entry j) := heapCode_iso hiso 7
    have hi : i.val < (census7.map censusCode).length := by rw [List.length_map, hlen]; exact i.isLt
    have hj : j.val < (census7.map censusCode).length := by rw [List.length_map, hlen]; exact j.isLt
    have := (hnodup.getElem_inj_iff (hi := hi) (hj := hj)).1 (by
      rw [List.getElem_map, List.getElem_map]; exact hcode)
    exact Fin.ext this
  have hsurj : Function.Surjective g := by
    intro q
    refine Quotient.inductionOn q fun ⟨⟨σ, r⟩, hσ⟩ => ?_
    obtain ⟨c, hc, hiso⟩ := census7_surjective σ hσ r
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    refine ⟨⟨i, by omega⟩, Quotient.sound (RootedIso.symm hiso)⟩
  unfold rootedPNSCount
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Pure-kernel proof of Tutte's count `R(8) = 1938`**: the rooted nonseparable planar maps on
8 edges have exact cardinality `1,938` up to orientation-preserving rooted isomorphism. -/
theorem rootedPNSCount_eight : rootedPNSCount 8 = 1938 := by
  have hok := tutte_census8OK
  simp only [census8OK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hlen, hbd⟩, hchain⟩ := hok
  have hnodup := chainLt_nodup hchain
  have hpns : ∀ c ∈ census8, PlanarNonsep (census8Map c) := by
    intro c hc
    have h1 := List.all_eq_true.1 hbd c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact census8_pns tutte_classMaps8OK h1.1 h1.2
  let entry : Fin 1938 → ℕ × ℕ × ℕ := fun i => census8[i.val]'(by rw [hlen]; exact i.isLt)
  have hmem : ∀ i, entry i ∈ census8 := fun i => List.getElem_mem _
  let g : Fin 1938 → Quotient (rootedPNSSetoid 8) := fun i =>
    Quotient.mk (rootedPNSSetoid 8) ⟨(census8Map (entry i), census8Root (entry i)), hpns _ (hmem i)⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hiso : RootedIso (census8Map (entry i), census8Root (entry i))
        (census8Map (entry j), census8Root (entry j)) := Quotient.exact hij
    have hcode : census8Code (entry i) = census8Code (entry j) := heapCode_iso hiso 8
    have hi : i.val < (census8.map census8Code).length := by rw [List.length_map, hlen]; exact i.isLt
    have hj : j.val < (census8.map census8Code).length := by rw [List.length_map, hlen]; exact j.isLt
    have := (hnodup.getElem_inj_iff (hi := hi) (hj := hj)).1 (by
      rw [List.getElem_map, List.getElem_map]; exact hcode)
    exact Fin.ext this
  have hsurj : Function.Surjective g := by
    intro q
    refine Quotient.inductionOn q fun ⟨⟨σ, r⟩, hσ⟩ => ?_
    obtain ⟨c, hc, hiso⟩ := census8_surjective σ hσ r
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    refine ⟨⟨i, by omega⟩, Quotient.sound (RootedIso.symm hiso)⟩
  unfold rootedPNSCount
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Tutte
end KnotVolume
