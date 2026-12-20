/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteStep

import KnotVolume.Tactics

/-!
# Pure-Kernel Deletion–Contraction Completeness for `E = 2..7` (`census7`)

Verifies by `decide +kernel`:
* table validity of `tutteMaps2`–`tutteMaps6` and `rep7Tables`,
* all 5 deletion–contraction step witness tables (`E = 2 → 3 → 4 → 5 → 6 → 7`: 540 rooted-iso checks),
and chains `base2_complete` with `level_complete_step` to prove `census7_surjective`: every rooted
nonseparable planar map on 7 edges is `RootedIso` to an entry of `census7`.
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Sweep

/-- Check that every entry `(t, r)` of a map list has a valid `E`-edge table and `r < 2 * E`. -/
def levelTablesOK {E : ℕ} (hE : 0 < E) (l : List (List ℕ × ℕ)) : Bool :=
  l.all fun p => tableValid hE p.1 && decide (p.2 < 2 * E)

theorem tutteMaps2_ok : levelTablesOK (Nat.zero_lt_succ 1) tutteMaps2 = true := by decide +kernel
theorem tutteMaps3_ok : levelTablesOK (Nat.zero_lt_succ 2) tutteMaps3 = true := by decide +kernel
theorem tutteMaps4_ok : levelTablesOK (Nat.zero_lt_succ 3) tutteMaps4 = true := by decide +kernel
theorem tutteMaps5_ok : levelTablesOK (Nat.zero_lt_succ 4) tutteMaps5 = true := by decide +kernel
theorem tutteMaps6_ok : levelTablesOK (Nat.zero_lt_succ 5) tutteMaps6 = true := by decide +kernel

theorem rep7Tables_valid :
    (List.range 18).all (fun i => tableValid seven_pos (rep7Tables.getD i [])) = true := by
  decide +kernel

theorem census7_bounds :
    census7.all (fun c => decide (c.1 < 18) && decide (c.2.1 < 4) && decide (c.2.2 < 14)) = true := by
  decide +kernel

theorem checkStep23_ok : checkStep 2 tutteMaps2 tutteMaps3 tutteWit2 = true := by decide +kernel
theorem checkStep34_ok : checkStep 3 tutteMaps3 tutteMaps4 tutteWit3 = true := by decide +kernel
theorem checkStep45_ok : checkStep 4 tutteMaps4 tutteMaps5 tutteWit4 = true := by decide +kernel
theorem checkStep56_ok : checkStep 5 tutteMaps5 tutteMaps6 tutteWit5 = true := by decide +kernel
theorem checkStep67_ok : checkStep 6 tutteMaps6 census7Tables tutteWit6 = true := by decide +kernel

/-- Extract `permOfTable` and `TableRepresents` from `levelTablesOK`. -/
noncomputable def levelPerm {E : ℕ} (hE : 0 < E) {l : List (List ℕ × ℕ)}
    (hl : levelTablesOK hE l = true) (p : List ℕ × ℕ) (hp : p ∈ l) : Equiv.Perm (Dart E) :=
  have h1 := List.all_eq_true.1 hl p hp
  have hv : tableValid hE p.1 = true := (Bool.and_eq_true_iff.1 h1).1
  permOfTable hE p.1 (tableValid_ok hv)

theorem levelPerm_rep {E : ℕ} (hE : 0 < E) {l : List (List ℕ × ℕ)}
    (hl : levelTablesOK hE l = true) (p : List ℕ × ℕ) (hp : p ∈ l) :
    TableRepresents p.1 (levelPerm hE hl p hp) ∧ p.2 < 2 * E := by
  have h1 := List.all_eq_true.1 hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨tableRepresents_permOfTable h1.1, h1.2⟩

theorem tableRepresents_rep7 {i : ℕ} (hi : i < 18) :
    TableRepresents (rep7Tables.getD i []) (rep7 i) := by
  have hv : tableValid seven_pos (rep7Tables.getD i []) = true :=
    List.all_eq_true.1 rep7Tables_valid i (List.mem_range.2 hi)
  have hok := tableValid_ok hv
  have hrep : rep7 i = permOfTable seven_pos (rep7Tables.getD i []) hok := by
    unfold rep7; exact dif_pos hok
  rw [hrep]
  exact tableRepresents_permOfTable hv

/-- Extract the underlying `censusMap` for any entry of `census7Tables`. -/
noncomputable def census7TablesPerm (p : List ℕ × ℕ) (hp : p ∈ census7Tables) :
    Equiv.Perm (Dart 7) :=
  censusMap (Classical.choose (List.mem_map.1 hp))

theorem census7TablesPerm_rep (p : List ℕ × ℕ) (hp : p ∈ census7Tables) :
    TableRepresents p.1 (census7TablesPerm p hp) ∧ p.2 < 2 * 7 := by
  have hsp := Classical.choose_spec (List.mem_map.1 hp)
  set c := Classical.choose (List.mem_map.1 hp)
  have hbd := List.all_eq_true.1 census7_bounds c hsp.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hrep_c : TableRepresents (tableClassOp c.2.1 (rep7Tables.getD c.1 [])) (censusMap c) :=
    tableRepresents_tableClassOp seven_pos c.2.1 (tableRepresents_rep7 hbd.1.1)
  have hp1 : p.1 = tableClassOp c.2.1 (rep7Tables.getD c.1 []) := (congrArg Prod.fst hsp.2).symm
  have hp2 : p.2 = c.2.2 := (congrArg Prod.snd hsp.2).symm
  rw [hp1, hp2]
  exact ⟨hrep_c, hbd.2⟩

theorem level2_complete (σ : Equiv.Perm (Dart 2)) (hσ : PlanarNonsep σ) (r : Dart 2) :
    ∃ p, ∃ hp : p ∈ tutteMaps2,
      RootedIso (σ, r) (levelPerm (Nat.zero_lt_succ 1) tutteMaps2_ok p hp,
        dartOfCode (Nat.zero_lt_succ 1) p.2) := by
  have hmem : ([2, 3, 0, 1], 0) ∈ tutteMaps2 := by decide
  refine ⟨([2, 3, 0, 1], 0), hmem, ?_⟩
  exact base2_complete hσ r (levelPerm_rep (Nat.zero_lt_succ 1) tutteMaps2_ok _ hmem).1

theorem level3_complete (σ : Equiv.Perm (Dart 3)) (hσ : PlanarNonsep σ) (r : Dart 3) :
    ∃ p, ∃ hp : p ∈ tutteMaps3,
      RootedIso (σ, r) (levelPerm (Nat.zero_lt_succ 2) tutteMaps3_ok p hp,
        dartOfCode (Nat.zero_lt_succ 2) p.2) :=
  level_complete_step (E := 2) (by decide)
    (levelPerm_rep (Nat.zero_lt_succ 1) tutteMaps2_ok)
    (levelPerm_rep (Nat.zero_lt_succ 2) tutteMaps3_ok)
    level2_complete checkStep23_ok σ hσ r

theorem level4_complete (σ : Equiv.Perm (Dart 4)) (hσ : PlanarNonsep σ) (r : Dart 4) :
    ∃ p, ∃ hp : p ∈ tutteMaps4,
      RootedIso (σ, r) (levelPerm (Nat.zero_lt_succ 3) tutteMaps4_ok p hp,
        dartOfCode (Nat.zero_lt_succ 3) p.2) :=
  level_complete_step (E := 3) (by decide)
    (levelPerm_rep (Nat.zero_lt_succ 2) tutteMaps3_ok)
    (levelPerm_rep (Nat.zero_lt_succ 3) tutteMaps4_ok)
    level3_complete checkStep34_ok σ hσ r

theorem level5_complete (σ : Equiv.Perm (Dart 5)) (hσ : PlanarNonsep σ) (r : Dart 5) :
    ∃ p, ∃ hp : p ∈ tutteMaps5,
      RootedIso (σ, r) (levelPerm (Nat.zero_lt_succ 4) tutteMaps5_ok p hp,
        dartOfCode (Nat.zero_lt_succ 4) p.2) :=
  level_complete_step (E := 4) (by decide)
    (levelPerm_rep (Nat.zero_lt_succ 3) tutteMaps4_ok)
    (levelPerm_rep (Nat.zero_lt_succ 4) tutteMaps5_ok)
    level4_complete checkStep45_ok σ hσ r

theorem level6_complete (σ : Equiv.Perm (Dart 6)) (hσ : PlanarNonsep σ) (r : Dart 6) :
    ∃ p, ∃ hp : p ∈ tutteMaps6,
      RootedIso (σ, r) (levelPerm (Nat.zero_lt_succ 5) tutteMaps6_ok p hp,
        dartOfCode (Nat.zero_lt_succ 5) p.2) :=
  level_complete_step (E := 5) (by decide)
    (levelPerm_rep (Nat.zero_lt_succ 4) tutteMaps5_ok)
    (levelPerm_rep (Nat.zero_lt_succ 5) tutteMaps6_ok)
    level5_complete checkStep56_ok σ hσ r

theorem level7_complete (σ : Equiv.Perm (Dart 7)) (hσ : PlanarNonsep σ) (r : Dart 7) :
    ∃ p, ∃ hp : p ∈ census7Tables,
      RootedIso (σ, r) (census7TablesPerm p hp, dartOfCode seven_pos p.2) :=
  level_complete_step (E := 6) (by decide)
    (levelPerm_rep (Nat.zero_lt_succ 5) tutteMaps6_ok) census7TablesPerm_rep
    level6_complete checkStep67_ok σ hσ r

/-- **Unconditional surjectivity of `census7`**: every rooted nonseparable planar map on 7 edges
is `RootedIso` to an entry of `census7`. -/
theorem census7_surjective (σ : Equiv.Perm (Dart 7)) (hσ : PlanarNonsep σ) (r : Dart 7) :
    ∃ c ∈ census7, RootedIso (σ, r) (censusMap c, censusRoot c) := by
  obtain ⟨p, hp, hiso⟩ := level7_complete σ hσ r
  have hsp := Classical.choose_spec (List.mem_map.1 hp)
  set c := Classical.choose (List.mem_map.1 hp)
  have hp2 : p.2 = c.2.2 := (congrArg Prod.snd hsp.2).symm
  refine ⟨c, hsp.1, ?_⟩
  change RootedIso (σ, r) (censusMap c, dartOfCode seven_pos p.2) at hiso
  rw [hp2] at hiso
  exact hiso

end Tutte
end KnotVolume
