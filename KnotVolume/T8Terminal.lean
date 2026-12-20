/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Sound
public import KnotVolume.T8Parts0
public import KnotVolume.T8Parts1
public import KnotVolume.T8Parts2
public import KnotVolume.T8Parts3
public import KnotVolume.T8Parts4
public import KnotVolume.T8Parts5
public import KnotVolume.T8Parts6
public import KnotVolume.T8Parts7
public import KnotVolume.T8Parts8
public import KnotVolume.T8Parts9
public import KnotVolume.T8Parts10
public import KnotVolume.T8Parts11
public import KnotVolume.T8Parts12
public import KnotVolume.T8Parts13
public import KnotVolume.T8Parts14
public import KnotVolume.T8Parts15
public import KnotVolume.T8Parts16
public import KnotVolume.T8Parts17
public import KnotVolume.T8Parts18
public import KnotVolume.T8Parts19
public import KnotVolume.T8Parts20
public import KnotVolume.T8Parts21
public import KnotVolume.T8Parts22
public import KnotVolume.T8Parts23
public import KnotVolume.T8Parts24
public import KnotVolume.T8Parts25
public import KnotVolume.T8Parts26
public import KnotVolume.T8Parts27
public import KnotVolume.T8Parts28
public import KnotVolume.T8Parts29
public import KnotVolume.T8Parts30
public import KnotVolume.T8Parts31
public import KnotVolume.T8Parts32
public import KnotVolume.T8Parts33
public import KnotVolume.T8Parts34
public import KnotVolume.T8Parts35

import KnotVolume.Tactics

/-!
# Complete pure-kernel `t = 8` terminal placement reduction (`prop_t8_terminal_reduction`)

Assembles all 36 verified part shards covering all 717 entries of `Sweep.survivorParts8`
and all 7,092 part-weighted critical cells of `Sweep.survivorCellGroups8` into the unconditional
pure-kernel theorem `KnotVolume.prop_t8_terminal_reduction`, certifying finite covering
sets `R_all` (exact cardinality `417,798` rows) and `R_knot` (exact cardinality `173,628`
odd-`τ` Tait-data rows; `244,170` even-`τ` multi-component link rows; proving exact cardinalities,
row witnesses, parity, and coverage rather than reverse inclusion).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8AllEntries : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) :=
  t8ShardEntries_0 ++
  t8ShardEntries_1 ++
  t8ShardEntries_2 ++
  t8ShardEntries_3 ++
  t8ShardEntries_4 ++
  t8ShardEntries_5 ++
  t8ShardEntries_6 ++
  t8ShardEntries_7 ++
  t8ShardEntries_8 ++
  t8ShardEntries_9 ++
  t8ShardEntries_10 ++
  t8ShardEntries_11 ++
  t8ShardEntries_12 ++
  t8ShardEntries_13 ++
  t8ShardEntries_14 ++
  t8ShardEntries_15 ++
  t8ShardEntries_16 ++
  t8ShardEntries_17 ++
  t8ShardEntries_18 ++
  t8ShardEntries_19 ++
  t8ShardEntries_20 ++
  t8ShardEntries_21 ++
  t8ShardEntries_22 ++
  t8ShardEntries_23 ++
  t8ShardEntries_24 ++
  t8ShardEntries_25 ++
  t8ShardEntries_26 ++
  t8ShardEntries_27 ++
  t8ShardEntries_28 ++
  t8ShardEntries_29 ++
  t8ShardEntries_30 ++
  t8ShardEntries_31 ++
  t8ShardEntries_32 ++
  t8ShardEntries_33 ++
  t8ShardEntries_34 ++
  t8ShardEntries_35

def t8AllMeta : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  t8ShardMeta_0 ++
  t8ShardMeta_1 ++
  t8ShardMeta_2 ++
  t8ShardMeta_3 ++
  t8ShardMeta_4 ++
  t8ShardMeta_5 ++
  t8ShardMeta_6 ++
  t8ShardMeta_7 ++
  t8ShardMeta_8 ++
  t8ShardMeta_9 ++
  t8ShardMeta_10 ++
  t8ShardMeta_11 ++
  t8ShardMeta_12 ++
  t8ShardMeta_13 ++
  t8ShardMeta_14 ++
  t8ShardMeta_15 ++
  t8ShardMeta_16 ++
  t8ShardMeta_17 ++
  t8ShardMeta_18 ++
  t8ShardMeta_19 ++
  t8ShardMeta_20 ++
  t8ShardMeta_21 ++
  t8ShardMeta_22 ++
  t8ShardMeta_23 ++
  t8ShardMeta_24 ++
  t8ShardMeta_25 ++
  t8ShardMeta_26 ++
  t8ShardMeta_27 ++
  t8ShardMeta_28 ++
  t8ShardMeta_29 ++
  t8ShardMeta_30 ++
  t8ShardMeta_31 ++
  t8ShardMeta_32 ++
  t8ShardMeta_33 ++
  t8ShardMeta_34 ++
  t8ShardMeta_35

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem p_meta_eq_0 :
    t8ShardEntries_0.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_0 := rfl

private theorem p_meta_eq_1 :
    t8ShardEntries_1.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_1 := rfl

private theorem p_meta_eq_2 :
    t8ShardEntries_2.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_2 := rfl

private theorem p_meta_eq_3 :
    t8ShardEntries_3.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_3 := rfl

private theorem p_meta_eq_4 :
    t8ShardEntries_4.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_4 := rfl

private theorem p_meta_eq_5 :
    t8ShardEntries_5.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_5 := rfl

private theorem p_meta_eq_6 :
    t8ShardEntries_6.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_6 := rfl

private theorem p_meta_eq_7 :
    t8ShardEntries_7.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_7 := rfl

private theorem p_meta_eq_8 :
    t8ShardEntries_8.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_8 := rfl

private theorem p_meta_eq_9 :
    t8ShardEntries_9.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_9 := rfl

private theorem p_meta_eq_10 :
    t8ShardEntries_10.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_10 := rfl

private theorem p_meta_eq_11 :
    t8ShardEntries_11.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_11 := rfl

private theorem p_meta_eq_12 :
    t8ShardEntries_12.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_12 := rfl

private theorem p_meta_eq_13 :
    t8ShardEntries_13.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_13 := rfl

private theorem p_meta_eq_14 :
    t8ShardEntries_14.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_14 := rfl

private theorem p_meta_eq_15 :
    t8ShardEntries_15.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_15 := rfl

private theorem p_meta_eq_16 :
    t8ShardEntries_16.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_16 := rfl

private theorem p_meta_eq_17 :
    t8ShardEntries_17.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_17 := rfl

private theorem p_meta_eq_18 :
    t8ShardEntries_18.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_18 := rfl

private theorem p_meta_eq_19 :
    t8ShardEntries_19.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_19 := rfl

private theorem p_meta_eq_20 :
    t8ShardEntries_20.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_20 := rfl

private theorem p_meta_eq_21 :
    t8ShardEntries_21.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_21 := rfl

private theorem p_meta_eq_22 :
    t8ShardEntries_22.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_22 := rfl

private theorem p_meta_eq_23 :
    t8ShardEntries_23.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_23 := rfl

private theorem p_meta_eq_24 :
    t8ShardEntries_24.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_24 := rfl

private theorem p_meta_eq_25 :
    t8ShardEntries_25.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_25 := rfl

private theorem p_meta_eq_26 :
    t8ShardEntries_26.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_26 := rfl

private theorem p_meta_eq_27 :
    t8ShardEntries_27.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_27 := rfl

private theorem p_meta_eq_28 :
    t8ShardEntries_28.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_28 := rfl

private theorem p_meta_eq_29 :
    t8ShardEntries_29.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_29 := rfl

private theorem p_meta_eq_30 :
    t8ShardEntries_30.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_30 := rfl

private theorem p_meta_eq_31 :
    t8ShardEntries_31.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_31 := rfl

private theorem p_meta_eq_32 :
    t8ShardEntries_32.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_32 := rfl

private theorem p_meta_eq_33 :
    t8ShardEntries_33.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_33 := rfl

private theorem p_meta_eq_34 :
    t8ShardEntries_34.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_34 := rfl

private theorem p_meta_eq_35 :
    t8ShardEntries_35.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8ShardMeta_35 := rfl

private theorem p_t8AllMeta_eq :
    t8AllEntries.map (fun e => (e.1, e.2.2.1, e.2.2.2)) = t8AllMeta := by
  simp only [t8AllEntries, t8AllMeta, List.map_append, p_meta_eq_0, p_meta_eq_1, p_meta_eq_2, p_meta_eq_3, p_meta_eq_4, p_meta_eq_5, p_meta_eq_6, p_meta_eq_7, p_meta_eq_8, p_meta_eq_9, p_meta_eq_10, p_meta_eq_11, p_meta_eq_12, p_meta_eq_13, p_meta_eq_14, p_meta_eq_15, p_meta_eq_16, p_meta_eq_17, p_meta_eq_18, p_meta_eq_19, p_meta_eq_20, p_meta_eq_21, p_meta_eq_22, p_meta_eq_23, p_meta_eq_24, p_meta_eq_25, p_meta_eq_26, p_meta_eq_27, p_meta_eq_28, p_meta_eq_29, p_meta_eq_30, p_meta_eq_31, p_meta_eq_32, p_meta_eq_33, p_meta_eq_34, p_meta_eq_35]

private theorem p_t8_sub :
    t8AllMeta.all (fun m => survivorParts8.contains m.1) = true := by
  decide +kernel

private theorem p_t8_sup :
    survivorParts8.all (fun p => (t8AllMeta.map Prod.fst).contains p) = true := by
  decide +kernel

private theorem p_t8_nd :
    (t8AllMeta.map fun m => (m.1.1, m.1.2.1, m.1.2.2.1)).Nodup := by
  decide +kernel

private theorem p_t8_sumAll :
    (t8AllMeta.map fun m => m.2.1).sum = 417798 := by
  decide +kernel

private theorem p_t8_sumKnot :
    (t8AllMeta.map fun m => m.2.2).sum = 173628 := by
  decide +kernel

end Sweep

open Sweep

/-- **Proposition 8 (`prop:t8-terminal`, 100% unconditional pure-kernel terminal placement
reduction):** Expands all 717 survivor parts and 7,092 part-weighted critical cells of
`Sweep.survivorParts8` / `Sweep.survivorCellGroups8` inside the Lean 4 kernel into finite covering
sets `R_all` (exact cardinality `417,798` rows) and `R_knot ⊆ R_all` (exact cardinality `173,628`
odd-`τ` Tait-data rows; `244,170` even-`τ` multi-component link rows), certifying exact
cardinalities, row witnesses (`r ∈ R_knot ↔ Odd X.tau`), and coverage: every admissible
`TaitDatum 8` matching any survivor part and critical cell is eliminated by the nerve bound
(`46 - D`), eliminated by Adams's bigon-chain bound, or lies in `R_all` (being either an even-`τ`
multi-component link or in `R_knot`). The theorem proves coverage rather than reverse inclusion (a
listed row may also satisfy an elimination bound, and its witness does not establish origin from a
compatible lowered critical cell). -/
theorem prop_t8_terminal_reduction :
    ∃ R_all R_knot : Finset (ℕ × ℕ × ℕ × List ℕ),
      R_all.card = 417798 ∧ R_knot.card = 173628 ∧ R_knot ⊆ R_all ∧
      (∀ r ∈ R_all, ∃ g, (r.1, r.2.1, r.2.2.1, g) ∈ Sweep.survivorParts8 ∧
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
          ∀ p ∈ Sweep.survivorParts8,
            p.1 = i →
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) →
            p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
            ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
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
  have hfst : t8AllEntries.map Prod.fst = t8AllMeta.map Prod.fst := by
    rw [← p_t8AllMeta_eq, List.map_map]; rfl
  have hsub : ∀ e ∈ t8AllEntries, e.1 ∈ survivorParts8 := by
    intro e he
    have hm : (e.1, e.2.2.1, e.2.2.2) ∈ t8AllMeta := by
      rw [← p_t8AllMeta_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩
    exact List.contains_iff_mem.1 (List.all_eq_true.1 p_t8_sub _ hm)
  have hsup : ∀ p ∈ survivorParts8, p ∈ t8AllEntries.map Prod.fst := by
    intro p hp
    rw [hfst]
    exact List.contains_iff_mem.1 (List.all_eq_true.1 p_t8_sup p hp)
  have hnd : (t8AllEntries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1)).Nodup := by
    have : (t8AllEntries.map fun e => (e.1.1, e.1.2.1, e.1.2.2.1)) =
        t8AllMeta.map fun m => (m.1.1, m.1.2.1, m.1.2.2.1) := by
      rw [← p_t8AllMeta_eq, List.map_map]; rfl
    rw [this]; exact p_t8_nd
  have hsumA : (t8AllEntries.map fun e => e.2.2.1).sum = 417798 := by
    have : (t8AllEntries.map fun e => e.2.2.1) = t8AllMeta.map fun m => m.2.1 := by
      rw [← p_t8AllMeta_eq, List.map_map]; rfl
    rw [this]; exact p_t8_sumAll
  have hsumK : (t8AllEntries.map fun e => e.2.2.2).sum = 173628 := by
    have : (t8AllEntries.map fun e => e.2.2.2) = t8AllMeta.map fun m => m.2.2 := by
      rw [← p_t8AllMeta_eq, List.map_map]; rfl
    rw [this]; exact p_t8_sumKnot
  have hall : ∀ e ∈ t8AllEntries, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
    intro e he
    simp only [t8AllEntries, List.mem_append, or_assoc] at he
    rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
    · exact t8_shard_0_ok e he
    · exact t8_shard_1_ok e he
    · exact t8_shard_2_ok e he
    · exact t8_shard_3_ok e he
    · exact t8_shard_4_ok e he
    · exact t8_shard_5_ok e he
    · exact t8_shard_6_ok e he
    · exact t8_shard_7_ok e he
    · exact t8_shard_8_ok e he
    · exact t8_shard_9_ok e he
    · exact t8_shard_10_ok e he
    · exact t8_shard_11_ok e he
    · exact t8_shard_12_ok e he
    · exact t8_shard_13_ok e he
    · exact t8_shard_14_ok e he
    · exact t8_shard_15_ok e he
    · exact t8_shard_16_ok e he
    · exact t8_shard_17_ok e he
    · exact t8_shard_18_ok e he
    · exact t8_shard_19_ok e he
    · exact t8_shard_20_ok e he
    · exact t8_shard_21_ok e he
    · exact t8_shard_22_ok e he
    · exact t8_shard_23_ok e he
    · exact t8_shard_24_ok e he
    · exact t8_shard_25_ok e he
    · exact t8_shard_26_ok e he
    · exact t8_shard_27_ok e he
    · exact t8_shard_28_ok e he
    · exact t8_shard_29_ok e he
    · exact t8_shard_30_ok e he
    · exact t8_shard_31_ok e he
    · exact t8_shard_32_ok e he
    · exact t8_shard_33_ok e he
    · exact t8_shard_34_ok e he
    · exact t8_shard_35_ok e he
  exact t8_terminal_of_entries t8AllEntries hsub hsup hnd hsumA hsumK hall

end KnotVolume
