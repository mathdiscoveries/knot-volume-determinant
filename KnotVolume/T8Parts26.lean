/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys0
public import KnotVolume.T8Keys1
public import KnotVolume.T8Keys2
public import KnotVolume.T8Keys3
public import KnotVolume.T8Keys4
public import KnotVolume.T8Keys5
public import KnotVolume.T8Keys6
public import KnotVolume.T8Keys7

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_26 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((16, 37, 0, 23), 6, 0),
  ((21, 49, 32, 35), 40, 0),
  ((21, 50, 0, 48), 1, 0),
  ((21, 145, 128, 77), 101, 12),
  ((31, 44, 0, 89), 5, 5),
  ((33, 223, 0, 15), 140, 28),
  ((33, 253, 32, 34), 0, 0),
  ((34, 18, 2, 66), 3, 0),
  ((36, 13, 0, 89), 5, 5),
  ((39, 223, 1, 66), 3, 0),
  ((39, 252, 0, 38), 0, 0),
  ((40, 183, 0, 46), 0, 0),
  ((41, 223, 4, 75), 3, 0),
  ((43, 37, 0, 43), 1, 0),
  ((43, 37, 1, 90), 63, 24),
  ((43, 69, 64, 93), 94, 54),
  ((44, 48, 0, 42), 0, 0),
  ((46, 52, 0, 88), 1, 1),
  ((46, 56, 16, 92), 59, 23),
  ((47, 41, 0, 23), 6, 0),
  ((49, 44, 0, 53), 6, 0),
  ((52, 34, 0, 49), 0, 0),
  ((55, 129, 128, 82), 1, 0),
  ((56, 126, 0, 37), 0, 0),
  ((56, 127, 1, 65), 3, 0),
  ((57, 191, 0, 9), 21, 0),
  ((57, 247, 32, 73), 0, 0),
  ((57, 251, 0, 21), 66, 4),
  ((57, 255, 5, 28), 74, 36),
  ((57, 255, 48, 29), 60, 25),
  ((58, 175, 0, 59), 0, 0),
  ((58, 191, 4, 84), 4, 0),
  ((61, 40, 8, 64), 0, 0),
  ((61, 247, 4, 63), 0, 0),
  ((61, 255, 16, 2), 1747, 798),
  ((61, 255, 12, 25), 7, 0),
  ((61, 255, 136, 26), 1, 0),
  ((61, 255, 80, 27), 2, 0)
]

def t8ShardEntries_26 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((16, 37, 0, 23), t8keys_p33, 6, 0),
  ((21, 49, 32, 35), t8keys_p65, 40, 0),
  ((21, 50, 0, 48), t8keys_p66, 1, 0),
  ((21, 145, 128, 77), t8keys_p79, 101, 12),
  ((31, 44, 0, 89), t8keys_p29, 5, 5),
  ((33, 223, 0, 15), t8keys_p122, 140, 28),
  ((33, 253, 32, 34), ([] : List ℕ), 0, 0),
  ((34, 18, 2, 66), t8keys_p111, 3, 0),
  ((36, 13, 0, 89), t8keys_p163, 5, 5),
  ((39, 223, 1, 66), t8keys_p225, 3, 0),
  ((39, 252, 0, 38), ([] : List ℕ), 0, 0),
  ((40, 183, 0, 46), ([] : List ℕ), 0, 0),
  ((41, 223, 4, 75), t8keys_p251, 3, 0),
  ((43, 37, 0, 43), t8keys_p304, 1, 0),
  ((43, 37, 1, 90), t8keys_p305, 63, 24),
  ((43, 69, 64, 93), t8keys_p323, 94, 54),
  ((44, 48, 0, 42), ([] : List ℕ), 0, 0),
  ((46, 52, 0, 88), t8keys_p318, 1, 1),
  ((46, 56, 16, 92), t8keys_p397, 59, 23),
  ((47, 41, 0, 23), t8keys_p416, 6, 0),
  ((49, 44, 0, 53), t8keys_p445, 6, 0),
  ((52, 34, 0, 49), ([] : List ℕ), 0, 0),
  ((55, 129, 128, 82), t8keys_p501, 1, 0),
  ((56, 126, 0, 37), ([] : List ℕ), 0, 0),
  ((56, 127, 1, 65), t8keys_p509, 3, 0),
  ((57, 191, 0, 9), t8keys_p529, 21, 0),
  ((57, 247, 32, 73), ([] : List ℕ), 0, 0),
  ((57, 251, 0, 21), t8keys_p549, 66, 4),
  ((57, 255, 5, 28), t8keys_p578, 74, 36),
  ((57, 255, 48, 29), t8keys_p594, 60, 25),
  ((58, 175, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 191, 4, 84), t8keys_p619, 4, 0),
  ((61, 40, 8, 64), ([] : List ℕ), 0, 0),
  ((61, 247, 4, 63), ([] : List ℕ), 0, 0),
  ((61, 255, 16, 2), t8keys_p699, 1747, 798),
  ((61, 255, 12, 25), t8keys_p707, 7, 0),
  ((61, 255, 136, 26), t8keys_p714, 1, 0),
  ((61, 255, 80, 27), t8keys_p715, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_33_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_16 (bitsOf8 37) (survivorCellGroups8.getD 23 []) t8keys_p33 [.cells 0 3] = true := by
  decide +kernel

private theorem p_33_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_16 (bitsOf8 37) t8keys_p33 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_33_ok :
    PartRawOK (16, 37, 0, 23) t8keys_p33 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_16 t8_trees_ok.nerve_16
    (by decide +kernel)
    t8keys_shard5_ok.v_p33 t8keys_shard5_ok.l_p33 (by decide +kernel)
    (by decide +kernel) p_33_pb0
    (by rw [t8keys_shard5_ok.l_p33]; decide +kernel) p_33_cb0

private theorem p_65_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 32) t8Trees_21 (bitsOf8 49) (survivorCellGroups8.getD 35 []) t8keys_p65 [.cells 0 7, .cells 7 5] = true := by
  decide +kernel

private theorem p_65_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 49) t8keys_p65 [(0, 40)] = true := by
  decide +kernel

private theorem p_part_65_ok :
    PartRawOK (21, 49, 32, 35) t8keys_p65 40 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 5]) (cchunks := [(0, 40)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard0_ok.v_p65 t8keys_shard0_ok.l_p65 (by decide +kernel)
    (by decide +kernel) p_65_pb0
    (by rw [t8keys_shard0_ok.l_p65]; decide +kernel) p_65_cb0

private theorem p_66_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 50) (survivorCellGroups8.getD 48 []) t8keys_p66 [.cells 0 2] = true := by
  decide +kernel

private theorem p_66_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 50) t8keys_p66 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_66_ok :
    PartRawOK (21, 50, 0, 48) t8keys_p66 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard2_ok.v_p66 t8keys_shard2_ok.l_p66 (by decide +kernel)
    (by decide +kernel) p_66_pb0
    (by rw [t8keys_shard2_ok.l_p66]; decide +kernel) p_66_cb0

private theorem p_79_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_21 (bitsOf8 145) (survivorCellGroups8.getD 77 []) t8keys_p79 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_79_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 145) t8keys_p79 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_79_ok :
    PartRawOK (21, 145, 128, 77) t8keys_p79 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard0_ok.v_p79 t8keys_shard0_ok.l_p79 (by decide +kernel)
    (by decide +kernel) p_79_pb0
    (by rw [t8keys_shard0_ok.l_p79]; decide +kernel) p_79_cb0

private theorem p_97_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 44) (survivorCellGroups8.getD 89 []) t8keys_p29 [.cells 0 3] = true := by
  decide +kernel

private theorem p_97_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 44) t8keys_p29 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_97_ok :
    PartRawOK (31, 44, 0, 89) t8keys_p29 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard2_ok.v_p29 t8keys_shard2_ok.l_p29 (by decide +kernel)
    (by decide +kernel) p_97_pb0
    (by rw [t8keys_shard2_ok.l_p29]; decide +kernel) p_97_cb0

private theorem p_122_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 223) (survivorCellGroups8.getD 15 []) t8keys_p122 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_122_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 223) t8keys_p122 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_122_ok :
    PartRawOK (33, 223, 0, 15) t8keys_p122 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard0_ok.v_p122 t8keys_shard0_ok.l_p122 (by decide +kernel)
    (by decide +kernel) p_122_pb0
    (by rw [t8keys_shard0_ok.l_p122]; decide +kernel) p_122_cb0

private theorem p_133_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_33 (bitsOf8 253) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_133_ok :
    PartRawOK (33, 253, 32, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_133_pb0
    rfl rfl

private theorem p_139_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_34 (bitsOf8 18) (survivorCellGroups8.getD 66 []) t8keys_p111 [.cells 0 8] = true := by
  decide +kernel

private theorem p_139_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 18) t8keys_p111 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_139_ok :
    PartRawOK (34, 18, 2, 66) t8keys_p111 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard4_ok.v_p111 t8keys_shard4_ok.l_p111 (by decide +kernel)
    (by decide +kernel) p_139_pb0
    (by rw [t8keys_shard4_ok.l_p111]; decide +kernel) p_139_cb0

private theorem p_171_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 13) (survivorCellGroups8.getD 89 []) t8keys_p163 [.cells 0 3] = true := by
  decide +kernel

private theorem p_171_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 13) t8keys_p163 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_171_ok :
    PartRawOK (36, 13, 0, 89) t8keys_p163 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard1_ok.v_p163 t8keys_shard1_ok.l_p163 (by decide +kernel)
    (by decide +kernel) p_171_pb0
    (by rw [t8keys_shard1_ok.l_p163]; decide +kernel) p_171_cb0

private theorem p_225_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_39 (bitsOf8 223) (survivorCellGroups8.getD 66 []) t8keys_p225 [.cells 0 8] = true := by
  decide +kernel

private theorem p_225_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 223) t8keys_p225 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_225_ok :
    PartRawOK (39, 223, 1, 66) t8keys_p225 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard1_ok.v_p225 t8keys_shard1_ok.l_p225 (by decide +kernel)
    (by decide +kernel) p_225_pb0
    (by rw [t8keys_shard1_ok.l_p225]; decide +kernel) p_225_cb0

private theorem p_230_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 252) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_230_ok :
    PartRawOK (39, 252, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_230_pb0
    rfl rfl

private theorem p_237_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 183) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_237_ok :
    PartRawOK (40, 183, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_237_pb0
    rfl rfl

private theorem p_270_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_41 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p251 [.cells 0 8] = true := by
  decide +kernel

private theorem p_270_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 223) t8keys_p251 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_270_ok :
    PartRawOK (41, 223, 4, 75) t8keys_p251 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard2_ok.v_p251 t8keys_shard2_ok.l_p251 (by decide +kernel)
    (by decide +kernel) p_270_pb0
    (by rw [t8keys_shard2_ok.l_p251]; decide +kernel) p_270_cb0

private theorem p_304_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 37) (survivorCellGroups8.getD 43 []) t8keys_p304 [.cells 0 1] = true := by
  decide +kernel

private theorem p_304_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 37) t8keys_p304 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_304_ok :
    PartRawOK (43, 37, 0, 43) t8keys_p304 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard0_ok.v_p304 t8keys_shard0_ok.l_p304 (by decide +kernel)
    (by decide +kernel) p_304_pb0
    (by rw [t8keys_shard0_ok.l_p304]; decide +kernel) p_304_cb0

private theorem p_305_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_43 (bitsOf8 37) (survivorCellGroups8.getD 90 []) t8keys_p305 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_305_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 37) t8keys_p305 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_305_ok :
    PartRawOK (43, 37, 1, 90) t8keys_p305 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard0_ok.v_p305 t8keys_shard0_ok.l_p305 (by decide +kernel)
    (by decide +kernel) p_305_pb0
    (by rw [t8keys_shard0_ok.l_p305]; decide +kernel) p_305_cb0

private theorem p_323_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_43 (bitsOf8 69) (survivorCellGroups8.getD 93 []) t8keys_p323 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_323_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 69) t8keys_p323 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_323_ok :
    PartRawOK (43, 69, 64, 93) t8keys_p323 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p323 t8keys_shard3_ok.l_p323 (by decide +kernel)
    (by decide +kernel) p_323_pb0
    (by rw [t8keys_shard3_ok.l_p323]; decide +kernel) p_323_cb0

private theorem p_346_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 48) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_346_ok :
    PartRawOK (44, 48, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_346_pb0
    rfl rfl

private theorem p_393_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 52) (survivorCellGroups8.getD 88 []) t8keys_p318 [.cells 0 2] = true := by
  decide +kernel

private theorem p_393_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 52) t8keys_p318 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_393_ok :
    PartRawOK (46, 52, 0, 88) t8keys_p318 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard4_ok.v_p318 t8keys_shard4_ok.l_p318 (by decide +kernel)
    (by decide +kernel) p_393_pb0
    (by rw [t8keys_shard4_ok.l_p318]; decide +kernel) p_393_cb0

private theorem p_397_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_46 (bitsOf8 56) (survivorCellGroups8.getD 92 []) t8keys_p397 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_397_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 56) t8keys_p397 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_397_ok :
    PartRawOK (46, 56, 16, 92) t8keys_p397 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p397 t8keys_shard2_ok.l_p397 (by decide +kernel)
    (by decide +kernel) p_397_pb0
    (by rw [t8keys_shard2_ok.l_p397]; decide +kernel) p_397_cb0

private theorem p_416_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_47 (bitsOf8 41) (survivorCellGroups8.getD 23 []) t8keys_p416 [.cells 0 3] = true := by
  decide +kernel

private theorem p_416_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_47 (bitsOf8 41) t8keys_p416 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_416_ok :
    PartRawOK (47, 41, 0, 23) t8keys_p416 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_47 t8_trees_ok.nerve_47
    (by decide +kernel)
    t8keys_shard7_ok.v_p416 t8keys_shard7_ok.l_p416 (by decide +kernel)
    (by decide +kernel) p_416_pb0
    (by rw [t8keys_shard7_ok.l_p416]; decide +kernel) p_416_cb0

private theorem p_445_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 44) (survivorCellGroups8.getD 53 []) t8keys_p445 [.cells 0 4] = true := by
  decide +kernel

private theorem p_445_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 44) t8keys_p445 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_445_ok :
    PartRawOK (49, 44, 0, 53) t8keys_p445 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard5_ok.v_p445 t8keys_shard5_ok.l_p445 (by decide +kernel)
    (by decide +kernel) p_445_pb0
    (by rw [t8keys_shard5_ok.l_p445]; decide +kernel) p_445_cb0

private theorem p_455_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 34) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_455_ok :
    PartRawOK (52, 34, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_455_pb0
    rfl rfl

private theorem p_501_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 128) t8Trees_55 (bitsOf8 129) (survivorCellGroups8.getD 82 []) t8keys_p501 [.cells 0 8] = true := by
  decide +kernel

private theorem p_501_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 129) t8keys_p501 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_501_ok :
    PartRawOK (55, 129, 128, 82) t8keys_p501 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard4_ok.v_p501 t8keys_shard4_ok.l_p501 (by decide +kernel)
    (by decide +kernel) p_501_pb0
    (by rw [t8keys_shard4_ok.l_p501]; decide +kernel) p_501_cb0

private theorem p_507_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 126) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_507_ok :
    PartRawOK (56, 126, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_507_pb0
    rfl rfl

private theorem p_509_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 65 []) t8keys_p509 [.cells 0 8] = true := by
  decide +kernel

private theorem p_509_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 127) t8keys_p509 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_509_ok :
    PartRawOK (56, 127, 1, 65) t8keys_p509 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard4_ok.v_p509 t8keys_shard4_ok.l_p509 (by decide +kernel)
    (by decide +kernel) p_509_pb0
    (by rw [t8keys_shard4_ok.l_p509]; decide +kernel) p_509_cb0

private theorem p_529_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 191) (survivorCellGroups8.getD 9 []) t8keys_p529 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_529_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_57 (bitsOf8 191) t8keys_p529 [(0, 21)] = true := by
  decide +kernel

private theorem p_part_529_ok :
    PartRawOK (57, 191, 0, 9) t8keys_p529 21 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p529 t8keys_shard2_ok.l_p529 (by decide +kernel)
    (by decide +kernel) p_529_pb0
    (by rw [t8keys_shard2_ok.l_p529]; decide +kernel) p_529_cb0

private theorem p_548_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 247) (survivorCellGroups8.getD 73 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_548_ok :
    PartRawOK (57, 247, 32, 73) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_548_pb0
    rfl rfl

private theorem p_549_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 21 []) t8keys_p549 [.cells 0 4, .cells 4 2, .cells 6 3, .cells 9 1] = true := by
  decide +kernel

private theorem p_549_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 251) t8keys_p549 [(0, 66)] = true := by
  decide +kernel

private theorem p_part_549_ok :
    PartRawOK (57, 251, 0, 21) t8keys_p549 66 4 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 2, .cells 6 3, .cells 9 1]) (cchunks := [(0, 66)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p549 t8keys_shard2_ok.l_p549 (by decide +kernel)
    (by decide +kernel) p_549_pb0
    (by rw [t8keys_shard2_ok.l_p549]; decide +kernel) p_549_cb0

private theorem p_578_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 5) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 28 []) t8keys_p578 [.cells 0 17] = true := by
  decide +kernel

private theorem p_578_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p578 [(0, 74)] = true := by
  decide +kernel

private theorem p_part_578_ok :
    PartRawOK (57, 255, 5, 28) t8keys_p578 74 36 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 17]) (cchunks := [(0, 74)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p578 t8keys_shard3_ok.l_p578 (by decide +kernel)
    (by decide +kernel) p_578_pb0
    (by rw [t8keys_shard3_ok.l_p578]; decide +kernel) p_578_cb0

private theorem p_594_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 48) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p594 [.cells 0 19] = true := by
  decide +kernel

private theorem p_594_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p594 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_594_ok :
    PartRawOK (57, 255, 48, 29) t8keys_p594 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p594 t8keys_shard4_ok.l_p594 (by decide +kernel)
    (by decide +kernel) p_594_pb0
    (by rw [t8keys_shard4_ok.l_p594]; decide +kernel) p_594_cb0

private theorem p_611_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 175) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_611_ok :
    PartRawOK (58, 175, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_611_pb0
    rfl rfl

private theorem p_619_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 4) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p619 [.cells 0 8] = true := by
  decide +kernel

private theorem p_619_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p619 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_619_ok :
    PartRawOK (58, 191, 4, 84) t8keys_p619 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard0_ok.v_p619 t8keys_shard0_ok.l_p619 (by decide +kernel)
    (by decide +kernel) p_619_pb0
    (by rw [t8keys_shard0_ok.l_p619]; decide +kernel) p_619_cb0

private theorem p_649_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 40) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_649_ok :
    PartRawOK (61, 40, 8, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_649_pb0
    rfl rfl

private theorem p_683_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 247) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_683_ok :
    PartRawOK (61, 247, 4, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_683_pb0
    rfl rfl

private theorem p_699_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p699 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_699_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p699 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_699_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p699 [(0, 529), (529, 554), (1083, 281), (1364, 289)] = true := by
  decide +kernel

private theorem p_699_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p699 [(1653, 94)] = true := by
  decide +kernel

private theorem p_part_699_ok :
    PartRawOK (61, 255, 16, 2) t8keys_p699 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 529), (529, 554), (1083, 281), (1364, 289), (1653, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p699 t8keys_shard6_ok.l_p699 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_699_pb0, p_699_pb1, Bool.and_self])
    (by rw [t8keys_shard6_ok.l_p699]; decide +kernel) (by
    have hsp : ([(0, 529), (529, 554), (1083, 281), (1364, 289), (1653, 94)] : List (ℕ × ℕ)) = [(0, 529), (529, 554), (1083, 281), (1364, 289)] ++ [(1653, 94)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_699_cb0, p_699_cb1, Bool.and_self])

private theorem p_707_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 12) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 25 []) t8keys_p707 [.cells 0 7] = true := by
  decide +kernel

private theorem p_707_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p707 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_707_ok :
    PartRawOK (61, 255, 12, 25) t8keys_p707 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard3_ok.v_p707 t8keys_shard3_ok.l_p707 (by decide +kernel)
    (by decide +kernel) p_707_pb0
    (by rw [t8keys_shard3_ok.l_p707]; decide +kernel) p_707_cb0

private theorem p_714_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 136) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 26 []) t8keys_p714 [.cells 0 2] = true := by
  decide +kernel

private theorem p_714_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p714 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_714_ok :
    PartRawOK (61, 255, 136, 26) t8keys_p714 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard3_ok.v_p714 t8keys_shard3_ok.l_p714 (by decide +kernel)
    (by decide +kernel) p_714_pb0
    (by rw [t8keys_shard3_ok.l_p714]; decide +kernel) p_714_cb0

private theorem p_715_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 80) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p715 [.cells 0 4] = true := by
  decide +kernel

private theorem p_715_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p715 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_715_ok :
    PartRawOK (61, 255, 80, 27) t8keys_p715 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p715 t8keys_shard5_ok.l_p715 (by decide +kernel)
    (by decide +kernel) p_715_pb0
    (by rw [t8keys_shard5_ok.l_p715]; decide +kernel) p_715_cb0

theorem t8_shard_26_ok :
    ∀ e ∈ t8ShardEntries_26, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_26, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_33_ok
  · exact p_part_65_ok
  · exact p_part_66_ok
  · exact p_part_79_ok
  · exact p_part_97_ok
  · exact p_part_122_ok
  · exact p_part_133_ok
  · exact p_part_139_ok
  · exact p_part_171_ok
  · exact p_part_225_ok
  · exact p_part_230_ok
  · exact p_part_237_ok
  · exact p_part_270_ok
  · exact p_part_304_ok
  · exact p_part_305_ok
  · exact p_part_323_ok
  · exact p_part_346_ok
  · exact p_part_393_ok
  · exact p_part_397_ok
  · exact p_part_416_ok
  · exact p_part_445_ok
  · exact p_part_455_ok
  · exact p_part_501_ok
  · exact p_part_507_ok
  · exact p_part_509_ok
  · exact p_part_529_ok
  · exact p_part_548_ok
  · exact p_part_549_ok
  · exact p_part_578_ok
  · exact p_part_594_ok
  · exact p_part_611_ok
  · exact p_part_619_ok
  · exact p_part_649_ok
  · exact p_part_683_ok
  · exact p_part_699_ok
  · exact p_part_707_ok
  · exact p_part_714_ok
  · exact p_part_715_ok

end Sweep
end KnotVolume
