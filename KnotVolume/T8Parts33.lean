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

def t8ShardMeta_33 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((12, 44, 0, 52), 7, 0),
  ((13, 50, 0, 45), 5, 0),
  ((17, 44, 0, 58), 6, 0),
  ((21, 35, 2, 77), 101, 12),
  ((31, 21, 0, 89), 5, 5),
  ((33, 207, 0, 50), 0, 0),
  ((34, 144, 128, 67), 0, 0),
  ((34, 237, 0, 50), 0, 0),
  ((34, 253, 32, 34), 0, 0),
  ((35, 21, 0, 89), 5, 5),
  ((38, 52, 0, 87), 5, 5),
  ((39, 33, 0, 50), 0, 0),
  ((39, 223, 0, 15), 140, 28),
  ((40, 191, 8, 74), 3, 0),
  ((40, 223, 0, 19), 116, 20),
  ((42, 223, 1, 74), 3, 0),
  ((43, 7, 0, 86), 1, 1),
  ((43, 7, 2, 93), 94, 54),
  ((43, 44, 8, 90), 63, 24),
  ((43, 164, 0, 86), 1, 1),
  ((44, 8, 0, 11), 24, 4),
  ((46, 13, 0, 88), 1, 1),
  ((46, 137, 0, 39), 1, 0),
  ((48, 20, 4, 84), 4, 0),
  ((48, 80, 0, 59), 0, 0),
  ((49, 84, 0, 53), 6, 0),
  ((55, 17, 16, 36), 0, 0),
  ((55, 129, 0, 56), 0, 0),
  ((56, 247, 4, 65), 3, 0),
  ((57, 127, 16, 71), 0, 0),
  ((57, 191, 1, 60), 0, 0),
  ((57, 239, 64, 70), 9, 0),
  ((57, 255, 34, 32), 6, 0),
  ((58, 191, 32, 84), 4, 0),
  ((61, 2, 0, 13), 57, 12),
  ((61, 16, 16, 3), 471, 173),
  ((61, 223, 0, 10), 9, 0),
  ((61, 255, 64, 3), 471, 173),
  ((61, 255, 6, 27), 2, 0),
  ((61, 255, 144, 25), 7, 0)
]

def t8ShardEntries_33 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((12, 44, 0, 52), t8keys_p17, 7, 0),
  ((13, 50, 0, 45), t8keys_p24, 5, 0),
  ((17, 44, 0, 58), t8keys_p39, 6, 0),
  ((21, 35, 2, 77), t8keys_p57, 101, 12),
  ((31, 21, 0, 89), t8keys_p21, 5, 5),
  ((33, 207, 0, 50), ([] : List ℕ), 0, 0),
  ((34, 144, 128, 67), ([] : List ℕ), 0, 0),
  ((34, 237, 0, 50), ([] : List ℕ), 0, 0),
  ((34, 253, 32, 34), ([] : List ℕ), 0, 0),
  ((35, 21, 0, 89), t8keys_p21, 5, 5),
  ((38, 52, 0, 87), t8keys_p25, 5, 5),
  ((39, 33, 0, 50), ([] : List ℕ), 0, 0),
  ((39, 223, 0, 15), t8keys_p224, 140, 28),
  ((40, 191, 8, 74), t8keys_p243, 3, 0),
  ((40, 223, 0, 19), t8keys_p249, 116, 20),
  ((42, 223, 1, 74), t8keys_p225, 3, 0),
  ((43, 7, 0, 86), t8keys_p291, 1, 1),
  ((43, 7, 2, 93), t8keys_p292, 94, 54),
  ((43, 44, 8, 90), t8keys_p317, 63, 24),
  ((43, 164, 0, 86), t8keys_p334, 1, 1),
  ((44, 8, 0, 11), t8keys_p338, 24, 4),
  ((46, 13, 0, 88), t8keys_p296, 1, 1),
  ((46, 137, 0, 39), t8keys_p332, 1, 0),
  ((48, 20, 4, 84), t8keys_p431, 4, 0),
  ((48, 80, 0, 59), ([] : List ℕ), 0, 0),
  ((49, 84, 0, 53), t8keys_p451, 6, 0),
  ((55, 17, 16, 36), ([] : List ℕ), 0, 0),
  ((55, 129, 0, 56), ([] : List ℕ), 0, 0),
  ((56, 247, 4, 65), t8keys_p520, 3, 0),
  ((57, 127, 16, 71), ([] : List ℕ), 0, 0),
  ((57, 191, 1, 60), ([] : List ℕ), 0, 0),
  ((57, 239, 64, 70), t8keys_p542, 9, 0),
  ((57, 255, 34, 32), t8keys_p585, 6, 0),
  ((58, 191, 32, 84), t8keys_p622, 4, 0),
  ((61, 2, 0, 13), t8keys_p626, 57, 12),
  ((61, 16, 16, 3), t8keys_p638, 471, 173),
  ((61, 223, 0, 10), t8keys_p676, 9, 0),
  ((61, 255, 64, 3), t8keys_p701, 471, 173),
  ((61, 255, 6, 27), t8keys_p705, 2, 0),
  ((61, 255, 144, 25), t8keys_p716, 7, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_17_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 44) (survivorCellGroups8.getD 52 []) t8keys_p17 [.cells 0 4] = true := by
  decide +kernel

private theorem p_17_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 44) t8keys_p17 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_17_ok :
    PartRawOK (12, 44, 0, 52) t8keys_p17 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard2_ok.v_p17 t8keys_shard2_ok.l_p17 (by decide +kernel)
    (by decide +kernel) p_17_pb0
    (by rw [t8keys_shard2_ok.l_p17]; decide +kernel) p_17_cb0

private theorem p_24_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 50) (survivorCellGroups8.getD 45 []) t8keys_p24 [.cells 0 3] = true := by
  decide +kernel

private theorem p_24_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 50) t8keys_p24 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_24_ok :
    PartRawOK (13, 50, 0, 45) t8keys_p24 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard7_ok.v_p24 t8keys_shard7_ok.l_p24 (by decide +kernel)
    (by decide +kernel) p_24_pb0
    (by rw [t8keys_shard7_ok.l_p24]; decide +kernel) p_24_cb0

private theorem p_39_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 44) (survivorCellGroups8.getD 58 []) t8keys_p39 [.cells 0 3] = true := by
  decide +kernel

private theorem p_39_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 44) t8keys_p39 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_39_ok :
    PartRawOK (17, 44, 0, 58) t8keys_p39 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard1_ok.v_p39 t8keys_shard1_ok.l_p39 (by decide +kernel)
    (by decide +kernel) p_39_pb0
    (by rw [t8keys_shard1_ok.l_p39]; decide +kernel) p_39_cb0

private theorem p_57_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_21 (bitsOf8 35) (survivorCellGroups8.getD 77 []) t8keys_p57 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_57_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 35) t8keys_p57 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_57_ok :
    PartRawOK (21, 35, 2, 77) t8keys_p57 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p57 t8keys_shard6_ok.l_p57 (by decide +kernel)
    (by decide +kernel) p_57_pb0
    (by rw [t8keys_shard6_ok.l_p57]; decide +kernel) p_57_cb0

private theorem p_91_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 21) (survivorCellGroups8.getD 89 []) t8keys_p21 [.cells 0 3] = true := by
  decide +kernel

private theorem p_91_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 21) t8keys_p21 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_91_ok :
    PartRawOK (31, 21, 0, 89) t8keys_p21 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard2_ok.v_p21 t8keys_shard2_ok.l_p21 (by decide +kernel)
    (by decide +kernel) p_91_pb0
    (by rw [t8keys_shard2_ok.l_p21]; decide +kernel) p_91_cb0

private theorem p_120_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 207) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_120_ok :
    PartRawOK (33, 207, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_120_pb0
    rfl rfl

private theorem p_147_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_34 (bitsOf8 144) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_147_ok :
    PartRawOK (34, 144, 128, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_147_pb0
    rfl rfl

private theorem p_155_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 237) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_155_ok :
    PartRawOK (34, 237, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_155_pb0
    rfl rfl

private theorem p_161_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_34 (bitsOf8 253) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_161_ok :
    PartRawOK (34, 253, 32, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_161_pb0
    rfl rfl

private theorem p_165_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 21) (survivorCellGroups8.getD 89 []) t8keys_p21 [.cells 0 3] = true := by
  decide +kernel

private theorem p_165_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 21) t8keys_p21 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_165_ok :
    PartRawOK (35, 21, 0, 89) t8keys_p21 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard2_ok.v_p21 t8keys_shard2_ok.l_p21 (by decide +kernel)
    (by decide +kernel) p_165_pb0
    (by rw [t8keys_shard2_ok.l_p21]; decide +kernel) p_165_cb0

private theorem p_203_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 52) (survivorCellGroups8.getD 87 []) t8keys_p25 [.cells 0 2] = true := by
  decide +kernel

private theorem p_203_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 52) t8keys_p25 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_203_ok :
    PartRawOK (38, 52, 0, 87) t8keys_p25 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard1_ok.v_p25 t8keys_shard1_ok.l_p25 (by decide +kernel)
    (by decide +kernel) p_203_pb0
    (by rw [t8keys_shard1_ok.l_p25]; decide +kernel) p_203_cb0

private theorem p_216_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 33) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_216_ok :
    PartRawOK (39, 33, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_216_pb0
    rfl rfl

private theorem p_224_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 223) (survivorCellGroups8.getD 15 []) t8keys_p224 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_224_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 223) t8keys_p224 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_224_ok :
    PartRawOK (39, 223, 0, 15) t8keys_p224 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard5_ok.v_p224 t8keys_shard5_ok.l_p224 (by decide +kernel)
    (by decide +kernel) p_224_pb0
    (by rw [t8keys_shard5_ok.l_p224]; decide +kernel) p_224_cb0

private theorem p_243_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_40 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p243 [.cells 0 8] = true := by
  decide +kernel

private theorem p_243_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 191) t8keys_p243 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_243_ok :
    PartRawOK (40, 191, 8, 74) t8keys_p243 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard6_ok.v_p243 t8keys_shard6_ok.l_p243 (by decide +kernel)
    (by decide +kernel) p_243_pb0
    (by rw [t8keys_shard6_ok.l_p243]; decide +kernel) p_243_cb0

private theorem p_249_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 223) (survivorCellGroups8.getD 19 []) t8keys_p249 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_249_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 223) t8keys_p249 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_249_ok :
    PartRawOK (40, 223, 0, 19) t8keys_p249 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard0_ok.v_p249 t8keys_shard0_ok.l_p249 (by decide +kernel)
    (by decide +kernel) p_249_pb0
    (by rw [t8keys_shard0_ok.l_p249]; decide +kernel) p_249_cb0

private theorem p_286_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_42 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p225 [.cells 0 8] = true := by
  decide +kernel

private theorem p_286_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 223) t8keys_p225 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_286_ok :
    PartRawOK (42, 223, 1, 74) t8keys_p225 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard1_ok.v_p225 t8keys_shard1_ok.l_p225 (by decide +kernel)
    (by decide +kernel) p_286_pb0
    (by rw [t8keys_shard1_ok.l_p225]; decide +kernel) p_286_cb0

private theorem p_291_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 7) (survivorCellGroups8.getD 86 []) t8keys_p291 [.cells 0 1] = true := by
  decide +kernel

private theorem p_291_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 7) t8keys_p291 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_291_ok :
    PartRawOK (43, 7, 0, 86) t8keys_p291 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p291 t8keys_shard4_ok.l_p291 (by decide +kernel)
    (by decide +kernel) p_291_pb0
    (by rw [t8keys_shard4_ok.l_p291]; decide +kernel) p_291_cb0

private theorem p_292_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_43 (bitsOf8 7) (survivorCellGroups8.getD 93 []) t8keys_p292 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_292_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 7) t8keys_p292 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_292_ok :
    PartRawOK (43, 7, 2, 93) t8keys_p292 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p292 t8keys_shard3_ok.l_p292 (by decide +kernel)
    (by decide +kernel) p_292_pb0
    (by rw [t8keys_shard3_ok.l_p292]; decide +kernel) p_292_cb0

private theorem p_317_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_43 (bitsOf8 44) (survivorCellGroups8.getD 90 []) t8keys_p317 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_317_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 44) t8keys_p317 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_317_ok :
    PartRawOK (43, 44, 8, 90) t8keys_p317 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p317 t8keys_shard2_ok.l_p317 (by decide +kernel)
    (by decide +kernel) p_317_pb0
    (by rw [t8keys_shard2_ok.l_p317]; decide +kernel) p_317_cb0

private theorem p_334_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 164) (survivorCellGroups8.getD 86 []) t8keys_p334 [.cells 0 1] = true := by
  decide +kernel

private theorem p_334_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 164) t8keys_p334 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_334_ok :
    PartRawOK (43, 164, 0, 86) t8keys_p334 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p334 t8keys_shard3_ok.l_p334 (by decide +kernel)
    (by decide +kernel) p_334_pb0
    (by rw [t8keys_shard3_ok.l_p334]; decide +kernel) p_334_cb0

private theorem p_338_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 8) (survivorCellGroups8.getD 11 []) t8keys_p338 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_338_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_44 (bitsOf8 8) t8keys_p338 [(0, 24)] = true := by
  decide +kernel

private theorem p_part_338_ok :
    PartRawOK (44, 8, 0, 11) t8keys_p338 24 4 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 24)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    t8keys_shard1_ok.v_p338 t8keys_shard1_ok.l_p338 (by decide +kernel)
    (by decide +kernel) p_338_pb0
    (by rw [t8keys_shard1_ok.l_p338]; decide +kernel) p_338_cb0

private theorem p_369_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 13) (survivorCellGroups8.getD 88 []) t8keys_p296 [.cells 0 2] = true := by
  decide +kernel

private theorem p_369_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 13) t8keys_p296 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_369_ok :
    PartRawOK (46, 13, 0, 88) t8keys_p296 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p296 t8keys_shard6_ok.l_p296 (by decide +kernel)
    (by decide +kernel) p_369_pb0
    (by rw [t8keys_shard6_ok.l_p296]; decide +kernel) p_369_cb0

private theorem p_406_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 137) (survivorCellGroups8.getD 39 []) t8keys_p332 [.cells 0 1] = true := by
  decide +kernel

private theorem p_406_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 137) t8keys_p332 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_406_ok :
    PartRawOK (46, 137, 0, 39) t8keys_p332 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p332 t8keys_shard2_ok.l_p332 (by decide +kernel)
    (by decide +kernel) p_406_pb0
    (by rw [t8keys_shard2_ok.l_p332]; decide +kernel) p_406_cb0

private theorem p_431_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 4) t8Trees_48 (bitsOf8 20) (survivorCellGroups8.getD 84 []) t8keys_p431 [.cells 0 8] = true := by
  decide +kernel

private theorem p_431_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 20) t8keys_p431 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_431_ok :
    PartRawOK (48, 20, 4, 84) t8keys_p431 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard7_ok.v_p431 t8keys_shard7_ok.l_p431 (by decide +kernel)
    (by decide +kernel) p_431_pb0
    (by rw [t8keys_shard7_ok.l_p431]; decide +kernel) p_431_cb0

private theorem p_438_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 80) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_438_ok :
    PartRawOK (48, 80, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_438_pb0
    rfl rfl

private theorem p_451_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 84) (survivorCellGroups8.getD 53 []) t8keys_p451 [.cells 0 4] = true := by
  decide +kernel

private theorem p_451_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 84) t8keys_p451 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_451_ok :
    PartRawOK (49, 84, 0, 53) t8keys_p451 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard1_ok.v_p451 t8keys_shard1_ok.l_p451 (by decide +kernel)
    (by decide +kernel) p_451_pb0
    (by rw [t8keys_shard1_ok.l_p451]; decide +kernel) p_451_cb0

private theorem p_489_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 16) t8Trees_55 (bitsOf8 17) (survivorCellGroups8.getD 36 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_489_ok :
    PartRawOK (55, 17, 16, 36) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_489_pb0
    rfl rfl

private theorem p_500_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 129) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_500_ok :
    PartRawOK (55, 129, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_500_pb0
    rfl rfl

private theorem p_520_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 65 []) t8keys_p520 [.cells 0 8] = true := by
  decide +kernel

private theorem p_520_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 247) t8keys_p520 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_520_ok :
    PartRawOK (56, 247, 4, 65) t8keys_p520 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard0_ok.v_p520 t8keys_shard0_ok.l_p520 (by decide +kernel)
    (by decide +kernel) p_520_pb0
    (by rw [t8keys_shard0_ok.l_p520]; decide +kernel) p_520_cb0

private theorem p_528_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 127) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_528_ok :
    PartRawOK (57, 127, 16, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_528_pb0
    rfl rfl

private theorem p_530_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 191) (survivorCellGroups8.getD 60 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_530_ok :
    PartRawOK (57, 191, 1, 60) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_530_pb0
    rfl rfl

private theorem p_542_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 70 []) t8keys_p542 [.cells 0 10, .cells 10 1] = true := by
  decide +kernel

private theorem p_542_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p542 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_542_ok :
    PartRawOK (57, 239, 64, 70) t8keys_p542 9 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 10, .cells 10 1]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard0_ok.v_p542 t8keys_shard0_ok.l_p542 (by decide +kernel)
    (by decide +kernel) p_542_pb0
    (by rw [t8keys_shard0_ok.l_p542]; decide +kernel) p_542_cb0

private theorem p_585_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 34) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 32 []) t8keys_p585 [.cells 0 3] = true := by
  decide +kernel

private theorem p_585_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p585 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_585_ok :
    PartRawOK (57, 255, 34, 32) t8keys_p585 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p585 t8keys_shard3_ok.l_p585 (by decide +kernel)
    (by decide +kernel) p_585_pb0
    (by rw [t8keys_shard3_ok.l_p585]; decide +kernel) p_585_cb0

private theorem p_622_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 32) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p622 [.cells 0 8] = true := by
  decide +kernel

private theorem p_622_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p622 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_622_ok :
    PartRawOK (58, 191, 32, 84) t8keys_p622 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard2_ok.v_p622 t8keys_shard2_ok.l_p622 (by decide +kernel)
    (by decide +kernel) p_622_pb0
    (by rw [t8keys_shard2_ok.l_p622]; decide +kernel) p_622_cb0

private theorem p_626_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 2) (survivorCellGroups8.getD 13 []) t8keys_p626 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_626_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 2) t8keys_p626 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_626_ok :
    PartRawOK (61, 2, 0, 13) t8keys_p626 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p626 t8keys_shard5_ok.l_p626 (by decide +kernel)
    (by decide +kernel) p_626_pb0
    (by rw [t8keys_shard5_ok.l_p626]; decide +kernel) p_626_cb0

private theorem p_638_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 16) (survivorCellGroups8.getD 3 []) t8keys_p638 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_638_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 16) t8keys_p638 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_638_ok :
    PartRawOK (61, 16, 16, 3) t8keys_p638 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p638 t8keys_shard1_ok.l_p638 (by decide +kernel)
    (by decide +kernel) p_638_pb0
    (by rw [t8keys_shard1_ok.l_p638]; decide +kernel) p_638_cb0

private theorem p_676_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 223) (survivorCellGroups8.getD 10 []) t8keys_p676 [.cells 0 7] = true := by
  decide +kernel

private theorem p_676_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 223) t8keys_p676 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_676_ok :
    PartRawOK (61, 223, 0, 10) t8keys_p676 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard3_ok.v_p676 t8keys_shard3_ok.l_p676 (by decide +kernel)
    (by decide +kernel) p_676_pb0
    (by rw [t8keys_shard3_ok.l_p676]; decide +kernel) p_676_cb0

private theorem p_701_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 3 []) t8keys_p701 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_701_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p701 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_701_ok :
    PartRawOK (61, 255, 64, 3) t8keys_p701 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p701 t8keys_shard5_ok.l_p701 (by decide +kernel)
    (by decide +kernel) p_701_pb0
    (by rw [t8keys_shard5_ok.l_p701]; decide +kernel) p_701_cb0

private theorem p_705_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 6) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p705 [.cells 0 4] = true := by
  decide +kernel

private theorem p_705_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p705 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_705_ok :
    PartRawOK (61, 255, 6, 27) t8keys_p705 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p705 t8keys_shard0_ok.l_p705 (by decide +kernel)
    (by decide +kernel) p_705_pb0
    (by rw [t8keys_shard0_ok.l_p705]; decide +kernel) p_705_cb0

private theorem p_716_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 144) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 25 []) t8keys_p716 [.cells 0 7] = true := by
  decide +kernel

private theorem p_716_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p716 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_716_ok :
    PartRawOK (61, 255, 144, 25) t8keys_p716 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p716 t8keys_shard2_ok.l_p716 (by decide +kernel)
    (by decide +kernel) p_716_pb0
    (by rw [t8keys_shard2_ok.l_p716]; decide +kernel) p_716_cb0

theorem t8_shard_33_ok :
    ∀ e ∈ t8ShardEntries_33, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_33, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_17_ok
  · exact p_part_24_ok
  · exact p_part_39_ok
  · exact p_part_57_ok
  · exact p_part_91_ok
  · exact p_part_120_ok
  · exact p_part_147_ok
  · exact p_part_155_ok
  · exact p_part_161_ok
  · exact p_part_165_ok
  · exact p_part_203_ok
  · exact p_part_216_ok
  · exact p_part_224_ok
  · exact p_part_243_ok
  · exact p_part_249_ok
  · exact p_part_286_ok
  · exact p_part_291_ok
  · exact p_part_292_ok
  · exact p_part_317_ok
  · exact p_part_334_ok
  · exact p_part_338_ok
  · exact p_part_369_ok
  · exact p_part_406_ok
  · exact p_part_431_ok
  · exact p_part_438_ok
  · exact p_part_451_ok
  · exact p_part_489_ok
  · exact p_part_500_ok
  · exact p_part_520_ok
  · exact p_part_528_ok
  · exact p_part_530_ok
  · exact p_part_542_ok
  · exact p_part_585_ok
  · exact p_part_622_ok
  · exact p_part_626_ok
  · exact p_part_638_ok
  · exact p_part_676_ok
  · exact p_part_701_ok
  · exact p_part_705_ok
  · exact p_part_716_ok

end Sweep
end KnotVolume
