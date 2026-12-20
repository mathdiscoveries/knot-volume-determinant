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

def t8ShardMeta_28 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((5, 25, 0, 18), 7, 0),
  ((12, 52, 0, 52), 7, 0),
  ((13, 21, 0, 45), 5, 0),
  ((14, 50, 0, 45), 5, 0),
  ((17, 56, 0, 58), 6, 0),
  ((20, 81, 0, 44), 5, 0),
  ((33, 223, 4, 67), 0, 0),
  ((33, 237, 0, 50), 0, 0),
  ((35, 11, 0, 89), 5, 5),
  ((37, 5, 0, 56), 0, 0),
  ((37, 6, 2, 82), 1, 0),
  ((37, 12, 4, 36), 0, 0),
  ((38, 35, 0, 87), 5, 5),
  ((39, 222, 0, 50), 0, 0),
  ((40, 191, 2, 75), 3, 0),
  ((41, 223, 0, 19), 116, 20),
  ((42, 191, 4, 75), 3, 0),
  ((42, 207, 0, 54), 0, 0),
  ((43, 21, 0, 86), 1, 1),
  ((43, 41, 32, 90), 63, 24),
  ((44, 18, 0, 42), 0, 0),
  ((46, 44, 4, 94), 105, 62),
  ((46, 168, 128, 91), 97, 40),
  ((46, 176, 0, 39), 1, 0),
  ((48, 18, 0, 59), 0, 0),
  ((48, 48, 32, 84), 4, 0),
  ((56, 123, 0, 49), 0, 0),
  ((56, 247, 1, 65), 3, 0),
  ((57, 247, 0, 17), 69, 19),
  ((57, 251, 32, 81), 0, 0),
  ((57, 254, 8, 69), 13, 0),
  ((57, 255, 8, 6), 1158, 345),
  ((58, 189, 0, 59), 0, 0),
  ((61, 1, 0, 13), 57, 12),
  ((61, 17, 16, 64), 0, 0),
  ((61, 66, 66, 26), 1, 0),
  ((61, 96, 32, 63), 0, 0),
  ((61, 128, 0, 10), 9, 0),
  ((61, 255, 40, 27), 2, 0)
]

def t8ShardEntries_28 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((5, 25, 0, 18), t8keys_p0, 7, 0),
  ((12, 52, 0, 52), t8keys_p12, 7, 0),
  ((13, 21, 0, 45), t8keys_p21, 5, 0),
  ((14, 50, 0, 45), t8keys_p30, 5, 0),
  ((17, 56, 0, 58), t8keys_p41, 6, 0),
  ((20, 81, 0, 44), t8keys_p43, 5, 0),
  ((33, 223, 4, 67), ([] : List ℕ), 0, 0),
  ((33, 237, 0, 50), ([] : List ℕ), 0, 0),
  ((35, 11, 0, 89), t8keys_p162, 5, 5),
  ((37, 5, 0, 56), ([] : List ℕ), 0, 0),
  ((37, 6, 2, 82), t8keys_p182, 1, 0),
  ((37, 12, 4, 36), ([] : List ℕ), 0, 0),
  ((38, 35, 0, 87), t8keys_p22, 5, 5),
  ((39, 222, 0, 50), ([] : List ℕ), 0, 0),
  ((40, 191, 2, 75), t8keys_p241, 3, 0),
  ((41, 223, 0, 19), t8keys_p267, 116, 20),
  ((42, 191, 4, 75), t8keys_p242, 3, 0),
  ((42, 207, 0, 54), ([] : List ℕ), 0, 0),
  ((43, 21, 0, 86), t8keys_p299, 1, 1),
  ((43, 41, 32, 90), t8keys_p312, 63, 24),
  ((44, 18, 0, 42), ([] : List ℕ), 0, 0),
  ((46, 44, 4, 94), t8keys_p386, 105, 62),
  ((46, 168, 128, 91), t8keys_p411, 97, 40),
  ((46, 176, 0, 39), t8keys_p82, 1, 0),
  ((48, 18, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 48, 32, 84), t8keys_p435, 4, 0),
  ((56, 123, 0, 49), ([] : List ℕ), 0, 0),
  ((56, 247, 1, 65), t8keys_p518, 3, 0),
  ((57, 247, 0, 17), t8keys_p544, 69, 19),
  ((57, 251, 32, 81), ([] : List ℕ), 0, 0),
  ((57, 254, 8, 69), t8keys_p564, 13, 0),
  ((57, 255, 8, 6), t8keys_p572, 1158, 345),
  ((58, 189, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 1, 0, 13), t8keys_p624, 57, 12),
  ((61, 17, 16, 64), ([] : List ℕ), 0, 0),
  ((61, 66, 66, 26), t8keys_p656, 1, 0),
  ((61, 96, 32, 63), ([] : List ℕ), 0, 0),
  ((61, 128, 0, 10), t8keys_p669, 9, 0),
  ((61, 255, 40, 27), t8keys_p712, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_0_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_5 (bitsOf8 25) (survivorCellGroups8.getD 18 []) t8keys_p0 [.cells 0 4] = true := by
  decide +kernel

private theorem p_0_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_5 (bitsOf8 25) t8keys_p0 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_0_ok :
    PartRawOK (5, 25, 0, 18) t8keys_p0 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_5 t8_trees_ok.nerve_5
    (by decide +kernel)
    t8keys_shard0_ok.v_p0 t8keys_shard0_ok.l_p0 (by decide +kernel)
    (by decide +kernel) p_0_pb0
    (by rw [t8keys_shard0_ok.l_p0]; decide +kernel) p_0_cb0

private theorem p_19_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 52) (survivorCellGroups8.getD 52 []) t8keys_p12 [.cells 0 4] = true := by
  decide +kernel

private theorem p_19_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 52) t8keys_p12 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_19_ok :
    PartRawOK (12, 52, 0, 52) t8keys_p12 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard5_ok.v_p12 t8keys_shard5_ok.l_p12 (by decide +kernel)
    (by decide +kernel) p_19_pb0
    (by rw [t8keys_shard5_ok.l_p12]; decide +kernel) p_19_cb0

private theorem p_21_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 21) (survivorCellGroups8.getD 45 []) t8keys_p21 [.cells 0 3] = true := by
  decide +kernel

private theorem p_21_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 21) t8keys_p21 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_21_ok :
    PartRawOK (13, 21, 0, 45) t8keys_p21 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard2_ok.v_p21 t8keys_shard2_ok.l_p21 (by decide +kernel)
    (by decide +kernel) p_21_pb0
    (by rw [t8keys_shard2_ok.l_p21]; decide +kernel) p_21_cb0

private theorem p_30_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 50) (survivorCellGroups8.getD 45 []) t8keys_p30 [.cells 0 3] = true := by
  decide +kernel

private theorem p_30_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 50) t8keys_p30 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_30_ok :
    PartRawOK (14, 50, 0, 45) t8keys_p30 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard4_ok.v_p30 t8keys_shard4_ok.l_p30 (by decide +kernel)
    (by decide +kernel) p_30_pb0
    (by rw [t8keys_shard4_ok.l_p30]; decide +kernel) p_30_cb0

private theorem p_41_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 56) (survivorCellGroups8.getD 58 []) t8keys_p41 [.cells 0 3] = true := by
  decide +kernel

private theorem p_41_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 56) t8keys_p41 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_41_ok :
    PartRawOK (17, 56, 0, 58) t8keys_p41 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard5_ok.v_p41 t8keys_shard5_ok.l_p41 (by decide +kernel)
    (by decide +kernel) p_41_pb0
    (by rw [t8keys_shard5_ok.l_p41]; decide +kernel) p_41_cb0

private theorem p_43_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 81) (survivorCellGroups8.getD 44 []) t8keys_p43 [.cells 0 4] = true := by
  decide +kernel

private theorem p_43_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 81) t8keys_p43 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_43_ok :
    PartRawOK (20, 81, 0, 44) t8keys_p43 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard1_ok.v_p43 t8keys_shard1_ok.l_p43 (by decide +kernel)
    (by decide +kernel) p_43_pb0
    (by rw [t8keys_shard1_ok.l_p43]; decide +kernel) p_43_cb0

private theorem p_124_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_33 (bitsOf8 223) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_124_ok :
    PartRawOK (33, 223, 4, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_124_pb0
    rfl rfl

private theorem p_127_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 237) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_127_ok :
    PartRawOK (33, 237, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_127_pb0
    rfl rfl

private theorem p_162_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 11) (survivorCellGroups8.getD 89 []) t8keys_p162 [.cells 0 3] = true := by
  decide +kernel

private theorem p_162_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 11) t8keys_p162 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_162_ok :
    PartRawOK (35, 11, 0, 89) t8keys_p162 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard7_ok.v_p162 t8keys_shard7_ok.l_p162 (by decide +kernel)
    (by decide +kernel) p_162_pb0
    (by rw [t8keys_shard7_ok.l_p162]; decide +kernel) p_162_cb0

private theorem p_179_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 5) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_179_ok :
    PartRawOK (37, 5, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_179_pb0
    rfl rfl

private theorem p_182_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 2) t8Trees_37 (bitsOf8 6) (survivorCellGroups8.getD 82 []) t8keys_p182 [.cells 0 8] = true := by
  decide +kernel

private theorem p_182_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 6) t8keys_p182 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_182_ok :
    PartRawOK (37, 6, 2, 82) t8keys_p182 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard5_ok.v_p182 t8keys_shard5_ok.l_p182 (by decide +kernel)
    (by decide +kernel) p_182_pb0
    (by rw [t8keys_shard5_ok.l_p182]; decide +kernel) p_182_cb0

private theorem p_188_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 4) t8Trees_37 (bitsOf8 12) (survivorCellGroups8.getD 36 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_188_ok :
    PartRawOK (37, 12, 4, 36) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_188_pb0
    rfl rfl

private theorem p_200_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 35) (survivorCellGroups8.getD 87 []) t8keys_p22 [.cells 0 2] = true := by
  decide +kernel

private theorem p_200_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 35) t8keys_p22 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_200_ok :
    PartRawOK (38, 35, 0, 87) t8keys_p22 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard4_ok.v_p22 t8keys_shard4_ok.l_p22 (by decide +kernel)
    (by decide +kernel) p_200_pb0
    (by rw [t8keys_shard4_ok.l_p22]; decide +kernel) p_200_cb0

private theorem p_223_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 222) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_223_ok :
    PartRawOK (39, 222, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_223_pb0
    rfl rfl

private theorem p_241_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_40 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p241 [.cells 0 8] = true := by
  decide +kernel

private theorem p_241_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 191) t8keys_p241 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_241_ok :
    PartRawOK (40, 191, 2, 75) t8keys_p241 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard4_ok.v_p241 t8keys_shard4_ok.l_p241 (by decide +kernel)
    (by decide +kernel) p_241_pb0
    (by rw [t8keys_shard4_ok.l_p241]; decide +kernel) p_241_cb0

private theorem p_267_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 223) (survivorCellGroups8.getD 19 []) t8keys_p267 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_267_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 223) t8keys_p267 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_267_ok :
    PartRawOK (41, 223, 0, 19) t8keys_p267 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard3_ok.v_p267 t8keys_shard3_ok.l_p267 (by decide +kernel)
    (by decide +kernel) p_267_pb0
    (by rw [t8keys_shard3_ok.l_p267]; decide +kernel) p_267_cb0

private theorem p_279_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_42 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p242 [.cells 0 8] = true := by
  decide +kernel

private theorem p_279_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 191) t8keys_p242 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_279_ok :
    PartRawOK (42, 191, 4, 75) t8keys_p242 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard5_ok.v_p242 t8keys_shard5_ok.l_p242 (by decide +kernel)
    (by decide +kernel) p_279_pb0
    (by rw [t8keys_shard5_ok.l_p242]; decide +kernel) p_279_cb0

private theorem p_281_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 207) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_281_ok :
    PartRawOK (42, 207, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_281_pb0
    rfl rfl

private theorem p_299_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 21) (survivorCellGroups8.getD 86 []) t8keys_p299 [.cells 0 1] = true := by
  decide +kernel

private theorem p_299_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 21) t8keys_p299 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_299_ok :
    PartRawOK (43, 21, 0, 86) t8keys_p299 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p299 t8keys_shard7_ok.l_p299 (by decide +kernel)
    (by decide +kernel) p_299_pb0
    (by rw [t8keys_shard7_ok.l_p299]; decide +kernel) p_299_cb0

private theorem p_312_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_43 (bitsOf8 41) (survivorCellGroups8.getD 90 []) t8keys_p312 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_312_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 41) t8keys_p312 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_312_ok :
    PartRawOK (43, 41, 32, 90) t8keys_p312 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p312 t8keys_shard1_ok.l_p312 (by decide +kernel)
    (by decide +kernel) p_312_pb0
    (by rw [t8keys_shard1_ok.l_p312]; decide +kernel) p_312_cb0

private theorem p_342_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 18) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_342_ok :
    PartRawOK (44, 18, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_342_pb0
    rfl rfl

private theorem p_386_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_46 (bitsOf8 44) (survivorCellGroups8.getD 94 []) t8keys_p386 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_386_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 44) t8keys_p386 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_386_ok :
    PartRawOK (46, 44, 4, 94) t8keys_p386 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard4_ok.v_p386 t8keys_shard4_ok.l_p386 (by decide +kernel)
    (by decide +kernel) p_386_pb0
    (by rw [t8keys_shard4_ok.l_p386]; decide +kernel) p_386_cb0

private theorem p_411_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_46 (bitsOf8 168) (survivorCellGroups8.getD 91 []) t8keys_p411 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_411_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 168) t8keys_p411 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_411_ok :
    PartRawOK (46, 168, 128, 91) t8keys_p411 97 40 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p411 t8keys_shard6_ok.l_p411 (by decide +kernel)
    (by decide +kernel) p_411_pb0
    (by rw [t8keys_shard6_ok.l_p411]; decide +kernel) p_411_cb0

private theorem p_412_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 176) (survivorCellGroups8.getD 39 []) t8keys_p82 [.cells 0 1] = true := by
  decide +kernel

private theorem p_412_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 176) t8keys_p82 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_412_ok :
    PartRawOK (46, 176, 0, 39) t8keys_p82 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p82 t8keys_shard3_ok.l_p82 (by decide +kernel)
    (by decide +kernel) p_412_pb0
    (by rw [t8keys_shard3_ok.l_p82]; decide +kernel) p_412_cb0

private theorem p_428_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 18) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_428_ok :
    PartRawOK (48, 18, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_428_pb0
    rfl rfl

private theorem p_435_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 32) t8Trees_48 (bitsOf8 48) (survivorCellGroups8.getD 84 []) t8keys_p435 [.cells 0 8] = true := by
  decide +kernel

private theorem p_435_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 48) t8keys_p435 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_435_ok :
    PartRawOK (48, 48, 32, 84) t8keys_p435 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard2_ok.v_p435 t8keys_shard2_ok.l_p435 (by decide +kernel)
    (by decide +kernel) p_435_pb0
    (by rw [t8keys_shard2_ok.l_p435]; decide +kernel) p_435_cb0

private theorem p_505_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 123) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_505_ok :
    PartRawOK (56, 123, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_505_pb0
    rfl rfl

private theorem p_518_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 65 []) t8keys_p518 [.cells 0 8] = true := by
  decide +kernel

private theorem p_518_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 247) t8keys_p518 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_518_ok :
    PartRawOK (56, 247, 1, 65) t8keys_p518 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard1_ok.v_p518 t8keys_shard1_ok.l_p518 (by decide +kernel)
    (by decide +kernel) p_518_pb0
    (by rw [t8keys_shard1_ok.l_p518]; decide +kernel) p_518_cb0

private theorem p_544_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 247) (survivorCellGroups8.getD 17 []) t8keys_p544 [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1] = true := by
  decide +kernel

private theorem p_544_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 247) t8keys_p544 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_544_ok :
    PartRawOK (57, 247, 0, 17) t8keys_p544 69 19 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p544 t8keys_shard1_ok.l_p544 (by decide +kernel)
    (by decide +kernel) p_544_pb0
    (by rw [t8keys_shard1_ok.l_p544]; decide +kernel) p_544_cb0

private theorem p_554_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 81 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_554_ok :
    PartRawOK (57, 251, 32, 81) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_554_pb0
    rfl rfl

private theorem p_564_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 69 []) t8keys_p564 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_564_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p564 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_564_ok :
    PartRawOK (57, 254, 8, 69) t8keys_p564 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p564 t8keys_shard6_ok.l_p564 (by decide +kernel)
    (by decide +kernel) p_564_pb0
    (by rw [t8keys_shard6_ok.l_p564]; decide +kernel) p_564_cb0

private theorem p_572_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p572 [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] = true := by
  decide +kernel

private theorem p_572_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p572 [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] = true := by
  decide +kernel

private theorem p_572_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p572 [.cells 35 14, .cells 49 8] = true := by
  decide +kernel

private theorem p_572_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p572 [(0, 1142), (1142, 16)] = true := by
  decide +kernel

private theorem p_part_572_ok :
    PartRawOK (57, 255, 8, 6) t8keys_p572 1158 345 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8]) (cchunks := [(0, 1142), (1142, 16)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p572 t8keys_shard2_ok.l_p572 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8] : List PlaceChunk) = [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] ++ [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] ++ [.cells 35 14, .cells 49 8] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_572_pb0, p_572_pb1, p_572_pb2, Bool.and_self])
    (by rw [t8keys_shard2_ok.l_p572]; decide +kernel) p_572_cb0

private theorem p_614_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 189) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_614_ok :
    PartRawOK (58, 189, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_614_pb0
    rfl rfl

private theorem p_624_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 1) (survivorCellGroups8.getD 13 []) t8keys_p624 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_624_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 1) t8keys_p624 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_624_ok :
    PartRawOK (61, 1, 0, 13) t8keys_p624 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p624 t8keys_shard7_ok.l_p624 (by decide +kernel)
    (by decide +kernel) p_624_pb0
    (by rw [t8keys_shard7_ok.l_p624]; decide +kernel) p_624_cb0

private theorem p_639_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 17) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_639_ok :
    PartRawOK (61, 17, 16, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_639_pb0
    rfl rfl

private theorem p_656_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 66) t8Trees_61 (bitsOf8 66) (survivorCellGroups8.getD 26 []) t8keys_p656 [.cells 0 2] = true := by
  decide +kernel

private theorem p_656_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 66) t8keys_p656 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_656_ok :
    PartRawOK (61, 66, 66, 26) t8keys_p656 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p656 t8keys_shard1_ok.l_p656 (by decide +kernel)
    (by decide +kernel) p_656_pb0
    (by rw [t8keys_shard1_ok.l_p656]; decide +kernel) p_656_cb0

private theorem p_661_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 96) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_661_ok :
    PartRawOK (61, 96, 32, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_661_pb0
    rfl rfl

private theorem p_669_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 128) (survivorCellGroups8.getD 10 []) t8keys_p669 [.cells 0 7] = true := by
  decide +kernel

private theorem p_669_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 128) t8keys_p669 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_669_ok :
    PartRawOK (61, 128, 0, 10) t8keys_p669 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p669 t8keys_shard7_ok.l_p669 (by decide +kernel)
    (by decide +kernel) p_669_pb0
    (by rw [t8keys_shard7_ok.l_p669]; decide +kernel) p_669_cb0

private theorem p_712_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 40) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p712 [.cells 0 4] = true := by
  decide +kernel

private theorem p_712_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p712 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_712_ok :
    PartRawOK (61, 255, 40, 27) t8keys_p712 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard3_ok.v_p712 t8keys_shard3_ok.l_p712 (by decide +kernel)
    (by decide +kernel) p_712_pb0
    (by rw [t8keys_shard3_ok.l_p712]; decide +kernel) p_712_cb0

theorem t8_shard_28_ok :
    ∀ e ∈ t8ShardEntries_28, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_28, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_0_ok
  · exact p_part_19_ok
  · exact p_part_21_ok
  · exact p_part_30_ok
  · exact p_part_41_ok
  · exact p_part_43_ok
  · exact p_part_124_ok
  · exact p_part_127_ok
  · exact p_part_162_ok
  · exact p_part_179_ok
  · exact p_part_182_ok
  · exact p_part_188_ok
  · exact p_part_200_ok
  · exact p_part_223_ok
  · exact p_part_241_ok
  · exact p_part_267_ok
  · exact p_part_279_ok
  · exact p_part_281_ok
  · exact p_part_299_ok
  · exact p_part_312_ok
  · exact p_part_342_ok
  · exact p_part_386_ok
  · exact p_part_411_ok
  · exact p_part_412_ok
  · exact p_part_428_ok
  · exact p_part_435_ok
  · exact p_part_505_ok
  · exact p_part_518_ok
  · exact p_part_544_ok
  · exact p_part_554_ok
  · exact p_part_564_ok
  · exact p_part_572_ok
  · exact p_part_614_ok
  · exact p_part_624_ok
  · exact p_part_639_ok
  · exact p_part_656_ok
  · exact p_part_661_ok
  · exact p_part_669_ok
  · exact p_part_712_ok

end Sweep
end KnotVolume
