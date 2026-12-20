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

def t8ShardMeta_27 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((6, 28, 0, 23), 6, 0),
  ((11, 25, 0, 52), 7, 0),
  ((13, 35, 0, 45), 5, 0),
  ((14, 52, 0, 45), 5, 0),
  ((30, 13, 0, 58), 6, 0),
  ((33, 10, 0, 50), 0, 0),
  ((33, 253, 4, 67), 0, 0),
  ((34, 40, 0, 50), 0, 0),
  ((34, 223, 2, 34), 0, 0),
  ((35, 13, 0, 89), 5, 5),
  ((37, 9, 1, 82), 1, 0),
  ((37, 12, 8, 36), 0, 0),
  ((37, 68, 0, 56), 0, 0),
  ((38, 37, 0, 87), 5, 5),
  ((40, 191, 4, 75), 3, 0),
  ((41, 191, 0, 19), 116, 20),
  ((42, 187, 0, 47), 0, 0),
  ((42, 191, 16, 74), 3, 0),
  ((42, 222, 0, 46), 0, 0),
  ((43, 100, 0, 86), 1, 1),
  ((43, 168, 128, 93), 94, 54),
  ((45, 67, 0, 53), 6, 0),
  ((46, 42, 2, 94), 105, 62),
  ((46, 49, 32, 92), 59, 23),
  ((46, 73, 0, 85), 1, 1),
  ((46, 145, 128, 91), 97, 40),
  ((48, 48, 0, 59), 0, 0),
  ((48, 72, 64, 84), 4, 0),
  ((53, 48, 32, 62), 0, 0),
  ((53, 223, 0, 12), 21, 2),
  ((55, 18, 0, 56), 0, 0),
  ((56, 247, 2, 65), 3, 0),
  ((57, 223, 0, 17), 69, 19),
  ((57, 255, 2, 6), 1158, 345),
  ((57, 255, 40, 31), 13, 2),
  ((61, 80, 80, 27), 2, 0),
  ((61, 191, 0, 10), 9, 0),
  ((61, 239, 64, 64), 0, 0),
  ((61, 255, 24, 25), 7, 0)
]

def t8ShardEntries_27 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((6, 28, 0, 23), t8keys_p4, 6, 0),
  ((11, 25, 0, 52), t8keys_p0, 7, 0),
  ((13, 35, 0, 45), t8keys_p22, 5, 0),
  ((14, 52, 0, 45), t8keys_p31, 5, 0),
  ((30, 13, 0, 58), t8keys_p36, 6, 0),
  ((33, 10, 0, 50), ([] : List ℕ), 0, 0),
  ((33, 253, 4, 67), ([] : List ℕ), 0, 0),
  ((34, 40, 0, 50), ([] : List ℕ), 0, 0),
  ((34, 223, 2, 34), ([] : List ℕ), 0, 0),
  ((35, 13, 0, 89), t8keys_p163, 5, 5),
  ((37, 9, 1, 82), t8keys_p185, 1, 0),
  ((37, 12, 8, 36), ([] : List ℕ), 0, 0),
  ((37, 68, 0, 56), ([] : List ℕ), 0, 0),
  ((38, 37, 0, 87), t8keys_p23, 5, 5),
  ((40, 191, 4, 75), t8keys_p242, 3, 0),
  ((41, 191, 0, 19), t8keys_p258, 116, 20),
  ((42, 187, 0, 47), ([] : List ℕ), 0, 0),
  ((42, 191, 16, 74), t8keys_p262, 3, 0),
  ((42, 222, 0, 46), ([] : List ℕ), 0, 0),
  ((43, 100, 0, 86), t8keys_p326, 1, 1),
  ((43, 168, 128, 93), t8keys_p337, 94, 54),
  ((45, 67, 0, 53), t8keys_p362, 6, 0),
  ((46, 42, 2, 94), t8keys_p384, 105, 62),
  ((46, 49, 32, 92), t8keys_p390, 59, 23),
  ((46, 73, 0, 85), t8keys_p324, 1, 1),
  ((46, 145, 128, 91), t8keys_p409, 97, 40),
  ((48, 48, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 72, 64, 84), t8keys_p437, 4, 0),
  ((53, 48, 32, 62), ([] : List ℕ), 0, 0),
  ((53, 223, 0, 12), t8keys_p476, 21, 2),
  ((55, 18, 0, 56), ([] : List ℕ), 0, 0),
  ((56, 247, 2, 65), t8keys_p519, 3, 0),
  ((57, 223, 0, 17), t8keys_p532, 69, 19),
  ((57, 255, 2, 6), t8keys_p570, 1158, 345),
  ((57, 255, 40, 31), t8keys_p592, 13, 2),
  ((61, 80, 80, 27), t8keys_p660, 2, 0),
  ((61, 191, 0, 10), t8keys_p675, 9, 0),
  ((61, 239, 64, 64), ([] : List ℕ), 0, 0),
  ((61, 255, 24, 25), t8keys_p711, 7, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_4_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_6 (bitsOf8 28) (survivorCellGroups8.getD 23 []) t8keys_p4 [.cells 0 3] = true := by
  decide +kernel

private theorem p_4_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_6 (bitsOf8 28) t8keys_p4 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_4_ok :
    PartRawOK (6, 28, 0, 23) t8keys_p4 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_6 t8_trees_ok.nerve_6
    (by decide +kernel)
    t8keys_shard4_ok.v_p4 t8keys_shard4_ok.l_p4 (by decide +kernel)
    (by decide +kernel) p_4_pb0
    (by rw [t8keys_shard4_ok.l_p4]; decide +kernel) p_4_cb0

private theorem p_9_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 25) (survivorCellGroups8.getD 52 []) t8keys_p0 [.cells 0 4] = true := by
  decide +kernel

private theorem p_9_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 25) t8keys_p0 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_9_ok :
    PartRawOK (11, 25, 0, 52) t8keys_p0 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard0_ok.v_p0 t8keys_shard0_ok.l_p0 (by decide +kernel)
    (by decide +kernel) p_9_pb0
    (by rw [t8keys_shard0_ok.l_p0]; decide +kernel) p_9_cb0

private theorem p_22_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 35) (survivorCellGroups8.getD 45 []) t8keys_p22 [.cells 0 3] = true := by
  decide +kernel

private theorem p_22_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 35) t8keys_p22 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_22_ok :
    PartRawOK (13, 35, 0, 45) t8keys_p22 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard4_ok.v_p22 t8keys_shard4_ok.l_p22 (by decide +kernel)
    (by decide +kernel) p_22_pb0
    (by rw [t8keys_shard4_ok.l_p22]; decide +kernel) p_22_cb0

private theorem p_31_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 52) (survivorCellGroups8.getD 45 []) t8keys_p31 [.cells 0 3] = true := by
  decide +kernel

private theorem p_31_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 52) t8keys_p31 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_31_ok :
    PartRawOK (14, 52, 0, 45) t8keys_p31 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard6_ok.v_p31 t8keys_shard6_ok.l_p31 (by decide +kernel)
    (by decide +kernel) p_31_pb0
    (by rw [t8keys_shard6_ok.l_p31]; decide +kernel) p_31_cb0

private theorem p_84_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 13) (survivorCellGroups8.getD 58 []) t8keys_p36 [.cells 0 3] = true := by
  decide +kernel

private theorem p_84_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 13) t8keys_p36 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_84_ok :
    PartRawOK (30, 13, 0, 58) t8keys_p36 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard4_ok.v_p36 t8keys_shard4_ok.l_p36 (by decide +kernel)
    (by decide +kernel) p_84_pb0
    (by rw [t8keys_shard4_ok.l_p36]; decide +kernel) p_84_cb0

private theorem p_107_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 10) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_107_ok :
    PartRawOK (33, 10, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_107_pb0
    rfl rfl

private theorem p_130_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_33 (bitsOf8 253) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_130_ok :
    PartRawOK (33, 253, 4, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_130_pb0
    rfl rfl

private theorem p_142_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 40) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_142_ok :
    PartRawOK (34, 40, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_142_pb0
    rfl rfl

private theorem p_151_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_34 (bitsOf8 223) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_151_ok :
    PartRawOK (34, 223, 2, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_151_pb0
    rfl rfl

private theorem p_163_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 13) (survivorCellGroups8.getD 89 []) t8keys_p163 [.cells 0 3] = true := by
  decide +kernel

private theorem p_163_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 13) t8keys_p163 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_163_ok :
    PartRawOK (35, 13, 0, 89) t8keys_p163 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard1_ok.v_p163 t8keys_shard1_ok.l_p163 (by decide +kernel)
    (by decide +kernel) p_163_pb0
    (by rw [t8keys_shard1_ok.l_p163]; decide +kernel) p_163_cb0

private theorem p_185_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 1) t8Trees_37 (bitsOf8 9) (survivorCellGroups8.getD 82 []) t8keys_p185 [.cells 0 8] = true := by
  decide +kernel

private theorem p_185_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 9) t8keys_p185 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_185_ok :
    PartRawOK (37, 9, 1, 82) t8keys_p185 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard6_ok.v_p185 t8keys_shard6_ok.l_p185 (by decide +kernel)
    (by decide +kernel) p_185_pb0
    (by rw [t8keys_shard6_ok.l_p185]; decide +kernel) p_185_cb0

private theorem p_189_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 8) t8Trees_37 (bitsOf8 12) (survivorCellGroups8.getD 36 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_189_ok :
    PartRawOK (37, 12, 8, 36) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_189_pb0
    rfl rfl

private theorem p_194_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 68) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_194_ok :
    PartRawOK (37, 68, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_194_pb0
    rfl rfl

private theorem p_201_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 37) (survivorCellGroups8.getD 87 []) t8keys_p23 [.cells 0 2] = true := by
  decide +kernel

private theorem p_201_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 37) t8keys_p23 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_201_ok :
    PartRawOK (38, 37, 0, 87) t8keys_p23 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard6_ok.v_p23 t8keys_shard6_ok.l_p23 (by decide +kernel)
    (by decide +kernel) p_201_pb0
    (by rw [t8keys_shard6_ok.l_p23]; decide +kernel) p_201_cb0

private theorem p_242_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_40 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p242 [.cells 0 8] = true := by
  decide +kernel

private theorem p_242_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 191) t8keys_p242 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_242_ok :
    PartRawOK (40, 191, 4, 75) t8keys_p242 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard5_ok.v_p242 t8keys_shard5_ok.l_p242 (by decide +kernel)
    (by decide +kernel) p_242_pb0
    (by rw [t8keys_shard5_ok.l_p242]; decide +kernel) p_242_cb0

private theorem p_258_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 191) (survivorCellGroups8.getD 19 []) t8keys_p258 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_258_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 191) t8keys_p258 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_258_ok :
    PartRawOK (41, 191, 0, 19) t8keys_p258 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard1_ok.v_p258 t8keys_shard1_ok.l_p258 (by decide +kernel)
    (by decide +kernel) p_258_pb0
    (by rw [t8keys_shard1_ok.l_p258]; decide +kernel) p_258_cb0

private theorem p_273_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 187) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_273_ok :
    PartRawOK (42, 187, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_273_pb0
    rfl rfl

private theorem p_280_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_42 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p262 [.cells 0 8] = true := by
  decide +kernel

private theorem p_280_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 191) t8keys_p262 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_280_ok :
    PartRawOK (42, 191, 16, 74) t8keys_p262 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard3_ok.v_p262 t8keys_shard3_ok.l_p262 (by decide +kernel)
    (by decide +kernel) p_280_pb0
    (by rw [t8keys_shard3_ok.l_p262]; decide +kernel) p_280_cb0

private theorem p_284_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 222) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_284_ok :
    PartRawOK (42, 222, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_284_pb0
    rfl rfl

private theorem p_326_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 100) (survivorCellGroups8.getD 86 []) t8keys_p326 [.cells 0 1] = true := by
  decide +kernel

private theorem p_326_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 100) t8keys_p326 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_326_ok :
    PartRawOK (43, 100, 0, 86) t8keys_p326 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p326 t8keys_shard7_ok.l_p326 (by decide +kernel)
    (by decide +kernel) p_326_pb0
    (by rw [t8keys_shard7_ok.l_p326]; decide +kernel) p_326_cb0

private theorem p_337_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_43 (bitsOf8 168) (survivorCellGroups8.getD 93 []) t8keys_p337 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_337_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 168) t8keys_p337 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_337_ok :
    PartRawOK (43, 168, 128, 93) t8keys_p337 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p337 t8keys_shard1_ok.l_p337 (by decide +kernel)
    (by decide +kernel) p_337_pb0
    (by rw [t8keys_shard1_ok.l_p337]; decide +kernel) p_337_cb0

private theorem p_362_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 67) (survivorCellGroups8.getD 53 []) t8keys_p362 [.cells 0 4] = true := by
  decide +kernel

private theorem p_362_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 67) t8keys_p362 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_362_ok :
    PartRawOK (45, 67, 0, 53) t8keys_p362 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard3_ok.v_p362 t8keys_shard3_ok.l_p362 (by decide +kernel)
    (by decide +kernel) p_362_pb0
    (by rw [t8keys_shard3_ok.l_p362]; decide +kernel) p_362_cb0

private theorem p_384_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_46 (bitsOf8 42) (survivorCellGroups8.getD 94 []) t8keys_p384 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_384_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 42) t8keys_p384 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_384_ok :
    PartRawOK (46, 42, 2, 94) t8keys_p384 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p384 t8keys_shard3_ok.l_p384 (by decide +kernel)
    (by decide +kernel) p_384_pb0
    (by rw [t8keys_shard3_ok.l_p384]; decide +kernel) p_384_cb0

private theorem p_390_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_46 (bitsOf8 49) (survivorCellGroups8.getD 92 []) t8keys_p390 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_390_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 49) t8keys_p390 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_390_ok :
    PartRawOK (46, 49, 32, 92) t8keys_p390 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard1_ok.v_p390 t8keys_shard1_ok.l_p390 (by decide +kernel)
    (by decide +kernel) p_390_pb0
    (by rw [t8keys_shard1_ok.l_p390]; decide +kernel) p_390_cb0

private theorem p_398_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 73) (survivorCellGroups8.getD 85 []) t8keys_p324 [.cells 0 1] = true := by
  decide +kernel

private theorem p_398_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 73) t8keys_p324 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_398_ok :
    PartRawOK (46, 73, 0, 85) t8keys_p324 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p324 t8keys_shard6_ok.l_p324 (by decide +kernel)
    (by decide +kernel) p_398_pb0
    (by rw [t8keys_shard6_ok.l_p324]; decide +kernel) p_398_cb0

private theorem p_409_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_46 (bitsOf8 145) (survivorCellGroups8.getD 91 []) t8keys_p409 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_409_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 145) t8keys_p409 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_409_ok :
    PartRawOK (46, 145, 128, 91) t8keys_p409 97 40 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard0_ok.v_p409 t8keys_shard0_ok.l_p409 (by decide +kernel)
    (by decide +kernel) p_409_pb0
    (by rw [t8keys_shard0_ok.l_p409]; decide +kernel) p_409_cb0

private theorem p_434_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 48) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_434_ok :
    PartRawOK (48, 48, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_434_pb0
    rfl rfl

private theorem p_437_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 64) t8Trees_48 (bitsOf8 72) (survivorCellGroups8.getD 84 []) t8keys_p437 [.cells 0 8] = true := by
  decide +kernel

private theorem p_437_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 72) t8keys_p437 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_437_ok :
    PartRawOK (48, 72, 64, 84) t8keys_p437 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard3_ok.v_p437 t8keys_shard3_ok.l_p437 (by decide +kernel)
    (by decide +kernel) p_437_pb0
    (by rw [t8keys_shard3_ok.l_p437]; decide +kernel) p_437_cb0

private theorem p_475_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_53 (bitsOf8 48) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_475_ok :
    PartRawOK (53, 48, 32, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_475_pb0
    rfl rfl

private theorem p_476_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_53 (bitsOf8 223) (survivorCellGroups8.getD 12 []) t8keys_p476 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_476_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_53 (bitsOf8 223) t8keys_p476 [(0, 21)] = true := by
  decide +kernel

private theorem p_part_476_ok :
    PartRawOK (53, 223, 0, 12) t8keys_p476 21 2 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    t8keys_shard0_ok.v_p476 t8keys_shard0_ok.l_p476 (by decide +kernel)
    (by decide +kernel) p_476_pb0
    (by rw [t8keys_shard0_ok.l_p476]; decide +kernel) p_476_cb0

private theorem p_490_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 18) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_490_ok :
    PartRawOK (55, 18, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_490_pb0
    rfl rfl

private theorem p_519_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 65 []) t8keys_p519 [.cells 0 8] = true := by
  decide +kernel

private theorem p_519_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 247) t8keys_p519 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_519_ok :
    PartRawOK (56, 247, 2, 65) t8keys_p519 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard2_ok.v_p519 t8keys_shard2_ok.l_p519 (by decide +kernel)
    (by decide +kernel) p_519_pb0
    (by rw [t8keys_shard2_ok.l_p519]; decide +kernel) p_519_cb0

private theorem p_532_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 223) (survivorCellGroups8.getD 17 []) t8keys_p532 [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1] = true := by
  decide +kernel

private theorem p_532_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 223) t8keys_p532 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_532_ok :
    PartRawOK (57, 223, 0, 17) t8keys_p532 69 19 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p532 t8keys_shard3_ok.l_p532 (by decide +kernel)
    (by decide +kernel) p_532_pb0
    (by rw [t8keys_shard3_ok.l_p532]; decide +kernel) p_532_cb0

private theorem p_570_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p570 [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] = true := by
  decide +kernel

private theorem p_570_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p570 [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] = true := by
  decide +kernel

private theorem p_570_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p570 [.cells 35 14, .cells 49 8] = true := by
  decide +kernel

private theorem p_570_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p570 [(0, 1142), (1142, 16)] = true := by
  decide +kernel

private theorem p_part_570_ok :
    PartRawOK (57, 255, 2, 6) t8keys_p570 1158 345 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8]) (cchunks := [(0, 1142), (1142, 16)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p570 t8keys_shard1_ok.l_p570 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8] : List PlaceChunk) = [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] ++ [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] ++ [.cells 35 14, .cells 49 8] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_570_pb0, p_570_pb1, p_570_pb2, Bool.and_self])
    (by rw [t8keys_shard1_ok.l_p570]; decide +kernel) p_570_cb0

private theorem p_592_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 40) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 31 []) t8keys_p592 [.cells 0 10] = true := by
  decide +kernel

private theorem p_592_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p592 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_592_ok :
    PartRawOK (57, 255, 40, 31) t8keys_p592 13 2 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 10]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard5_ok.v_p592 t8keys_shard5_ok.l_p592 (by decide +kernel)
    (by decide +kernel) p_592_pb0
    (by rw [t8keys_shard5_ok.l_p592]; decide +kernel) p_592_cb0

private theorem p_660_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 80) t8Trees_61 (bitsOf8 80) (survivorCellGroups8.getD 27 []) t8keys_p660 [.cells 0 4] = true := by
  decide +kernel

private theorem p_660_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 80) t8keys_p660 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_660_ok :
    PartRawOK (61, 80, 80, 27) t8keys_p660 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p660 t8keys_shard2_ok.l_p660 (by decide +kernel)
    (by decide +kernel) p_660_pb0
    (by rw [t8keys_shard2_ok.l_p660]; decide +kernel) p_660_cb0

private theorem p_675_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 191) (survivorCellGroups8.getD 10 []) t8keys_p675 [.cells 0 7] = true := by
  decide +kernel

private theorem p_675_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 191) t8keys_p675 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_675_ok :
    PartRawOK (61, 191, 0, 10) t8keys_p675 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p675 t8keys_shard1_ok.l_p675 (by decide +kernel)
    (by decide +kernel) p_675_pb0
    (by rw [t8keys_shard1_ok.l_p675]; decide +kernel) p_675_cb0

private theorem p_680_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 239) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_680_ok :
    PartRawOK (61, 239, 64, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_680_pb0
    rfl rfl

private theorem p_711_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 24) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 25 []) t8keys_p711 [.cells 0 7] = true := by
  decide +kernel

private theorem p_711_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p711 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_711_ok :
    PartRawOK (61, 255, 24, 25) t8keys_p711 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p711 t8keys_shard0_ok.l_p711 (by decide +kernel)
    (by decide +kernel) p_711_pb0
    (by rw [t8keys_shard0_ok.l_p711]; decide +kernel) p_711_cb0

theorem t8_shard_27_ok :
    ∀ e ∈ t8ShardEntries_27, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_27, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_4_ok
  · exact p_part_9_ok
  · exact p_part_22_ok
  · exact p_part_31_ok
  · exact p_part_84_ok
  · exact p_part_107_ok
  · exact p_part_130_ok
  · exact p_part_142_ok
  · exact p_part_151_ok
  · exact p_part_163_ok
  · exact p_part_185_ok
  · exact p_part_189_ok
  · exact p_part_194_ok
  · exact p_part_201_ok
  · exact p_part_242_ok
  · exact p_part_258_ok
  · exact p_part_273_ok
  · exact p_part_280_ok
  · exact p_part_284_ok
  · exact p_part_326_ok
  · exact p_part_337_ok
  · exact p_part_362_ok
  · exact p_part_384_ok
  · exact p_part_390_ok
  · exact p_part_398_ok
  · exact p_part_409_ok
  · exact p_part_434_ok
  · exact p_part_437_ok
  · exact p_part_475_ok
  · exact p_part_476_ok
  · exact p_part_490_ok
  · exact p_part_519_ok
  · exact p_part_532_ok
  · exact p_part_570_ok
  · exact p_part_592_ok
  · exact p_part_660_ok
  · exact p_part_675_ok
  · exact p_part_680_ok
  · exact p_part_711_ok

end Sweep
end KnotVolume
