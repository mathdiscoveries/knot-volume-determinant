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
public import KnotVolume.T8Keys3
public import KnotVolume.T8Keys4
public import KnotVolume.T8Keys5
public import KnotVolume.T8Keys6
public import KnotVolume.T8Keys7

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_34 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((5, 56, 0, 18), 7, 0),
  ((20, 145, 0, 44), 5, 0),
  ((21, 21, 0, 55), 5, 0),
  ((32, 42, 0, 89), 5, 5),
  ((34, 10, 2, 66), 3, 0),
  ((38, 67, 0, 87), 5, 5),
  ((39, 17, 1, 34), 0, 0),
  ((39, 48, 32, 66), 3, 0),
  ((41, 189, 0, 47), 0, 0),
  ((41, 223, 2, 75), 3, 0),
  ((43, 56, 0, 86), 1, 1),
  ((43, 137, 128, 93), 94, 54),
  ((45, 42, 0, 53), 6, 0),
  ((46, 19, 0, 88), 1, 1),
  ((46, 21, 4, 94), 105, 62),
  ((46, 41, 0, 40), 1, 0),
  ((46, 41, 32, 92), 59, 23),
  ((46, 112, 64, 95), 97, 55),
  ((47, 37, 0, 23), 6, 0),
  ((48, 136, 0, 59), 0, 0),
  ((52, 192, 0, 37), 0, 0),
  ((52, 192, 128, 65), 3, 0),
  ((53, 1, 0, 12), 21, 2),
  ((53, 223, 16, 62), 0, 0),
  ((55, 48, 32, 82), 1, 0),
  ((56, 127, 0, 14), 161, 36),
  ((57, 127, 0, 17), 69, 19),
  ((57, 223, 1, 71), 0, 0),
  ((57, 251, 16, 80), 1, 0),
  ((57, 255, 64, 7), 435, 92),
  ((57, 255, 65, 33), 32, 10),
  ((57, 255, 24, 29), 60, 25),
  ((58, 191, 2, 84), 4, 0),
  ((61, 3, 2, 63), 0, 0),
  ((61, 17, 17, 27), 2, 0),
  ((61, 128, 128, 3), 471, 173),
  ((61, 130, 130, 27), 2, 0),
  ((61, 247, 64, 64), 0, 0),
  ((61, 251, 128, 63), 0, 0)
]

def t8ShardEntries_34 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((5, 56, 0, 18), t8keys_p3, 7, 0),
  ((20, 145, 0, 44), t8keys_p46, 5, 0),
  ((21, 21, 0, 55), t8keys_p51, 5, 0),
  ((32, 42, 0, 89), t8keys_p28, 5, 5),
  ((34, 10, 2, 66), t8keys_p108, 3, 0),
  ((38, 67, 0, 87), t8keys_p204, 5, 5),
  ((39, 17, 1, 34), ([] : List ℕ), 0, 0),
  ((39, 48, 32, 66), t8keys_p117, 3, 0),
  ((41, 189, 0, 47), ([] : List ℕ), 0, 0),
  ((41, 223, 2, 75), t8keys_p250, 3, 0),
  ((43, 56, 0, 86), t8keys_p70, 1, 1),
  ((43, 137, 128, 93), t8keys_p333, 94, 54),
  ((45, 42, 0, 53), t8keys_p360, 6, 0),
  ((46, 19, 0, 88), t8keys_p49, 1, 1),
  ((46, 21, 4, 94), t8keys_p375, 105, 62),
  ((46, 41, 0, 40), t8keys_p60, 1, 0),
  ((46, 41, 32, 92), t8keys_p382, 59, 23),
  ((46, 112, 64, 95), t8keys_p405, 97, 55),
  ((47, 37, 0, 23), t8keys_p415, 6, 0),
  ((48, 136, 0, 59), ([] : List ℕ), 0, 0),
  ((52, 192, 0, 37), ([] : List ℕ), 0, 0),
  ((52, 192, 128, 65), t8keys_p469, 3, 0),
  ((53, 1, 0, 12), t8keys_p470, 21, 2),
  ((53, 223, 16, 62), ([] : List ℕ), 0, 0),
  ((55, 48, 32, 82), t8keys_p497, 1, 0),
  ((56, 127, 0, 14), t8keys_p508, 161, 36),
  ((57, 127, 0, 17), t8keys_p524, 69, 19),
  ((57, 223, 1, 71), ([] : List ℕ), 0, 0),
  ((57, 251, 16, 80), t8keys_p553, 1, 0),
  ((57, 255, 64, 7), t8keys_p575, 435, 92),
  ((57, 255, 65, 33), t8keys_p581, 32, 10),
  ((57, 255, 24, 29), t8keys_p591, 60, 25),
  ((58, 191, 2, 84), t8keys_p618, 4, 0),
  ((61, 3, 2, 63), ([] : List ℕ), 0, 0),
  ((61, 17, 17, 27), t8keys_p640, 2, 0),
  ((61, 128, 128, 3), t8keys_p670, 471, 173),
  ((61, 130, 130, 27), t8keys_p674, 2, 0),
  ((61, 247, 64, 64), ([] : List ℕ), 0, 0),
  ((61, 251, 128, 63), ([] : List ℕ), 0, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_3_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_5 (bitsOf8 56) (survivorCellGroups8.getD 18 []) t8keys_p3 [.cells 0 4] = true := by
  decide +kernel

private theorem p_3_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_5 (bitsOf8 56) t8keys_p3 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_3_ok :
    PartRawOK (5, 56, 0, 18) t8keys_p3 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_5 t8_trees_ok.nerve_5
    (by decide +kernel)
    t8keys_shard7_ok.v_p3 t8keys_shard7_ok.l_p3 (by decide +kernel)
    (by decide +kernel) p_3_pb0
    (by rw [t8keys_shard7_ok.l_p3]; decide +kernel) p_3_cb0

private theorem p_46_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 145) (survivorCellGroups8.getD 44 []) t8keys_p46 [.cells 0 4] = true := by
  decide +kernel

private theorem p_46_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 145) t8keys_p46 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_46_ok :
    PartRawOK (20, 145, 0, 44) t8keys_p46 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard0_ok.v_p46 t8keys_shard0_ok.l_p46 (by decide +kernel)
    (by decide +kernel) p_46_pb0
    (by rw [t8keys_shard0_ok.l_p46]; decide +kernel) p_46_cb0

private theorem p_51_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 21) (survivorCellGroups8.getD 55 []) t8keys_p51 [.cells 0 2] = true := by
  decide +kernel

private theorem p_51_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 21) t8keys_p51 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_51_ok :
    PartRawOK (21, 21, 0, 55) t8keys_p51 5 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard4_ok.v_p51 t8keys_shard4_ok.l_p51 (by decide +kernel)
    (by decide +kernel) p_51_pb0
    (by rw [t8keys_shard4_ok.l_p51]; decide +kernel) p_51_cb0

private theorem p_104_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 42) (survivorCellGroups8.getD 89 []) t8keys_p28 [.cells 0 3] = true := by
  decide +kernel

private theorem p_104_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 42) t8keys_p28 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_104_ok :
    PartRawOK (32, 42, 0, 89) t8keys_p28 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard0_ok.v_p28 t8keys_shard0_ok.l_p28 (by decide +kernel)
    (by decide +kernel) p_104_pb0
    (by rw [t8keys_shard0_ok.l_p28]; decide +kernel) p_104_cb0

private theorem p_136_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_34 (bitsOf8 10) (survivorCellGroups8.getD 66 []) t8keys_p108 [.cells 0 8] = true := by
  decide +kernel

private theorem p_136_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 10) t8keys_p108 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_136_ok :
    PartRawOK (34, 10, 2, 66) t8keys_p108 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard3_ok.v_p108 t8keys_shard3_ok.l_p108 (by decide +kernel)
    (by decide +kernel) p_136_pb0
    (by rw [t8keys_shard3_ok.l_p108]; decide +kernel) p_136_cb0

private theorem p_204_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 67) (survivorCellGroups8.getD 87 []) t8keys_p204 [.cells 0 2] = true := by
  decide +kernel

private theorem p_204_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 67) t8keys_p204 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_204_ok :
    PartRawOK (38, 67, 0, 87) t8keys_p204 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard0_ok.v_p204 t8keys_shard0_ok.l_p204 (by decide +kernel)
    (by decide +kernel) p_204_pb0
    (by rw [t8keys_shard0_ok.l_p204]; decide +kernel) p_204_cb0

private theorem p_212_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_39 (bitsOf8 17) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_212_ok :
    PartRawOK (39, 17, 1, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_212_pb0
    rfl rfl

private theorem p_219_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_39 (bitsOf8 48) (survivorCellGroups8.getD 66 []) t8keys_p117 [.cells 0 8] = true := by
  decide +kernel

private theorem p_219_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 48) t8keys_p117 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_219_ok :
    PartRawOK (39, 48, 32, 66) t8keys_p117 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard6_ok.v_p117 t8keys_shard6_ok.l_p117 (by decide +kernel)
    (by decide +kernel) p_219_pb0
    (by rw [t8keys_shard6_ok.l_p117]; decide +kernel) p_219_cb0

private theorem p_256_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 189) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_256_ok :
    PartRawOK (41, 189, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_256_pb0
    rfl rfl

private theorem p_269_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_41 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p250 [.cells 0 8] = true := by
  decide +kernel

private theorem p_269_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 223) t8keys_p250 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_269_ok :
    PartRawOK (41, 223, 2, 75) t8keys_p250 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard1_ok.v_p250 t8keys_shard1_ok.l_p250 (by decide +kernel)
    (by decide +kernel) p_269_pb0
    (by rw [t8keys_shard1_ok.l_p250]; decide +kernel) p_269_cb0

private theorem p_320_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 56) (survivorCellGroups8.getD 86 []) t8keys_p70 [.cells 0 1] = true := by
  decide +kernel

private theorem p_320_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 56) t8keys_p70 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_320_ok :
    PartRawOK (43, 56, 0, 86) t8keys_p70 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p70 t8keys_shard3_ok.l_p70 (by decide +kernel)
    (by decide +kernel) p_320_pb0
    (by rw [t8keys_shard3_ok.l_p70]; decide +kernel) p_320_cb0

private theorem p_333_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_43 (bitsOf8 137) (survivorCellGroups8.getD 93 []) t8keys_p333 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_333_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 137) t8keys_p333 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_333_ok :
    PartRawOK (43, 137, 128, 93) t8keys_p333 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard0_ok.v_p333 t8keys_shard0_ok.l_p333 (by decide +kernel)
    (by decide +kernel) p_333_pb0
    (by rw [t8keys_shard0_ok.l_p333]; decide +kernel) p_333_cb0

private theorem p_360_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 42) (survivorCellGroups8.getD 53 []) t8keys_p360 [.cells 0 4] = true := by
  decide +kernel

private theorem p_360_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 42) t8keys_p360 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_360_ok :
    PartRawOK (45, 42, 0, 53) t8keys_p360 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard7_ok.v_p360 t8keys_shard7_ok.l_p360 (by decide +kernel)
    (by decide +kernel) p_360_pb0
    (by rw [t8keys_shard7_ok.l_p360]; decide +kernel) p_360_cb0

private theorem p_372_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 19) (survivorCellGroups8.getD 88 []) t8keys_p49 [.cells 0 2] = true := by
  decide +kernel

private theorem p_372_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 19) t8keys_p49 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_372_ok :
    PartRawOK (46, 19, 0, 88) t8keys_p49 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p49 t8keys_shard6_ok.l_p49 (by decide +kernel)
    (by decide +kernel) p_372_pb0
    (by rw [t8keys_shard6_ok.l_p49]; decide +kernel) p_372_cb0

private theorem p_375_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_46 (bitsOf8 21) (survivorCellGroups8.getD 94 []) t8keys_p375 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_375_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 21) t8keys_p375 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_375_ok :
    PartRawOK (46, 21, 4, 94) t8keys_p375 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard1_ok.v_p375 t8keys_shard1_ok.l_p375 (by decide +kernel)
    (by decide +kernel) p_375_pb0
    (by rw [t8keys_shard1_ok.l_p375]; decide +kernel) p_375_cb0

private theorem p_380_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 41) (survivorCellGroups8.getD 40 []) t8keys_p60 [.cells 0 1] = true := by
  decide +kernel

private theorem p_380_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 41) t8keys_p60 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_380_ok :
    PartRawOK (46, 41, 0, 40) t8keys_p60 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard1_ok.v_p60 t8keys_shard1_ok.l_p60 (by decide +kernel)
    (by decide +kernel) p_380_pb0
    (by rw [t8keys_shard1_ok.l_p60]; decide +kernel) p_380_cb0

private theorem p_382_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_46 (bitsOf8 41) (survivorCellGroups8.getD 92 []) t8keys_p382 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_382_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 41) t8keys_p382 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_382_ok :
    PartRawOK (46, 41, 32, 92) t8keys_p382 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p382 t8keys_shard6_ok.l_p382 (by decide +kernel)
    (by decide +kernel) p_382_pb0
    (by rw [t8keys_shard6_ok.l_p382]; decide +kernel) p_382_cb0

private theorem p_405_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_46 (bitsOf8 112) (survivorCellGroups8.getD 95 []) t8keys_p405 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_405_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 112) t8keys_p405 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_405_ok :
    PartRawOK (46, 112, 64, 95) t8keys_p405 97 55 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p405 t8keys_shard7_ok.l_p405 (by decide +kernel)
    (by decide +kernel) p_405_pb0
    (by rw [t8keys_shard7_ok.l_p405]; decide +kernel) p_405_cb0

private theorem p_415_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_47 (bitsOf8 37) (survivorCellGroups8.getD 23 []) t8keys_p415 [.cells 0 3] = true := by
  decide +kernel

private theorem p_415_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_47 (bitsOf8 37) t8keys_p415 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_415_ok :
    PartRawOK (47, 37, 0, 23) t8keys_p415 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_47 t8_trees_ok.nerve_47
    (by decide +kernel)
    t8keys_shard6_ok.v_p415 t8keys_shard6_ok.l_p415 (by decide +kernel)
    (by decide +kernel) p_415_pb0
    (by rw [t8keys_shard6_ok.l_p415]; decide +kernel) p_415_cb0

private theorem p_440_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 136) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_440_ok :
    PartRawOK (48, 136, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_440_pb0
    rfl rfl

private theorem p_468_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 192) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_468_ok :
    PartRawOK (52, 192, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_468_pb0
    rfl rfl

private theorem p_469_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_52 (bitsOf8 192) (survivorCellGroups8.getD 65 []) t8keys_p469 [.cells 0 8] = true := by
  decide +kernel

private theorem p_469_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 192) t8keys_p469 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_469_ok :
    PartRawOK (52, 192, 128, 65) t8keys_p469 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard3_ok.v_p469 t8keys_shard3_ok.l_p469 (by decide +kernel)
    (by decide +kernel) p_469_pb0
    (by rw [t8keys_shard3_ok.l_p469]; decide +kernel) p_469_cb0

private theorem p_470_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_53 (bitsOf8 1) (survivorCellGroups8.getD 12 []) t8keys_p470 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_470_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_53 (bitsOf8 1) t8keys_p470 [(0, 21)] = true := by
  decide +kernel

private theorem p_part_470_ok :
    PartRawOK (53, 1, 0, 12) t8keys_p470 21 2 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    t8keys_shard5_ok.v_p470 t8keys_shard5_ok.l_p470 (by decide +kernel)
    (by decide +kernel) p_470_pb0
    (by rw [t8keys_shard5_ok.l_p470]; decide +kernel) p_470_cb0

private theorem p_478_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_53 (bitsOf8 223) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_478_ok :
    PartRawOK (53, 223, 16, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_478_pb0
    rfl rfl

private theorem p_497_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 32) t8Trees_55 (bitsOf8 48) (survivorCellGroups8.getD 82 []) t8keys_p497 [.cells 0 8] = true := by
  decide +kernel

private theorem p_497_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 48) t8keys_p497 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_497_ok :
    PartRawOK (55, 48, 32, 82) t8keys_p497 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard3_ok.v_p497 t8keys_shard3_ok.l_p497 (by decide +kernel)
    (by decide +kernel) p_497_pb0
    (by rw [t8keys_shard3_ok.l_p497]; decide +kernel) p_497_cb0

private theorem p_508_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 14 []) t8keys_p508 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] = true := by
  decide +kernel

private theorem p_508_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 14 []) t8keys_p508 [.cells 12 4] = true := by
  decide +kernel

private theorem p_508_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 127) t8keys_p508 [(0, 161)] = true := by
  decide +kernel

private theorem p_part_508_ok :
    PartRawOK (56, 127, 0, 14) t8keys_p508 161 36 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4]) (cchunks := [(0, 161)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard4_ok.v_p508 t8keys_shard4_ok.l_p508 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4] : List PlaceChunk) = [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] ++ [.cells 12 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_508_pb0, p_508_pb1, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p508]; decide +kernel) p_508_cb0

private theorem p_524_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 127) (survivorCellGroups8.getD 17 []) t8keys_p524 [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1] = true := by
  decide +kernel

private theorem p_524_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 127) t8keys_p524 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_524_ok :
    PartRawOK (57, 127, 0, 17) t8keys_p524 69 19 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p524 t8keys_shard6_ok.l_p524 (by decide +kernel)
    (by decide +kernel) p_524_pb0
    (by rw [t8keys_shard6_ok.l_p524]; decide +kernel) p_524_cb0

private theorem p_533_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 223) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_533_ok :
    PartRawOK (57, 223, 1, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_533_pb0
    rfl rfl

private theorem p_553_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 80 []) t8keys_p553 [.cells 0 7] = true := by
  decide +kernel

private theorem p_553_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 251) t8keys_p553 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_553_ok :
    PartRawOK (57, 251, 16, 80) t8keys_p553 1 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard7_ok.v_p553 t8keys_shard7_ok.l_p553 (by decide +kernel)
    (by decide +kernel) p_553_pb0
    (by rw [t8keys_shard7_ok.l_p553]; decide +kernel) p_553_cb0

private theorem p_575_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 64) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 7 []) t8keys_p575 [.cells 0 7, .cells 7 7, .cells 14 4, .cells 18 2] = true := by
  decide +kernel

private theorem p_575_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 64) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 7 []) t8keys_p575 [.cells 20 12, .cells 32 2] = true := by
  decide +kernel

private theorem p_575_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p575 [(0, 435)] = true := by
  decide +kernel

private theorem p_part_575_ok :
    PartRawOK (57, 255, 64, 7) t8keys_p575 435 92 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 7, .cells 14 4, .cells 18 2, .cells 20 12, .cells 32 2]) (cchunks := [(0, 435)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p575 t8keys_shard1_ok.l_p575 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 7, .cells 14 4, .cells 18 2, .cells 20 12, .cells 32 2] : List PlaceChunk) = [.cells 0 7, .cells 7 7, .cells 14 4, .cells 18 2] ++ [.cells 20 12, .cells 32 2] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_575_pb0, p_575_pb1, Bool.and_self])
    (by rw [t8keys_shard1_ok.l_p575]; decide +kernel) p_575_cb0

private theorem p_581_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 65) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 33 []) t8keys_p581 [.cells 0 13] = true := by
  decide +kernel

private theorem p_581_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p581 [(0, 32)] = true := by
  decide +kernel

private theorem p_part_581_ok :
    PartRawOK (57, 255, 65, 33) t8keys_p581 32 10 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 13]) (cchunks := [(0, 32)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p581 t8keys_shard6_ok.l_p581 (by decide +kernel)
    (by decide +kernel) p_581_pb0
    (by rw [t8keys_shard6_ok.l_p581]; decide +kernel) p_581_cb0

private theorem p_591_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 24) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p591 [.cells 0 19] = true := by
  decide +kernel

private theorem p_591_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p591 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_591_ok :
    PartRawOK (57, 255, 24, 29) t8keys_p591 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p591 t8keys_shard1_ok.l_p591 (by decide +kernel)
    (by decide +kernel) p_591_pb0
    (by rw [t8keys_shard1_ok.l_p591]; decide +kernel) p_591_cb0

private theorem p_618_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 2) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p618 [.cells 0 8] = true := by
  decide +kernel

private theorem p_618_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p618 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_618_ok :
    PartRawOK (58, 191, 2, 84) t8keys_p618 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard6_ok.v_p618 t8keys_shard6_ok.l_p618 (by decide +kernel)
    (by decide +kernel) p_618_pb0
    (by rw [t8keys_shard6_ok.l_p618]; decide +kernel) p_618_cb0

private theorem p_629_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 3) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_629_ok :
    PartRawOK (61, 3, 2, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_629_pb0
    rfl rfl

private theorem p_640_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 17) t8Trees_61 (bitsOf8 17) (survivorCellGroups8.getD 27 []) t8keys_p640 [.cells 0 4] = true := by
  decide +kernel

private theorem p_640_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 17) t8keys_p640 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_640_ok :
    PartRawOK (61, 17, 17, 27) t8keys_p640 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p640 t8keys_shard5_ok.l_p640 (by decide +kernel)
    (by decide +kernel) p_640_pb0
    (by rw [t8keys_shard5_ok.l_p640]; decide +kernel) p_640_cb0

private theorem p_670_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 128) (survivorCellGroups8.getD 3 []) t8keys_p670 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_670_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 128) t8keys_p670 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_670_ok :
    PartRawOK (61, 128, 128, 3) t8keys_p670 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p670 t8keys_shard6_ok.l_p670 (by decide +kernel)
    (by decide +kernel) p_670_pb0
    (by rw [t8keys_shard6_ok.l_p670]; decide +kernel) p_670_cb0

private theorem p_674_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 130) t8Trees_61 (bitsOf8 130) (survivorCellGroups8.getD 27 []) t8keys_p674 [.cells 0 4] = true := by
  decide +kernel

private theorem p_674_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 130) t8keys_p674 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_674_ok :
    PartRawOK (61, 130, 130, 27) t8keys_p674 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p674 t8keys_shard5_ok.l_p674 (by decide +kernel)
    (by decide +kernel) p_674_pb0
    (by rw [t8keys_shard5_ok.l_p674]; decide +kernel) p_674_cb0

private theorem p_686_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 247) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_686_ok :
    PartRawOK (61, 247, 64, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_686_pb0
    rfl rfl

private theorem p_691_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 251) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_691_ok :
    PartRawOK (61, 251, 128, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_691_pb0
    rfl rfl

theorem t8_shard_34_ok :
    ∀ e ∈ t8ShardEntries_34, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_34, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_3_ok
  · exact p_part_46_ok
  · exact p_part_51_ok
  · exact p_part_104_ok
  · exact p_part_136_ok
  · exact p_part_204_ok
  · exact p_part_212_ok
  · exact p_part_219_ok
  · exact p_part_256_ok
  · exact p_part_269_ok
  · exact p_part_320_ok
  · exact p_part_333_ok
  · exact p_part_360_ok
  · exact p_part_372_ok
  · exact p_part_375_ok
  · exact p_part_380_ok
  · exact p_part_382_ok
  · exact p_part_405_ok
  · exact p_part_415_ok
  · exact p_part_440_ok
  · exact p_part_468_ok
  · exact p_part_469_ok
  · exact p_part_470_ok
  · exact p_part_478_ok
  · exact p_part_497_ok
  · exact p_part_508_ok
  · exact p_part_524_ok
  · exact p_part_533_ok
  · exact p_part_553_ok
  · exact p_part_575_ok
  · exact p_part_581_ok
  · exact p_part_591_ok
  · exact p_part_618_ok
  · exact p_part_629_ok
  · exact p_part_640_ok
  · exact p_part_670_ok
  · exact p_part_674_ok
  · exact p_part_686_ok
  · exact p_part_691_ok

end Sweep
end KnotVolume
