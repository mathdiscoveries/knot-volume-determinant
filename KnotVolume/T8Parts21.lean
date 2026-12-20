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

def t8ShardMeta_21 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((12, 41, 0, 52), 7, 0),
  ((17, 25, 0, 58), 6, 0),
  ((21, 21, 4, 76), 113, 16),
  ((21, 56, 0, 48), 1, 0),
  ((21, 56, 8, 77), 101, 12),
  ((32, 21, 0, 89), 5, 5),
  ((33, 136, 128, 67), 0, 0),
  ((33, 253, 0, 15), 140, 28),
  ((34, 10, 0, 38), 0, 0),
  ((36, 21, 0, 89), 5, 5),
  ((37, 9, 0, 56), 0, 0),
  ((39, 144, 128, 67), 0, 0),
  ((39, 253, 1, 66), 3, 0),
  ((40, 189, 0, 47), 0, 0),
  ((40, 215, 0, 46), 0, 0),
  ((42, 191, 1, 74), 3, 0),
  ((43, 25, 16, 93), 94, 54),
  ((43, 41, 0, 43), 1, 0),
  ((44, 18, 2, 61), 0, 0),
  ((44, 215, 0, 42), 0, 0),
  ((44, 223, 16, 61), 0, 0),
  ((48, 18, 2, 84), 4, 0),
  ((49, 82, 0, 53), 6, 0),
  ((52, 65, 0, 49), 0, 0),
  ((56, 127, 4, 65), 3, 0),
  ((56, 243, 0, 49), 0, 0),
  ((57, 127, 2, 73), 0, 0),
  ((57, 239, 2, 69), 13, 0),
  ((57, 247, 1, 71), 0, 0),
  ((57, 253, 4, 72), 0, 0),
  ((57, 254, 128, 69), 13, 0),
  ((57, 255, 12, 30), 15, 3),
  ((58, 95, 0, 59), 0, 0),
  ((58, 191, 16, 84), 4, 0),
  ((61, 4, 0, 10), 9, 0),
  ((61, 8, 0, 10), 9, 0),
  ((61, 64, 64, 2), 1747, 798),
  ((61, 80, 16, 64), 0, 0),
  ((61, 239, 0, 13), 57, 12)
]

def t8ShardEntries_21 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((12, 41, 0, 52), t8keys_p1, 7, 0),
  ((17, 25, 0, 58), t8keys_p38, 6, 0),
  ((21, 21, 4, 76), t8keys_p52, 113, 16),
  ((21, 56, 0, 48), t8keys_p70, 1, 0),
  ((21, 56, 8, 77), t8keys_p71, 101, 12),
  ((32, 21, 0, 89), t8keys_p21, 5, 5),
  ((33, 136, 128, 67), ([] : List ℕ), 0, 0),
  ((33, 253, 0, 15), t8keys_p129, 140, 28),
  ((34, 10, 0, 38), ([] : List ℕ), 0, 0),
  ((36, 21, 0, 89), t8keys_p21, 5, 5),
  ((37, 9, 0, 56), ([] : List ℕ), 0, 0),
  ((39, 144, 128, 67), ([] : List ℕ), 0, 0),
  ((39, 253, 1, 66), t8keys_p232, 3, 0),
  ((40, 189, 0, 47), ([] : List ℕ), 0, 0),
  ((40, 215, 0, 46), ([] : List ℕ), 0, 0),
  ((42, 191, 1, 74), t8keys_p259, 3, 0),
  ((43, 25, 16, 93), t8keys_p302, 94, 54),
  ((43, 41, 0, 43), t8keys_p60, 1, 0),
  ((44, 18, 2, 61), ([] : List ℕ), 0, 0),
  ((44, 215, 0, 42), ([] : List ℕ), 0, 0),
  ((44, 223, 16, 61), ([] : List ℕ), 0, 0),
  ((48, 18, 2, 84), t8keys_p429, 4, 0),
  ((49, 82, 0, 53), t8keys_p450, 6, 0),
  ((52, 65, 0, 49), ([] : List ℕ), 0, 0),
  ((56, 127, 4, 65), t8keys_p511, 3, 0),
  ((56, 243, 0, 49), ([] : List ℕ), 0, 0),
  ((57, 127, 2, 73), ([] : List ℕ), 0, 0),
  ((57, 239, 2, 69), t8keys_p538, 13, 0),
  ((57, 247, 1, 71), ([] : List ℕ), 0, 0),
  ((57, 253, 4, 72), ([] : List ℕ), 0, 0),
  ((57, 254, 128, 69), t8keys_p567, 13, 0),
  ((57, 255, 12, 30), t8keys_p587, 15, 3),
  ((58, 95, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 191, 16, 84), t8keys_p621, 4, 0),
  ((61, 4, 0, 10), t8keys_p631, 9, 0),
  ((61, 8, 0, 10), t8keys_p635, 9, 0),
  ((61, 64, 64, 2), t8keys_p652, 1747, 798),
  ((61, 80, 16, 64), ([] : List ℕ), 0, 0),
  ((61, 239, 0, 13), t8keys_p677, 57, 12)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_16_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 41) (survivorCellGroups8.getD 52 []) t8keys_p1 [.cells 0 4] = true := by
  decide +kernel

private theorem p_16_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 41) t8keys_p1 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_16_ok :
    PartRawOK (12, 41, 0, 52) t8keys_p1 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard4_ok.v_p1 t8keys_shard4_ok.l_p1 (by decide +kernel)
    (by decide +kernel) p_16_pb0
    (by rw [t8keys_shard4_ok.l_p1]; decide +kernel) p_16_cb0

private theorem p_38_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 25) (survivorCellGroups8.getD 58 []) t8keys_p38 [.cells 0 3] = true := by
  decide +kernel

private theorem p_38_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 25) t8keys_p38 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_38_ok :
    PartRawOK (17, 25, 0, 58) t8keys_p38 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard7_ok.v_p38 t8keys_shard7_ok.l_p38 (by decide +kernel)
    (by decide +kernel) p_38_pb0
    (by rw [t8keys_shard7_ok.l_p38]; decide +kernel) p_38_cb0

private theorem p_52_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_21 (bitsOf8 21) (survivorCellGroups8.getD 76 []) t8keys_p52 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_52_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 21) t8keys_p52 [(0, 113)] = true := by
  decide +kernel

private theorem p_part_52_ok :
    PartRawOK (21, 21, 4, 76) t8keys_p52 113 16 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 113)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard4_ok.v_p52 t8keys_shard4_ok.l_p52 (by decide +kernel)
    (by decide +kernel) p_52_pb0
    (by rw [t8keys_shard4_ok.l_p52]; decide +kernel) p_52_cb0

private theorem p_70_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 56) (survivorCellGroups8.getD 48 []) t8keys_p70 [.cells 0 2] = true := by
  decide +kernel

private theorem p_70_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 56) t8keys_p70 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_70_ok :
    PartRawOK (21, 56, 0, 48) t8keys_p70 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard3_ok.v_p70 t8keys_shard3_ok.l_p70 (by decide +kernel)
    (by decide +kernel) p_70_pb0
    (by rw [t8keys_shard3_ok.l_p70]; decide +kernel) p_70_cb0

private theorem p_71_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_21 (bitsOf8 56) (survivorCellGroups8.getD 77 []) t8keys_p71 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_71_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 56) t8keys_p71 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_71_ok :
    PartRawOK (21, 56, 8, 77) t8keys_p71 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard4_ok.v_p71 t8keys_shard4_ok.l_p71 (by decide +kernel)
    (by decide +kernel) p_71_pb0
    (by rw [t8keys_shard4_ok.l_p71]; decide +kernel) p_71_cb0

private theorem p_99_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 21) (survivorCellGroups8.getD 89 []) t8keys_p21 [.cells 0 3] = true := by
  decide +kernel

private theorem p_99_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 21) t8keys_p21 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_99_ok :
    PartRawOK (32, 21, 0, 89) t8keys_p21 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard2_ok.v_p21 t8keys_shard2_ok.l_p21 (by decide +kernel)
    (by decide +kernel) p_99_pb0
    (by rw [t8keys_shard2_ok.l_p21]; decide +kernel) p_99_cb0

private theorem p_118_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_33 (bitsOf8 136) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_118_ok :
    PartRawOK (33, 136, 128, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_118_pb0
    rfl rfl

private theorem p_129_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 253) (survivorCellGroups8.getD 15 []) t8keys_p129 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_129_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 253) t8keys_p129 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_129_ok :
    PartRawOK (33, 253, 0, 15) t8keys_p129 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard3_ok.v_p129 t8keys_shard3_ok.l_p129 (by decide +kernel)
    (by decide +kernel) p_129_pb0
    (by rw [t8keys_shard3_ok.l_p129]; decide +kernel) p_129_cb0

private theorem p_135_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 10) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_135_ok :
    PartRawOK (34, 10, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_135_pb0
    rfl rfl

private theorem p_173_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 21) (survivorCellGroups8.getD 89 []) t8keys_p21 [.cells 0 3] = true := by
  decide +kernel

private theorem p_173_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 21) t8keys_p21 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_173_ok :
    PartRawOK (36, 21, 0, 89) t8keys_p21 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard2_ok.v_p21 t8keys_shard2_ok.l_p21 (by decide +kernel)
    (by decide +kernel) p_173_pb0
    (by rw [t8keys_shard2_ok.l_p21]; decide +kernel) p_173_cb0

private theorem p_184_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 9) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_184_ok :
    PartRawOK (37, 9, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_184_pb0
    rfl rfl

private theorem p_221_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_39 (bitsOf8 144) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_221_ok :
    PartRawOK (39, 144, 128, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_221_pb0
    rfl rfl

private theorem p_232_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_39 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p232 [.cells 0 8] = true := by
  decide +kernel

private theorem p_232_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 253) t8keys_p232 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_232_ok :
    PartRawOK (39, 253, 1, 66) t8keys_p232 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard0_ok.v_p232 t8keys_shard0_ok.l_p232 (by decide +kernel)
    (by decide +kernel) p_232_pb0
    (by rw [t8keys_shard0_ok.l_p232]; decide +kernel) p_232_cb0

private theorem p_239_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 189) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_239_ok :
    PartRawOK (40, 189, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_239_pb0
    rfl rfl

private theorem p_246_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 215) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_246_ok :
    PartRawOK (40, 215, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_246_pb0
    rfl rfl

private theorem p_277_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_42 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p259 [.cells 0 8] = true := by
  decide +kernel

private theorem p_277_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 191) t8keys_p259 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_277_ok :
    PartRawOK (42, 191, 1, 74) t8keys_p259 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard0_ok.v_p259 t8keys_shard0_ok.l_p259 (by decide +kernel)
    (by decide +kernel) p_277_pb0
    (by rw [t8keys_shard0_ok.l_p259]; decide +kernel) p_277_cb0

private theorem p_302_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_43 (bitsOf8 25) (survivorCellGroups8.getD 93 []) t8keys_p302 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_302_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 25) t8keys_p302 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_302_ok :
    PartRawOK (43, 25, 16, 93) t8keys_p302 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p302 t8keys_shard7_ok.l_p302 (by decide +kernel)
    (by decide +kernel) p_302_pb0
    (by rw [t8keys_shard7_ok.l_p302]; decide +kernel) p_302_cb0

private theorem p_310_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 41) (survivorCellGroups8.getD 43 []) t8keys_p60 [.cells 0 1] = true := by
  decide +kernel

private theorem p_310_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 41) t8keys_p60 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_310_ok :
    PartRawOK (43, 41, 0, 43) t8keys_p60 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p60 t8keys_shard1_ok.l_p60 (by decide +kernel)
    (by decide +kernel) p_310_pb0
    (by rw [t8keys_shard1_ok.l_p60]; decide +kernel) p_310_cb0

private theorem p_343_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_44 (bitsOf8 18) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_343_ok :
    PartRawOK (44, 18, 2, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_343_pb0
    rfl rfl

private theorem p_349_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 215) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_349_ok :
    PartRawOK (44, 215, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_349_pb0
    rfl rfl

private theorem p_352_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_44 (bitsOf8 223) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_352_ok :
    PartRawOK (44, 223, 16, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_352_pb0
    rfl rfl

private theorem p_429_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 2) t8Trees_48 (bitsOf8 18) (survivorCellGroups8.getD 84 []) t8keys_p429 [.cells 0 8] = true := by
  decide +kernel

private theorem p_429_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 18) t8keys_p429 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_429_ok :
    PartRawOK (48, 18, 2, 84) t8keys_p429 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard0_ok.v_p429 t8keys_shard0_ok.l_p429 (by decide +kernel)
    (by decide +kernel) p_429_pb0
    (by rw [t8keys_shard0_ok.l_p429]; decide +kernel) p_429_cb0

private theorem p_450_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 82) (survivorCellGroups8.getD 53 []) t8keys_p450 [.cells 0 4] = true := by
  decide +kernel

private theorem p_450_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 82) t8keys_p450 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_450_ok :
    PartRawOK (49, 82, 0, 53) t8keys_p450 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard7_ok.v_p450 t8keys_shard7_ok.l_p450 (by decide +kernel)
    (by decide +kernel) p_450_pb0
    (by rw [t8keys_shard7_ok.l_p450]; decide +kernel) p_450_cb0

private theorem p_460_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 65) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_460_ok :
    PartRawOK (52, 65, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_460_pb0
    rfl rfl

private theorem p_511_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 65 []) t8keys_p511 [.cells 0 8] = true := by
  decide +kernel

private theorem p_511_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 127) t8keys_p511 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_511_ok :
    PartRawOK (56, 127, 4, 65) t8keys_p511 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard6_ok.v_p511 t8keys_shard6_ok.l_p511 (by decide +kernel)
    (by decide +kernel) p_511_pb0
    (by rw [t8keys_shard6_ok.l_p511]; decide +kernel) p_511_cb0

private theorem p_514_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 243) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_514_ok :
    PartRawOK (56, 243, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_514_pb0
    rfl rfl

private theorem p_526_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 127) (survivorCellGroups8.getD 73 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_526_ok :
    PartRawOK (57, 127, 2, 73) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_526_pb0
    rfl rfl

private theorem p_538_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 69 []) t8keys_p538 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_538_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p538 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_538_ok :
    PartRawOK (57, 239, 2, 69) t8keys_p538 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p538 t8keys_shard4_ok.l_p538 (by decide +kernel)
    (by decide +kernel) p_538_pb0
    (by rw [t8keys_shard4_ok.l_p538]; decide +kernel) p_538_cb0

private theorem p_545_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 247) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_545_ok :
    PartRawOK (57, 247, 1, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_545_pb0
    rfl rfl

private theorem p_558_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 253) (survivorCellGroups8.getD 72 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_558_ok :
    PartRawOK (57, 253, 4, 72) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_558_pb0
    rfl rfl

private theorem p_567_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 69 []) t8keys_p567 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_567_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p567 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_567_ok :
    PartRawOK (57, 254, 128, 69) t8keys_p567 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p567 t8keys_shard1_ok.l_p567 (by decide +kernel)
    (by decide +kernel) p_567_pb0
    (by rw [t8keys_shard1_ok.l_p567]; decide +kernel) p_567_cb0

private theorem p_587_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 12) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 30 []) t8keys_p587 [.cells 0 12] = true := by
  decide +kernel

private theorem p_587_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p587 [(0, 15)] = true := by
  decide +kernel

private theorem p_part_587_ok :
    PartRawOK (57, 255, 12, 30) t8keys_p587 15 3 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 12]) (cchunks := [(0, 15)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p587 t8keys_shard2_ok.l_p587 (by decide +kernel)
    (by decide +kernel) p_587_pb0
    (by rw [t8keys_shard2_ok.l_p587]; decide +kernel) p_587_cb0

private theorem p_597_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 95) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_597_ok :
    PartRawOK (58, 95, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_597_pb0
    rfl rfl

private theorem p_621_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 16) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p621 [.cells 0 8] = true := by
  decide +kernel

private theorem p_621_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p621 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_621_ok :
    PartRawOK (58, 191, 16, 84) t8keys_p621 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard1_ok.v_p621 t8keys_shard1_ok.l_p621 (by decide +kernel)
    (by decide +kernel) p_621_pb0
    (by rw [t8keys_shard1_ok.l_p621]; decide +kernel) p_621_cb0

private theorem p_631_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 4) (survivorCellGroups8.getD 10 []) t8keys_p631 [.cells 0 7] = true := by
  decide +kernel

private theorem p_631_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 4) t8keys_p631 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_631_ok :
    PartRawOK (61, 4, 0, 10) t8keys_p631 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p631 t8keys_shard0_ok.l_p631 (by decide +kernel)
    (by decide +kernel) p_631_pb0
    (by rw [t8keys_shard0_ok.l_p631]; decide +kernel) p_631_cb0

private theorem p_635_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 8) (survivorCellGroups8.getD 10 []) t8keys_p635 [.cells 0 7] = true := by
  decide +kernel

private theorem p_635_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 8) t8keys_p635 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_635_ok :
    PartRawOK (61, 8, 0, 10) t8keys_p635 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p635 t8keys_shard4_ok.l_p635 (by decide +kernel)
    (by decide +kernel) p_635_pb0
    (by rw [t8keys_shard4_ok.l_p635]; decide +kernel) p_635_cb0

private theorem p_652_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 64) (survivorCellGroups8.getD 2 []) t8keys_p652 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_652_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 64) (survivorCellGroups8.getD 2 []) t8keys_p652 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_652_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 64) t8keys_p652 [(0, 777), (777, 309), (1086, 300), (1386, 251)] = true := by
  decide +kernel

private theorem p_652_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 64) t8keys_p652 [(1637, 110)] = true := by
  decide +kernel

private theorem p_part_652_ok :
    PartRawOK (61, 64, 64, 2) t8keys_p652 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 777), (777, 309), (1086, 300), (1386, 251), (1637, 110)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p652 t8keys_shard5_ok.l_p652 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_652_pb0, p_652_pb1, Bool.and_self])
    (by rw [t8keys_shard5_ok.l_p652]; decide +kernel) (by
    have hsp : ([(0, 777), (777, 309), (1086, 300), (1386, 251), (1637, 110)] : List (ℕ × ℕ)) = [(0, 777), (777, 309), (1086, 300), (1386, 251)] ++ [(1637, 110)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_652_cb0, p_652_cb1, Bool.and_self])

private theorem p_659_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 80) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_659_ok :
    PartRawOK (61, 80, 16, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_659_pb0
    rfl rfl

private theorem p_677_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 239) (survivorCellGroups8.getD 13 []) t8keys_p677 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_677_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 239) t8keys_p677 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_677_ok :
    PartRawOK (61, 239, 0, 13) t8keys_p677 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p677 t8keys_shard1_ok.l_p677 (by decide +kernel)
    (by decide +kernel) p_677_pb0
    (by rw [t8keys_shard1_ok.l_p677]; decide +kernel) p_677_cb0

theorem t8_shard_21_ok :
    ∀ e ∈ t8ShardEntries_21, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_21, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_16_ok
  · exact p_part_38_ok
  · exact p_part_52_ok
  · exact p_part_70_ok
  · exact p_part_71_ok
  · exact p_part_99_ok
  · exact p_part_118_ok
  · exact p_part_129_ok
  · exact p_part_135_ok
  · exact p_part_173_ok
  · exact p_part_184_ok
  · exact p_part_221_ok
  · exact p_part_232_ok
  · exact p_part_239_ok
  · exact p_part_246_ok
  · exact p_part_277_ok
  · exact p_part_302_ok
  · exact p_part_310_ok
  · exact p_part_343_ok
  · exact p_part_349_ok
  · exact p_part_352_ok
  · exact p_part_429_ok
  · exact p_part_450_ok
  · exact p_part_460_ok
  · exact p_part_511_ok
  · exact p_part_514_ok
  · exact p_part_526_ok
  · exact p_part_538_ok
  · exact p_part_545_ok
  · exact p_part_558_ok
  · exact p_part_567_ok
  · exact p_part_587_ok
  · exact p_part_597_ok
  · exact p_part_621_ok
  · exact p_part_631_ok
  · exact p_part_635_ok
  · exact p_part_652_ok
  · exact p_part_659_ok
  · exact p_part_677_ok

end Sweep
end KnotVolume
