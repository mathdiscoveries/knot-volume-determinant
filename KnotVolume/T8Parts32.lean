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

def t8ShardMeta_32 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((12, 49, 0, 52), 7, 0),
  ((13, 19, 0, 45), 5, 0),
  ((14, 44, 0, 45), 5, 0),
  ((17, 52, 0, 58), 6, 0),
  ((20, 73, 0, 44), 5, 0),
  ((21, 25, 8, 77), 101, 12),
  ((21, 176, 0, 48), 1, 0),
  ((32, 44, 0, 89), 5, 5),
  ((33, 144, 128, 67), 0, 0),
  ((33, 215, 0, 38), 0, 0),
  ((34, 245, 0, 38), 0, 0),
  ((37, 5, 1, 82), 1, 0),
  ((39, 16, 0, 15), 140, 28),
  ((39, 48, 0, 38), 0, 0),
  ((39, 253, 16, 66), 3, 0),
  ((40, 191, 0, 19), 116, 20),
  ((42, 190, 0, 46), 0, 0),
  ((42, 191, 2, 75), 3, 0),
  ((43, 11, 0, 86), 1, 1),
  ((43, 168, 0, 86), 1, 1),
  ((44, 16, 0, 11), 24, 4),
  ((46, 25, 8, 92), 59, 23),
  ((46, 145, 0, 39), 1, 0),
  ((46, 176, 128, 91), 97, 40),
  ((48, 17, 0, 59), 0, 0),
  ((48, 40, 32, 84), 4, 0),
  ((55, 144, 0, 56), 0, 0),
  ((56, 127, 16, 65), 3, 0),
  ((57, 191, 16, 60), 0, 0),
  ((57, 251, 8, 81), 0, 0),
  ((57, 254, 64, 70), 9, 0),
  ((57, 255, 136, 32), 6, 0),
  ((57, 255, 80, 33), 32, 10),
  ((58, 187, 0, 59), 0, 0),
  ((61, 8, 8, 3), 471, 173),
  ((61, 16, 0, 10), 9, 0),
  ((61, 32, 0, 13), 57, 12),
  ((61, 65, 64, 63), 0, 0),
  ((61, 255, 32, 3), 471, 173),
  ((61, 255, 130, 27), 2, 0)
]

def t8ShardEntries_32 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((12, 49, 0, 52), t8keys_p2, 7, 0),
  ((13, 19, 0, 45), t8keys_p20, 5, 0),
  ((14, 44, 0, 45), t8keys_p29, 5, 0),
  ((17, 52, 0, 58), t8keys_p40, 6, 0),
  ((20, 73, 0, 44), t8keys_p42, 5, 0),
  ((21, 25, 8, 77), t8keys_p54, 101, 12),
  ((21, 176, 0, 48), t8keys_p82, 1, 0),
  ((32, 44, 0, 89), t8keys_p29, 5, 5),
  ((33, 144, 128, 67), ([] : List ℕ), 0, 0),
  ((33, 215, 0, 38), ([] : List ℕ), 0, 0),
  ((34, 245, 0, 38), ([] : List ℕ), 0, 0),
  ((37, 5, 1, 82), t8keys_p180, 1, 0),
  ((39, 16, 0, 15), t8keys_p211, 140, 28),
  ((39, 48, 0, 38), ([] : List ℕ), 0, 0),
  ((39, 253, 16, 66), t8keys_p234, 3, 0),
  ((40, 191, 0, 19), t8keys_p240, 116, 20),
  ((42, 190, 0, 46), ([] : List ℕ), 0, 0),
  ((42, 191, 2, 75), t8keys_p241, 3, 0),
  ((43, 11, 0, 86), t8keys_p294, 1, 1),
  ((43, 168, 0, 86), t8keys_p336, 1, 1),
  ((44, 16, 0, 11), t8keys_p341, 24, 4),
  ((46, 25, 8, 92), t8keys_p377, 59, 23),
  ((46, 145, 0, 39), t8keys_p78, 1, 0),
  ((46, 176, 128, 91), t8keys_p413, 97, 40),
  ((48, 17, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 40, 32, 84), t8keys_p433, 4, 0),
  ((55, 144, 0, 56), ([] : List ℕ), 0, 0),
  ((56, 127, 16, 65), t8keys_p512, 3, 0),
  ((57, 191, 16, 60), ([] : List ℕ), 0, 0),
  ((57, 251, 8, 81), ([] : List ℕ), 0, 0),
  ((57, 254, 64, 70), t8keys_p566, 9, 0),
  ((57, 255, 136, 32), t8keys_p593, 6, 0),
  ((57, 255, 80, 33), t8keys_p595, 32, 10),
  ((58, 187, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 8, 8, 3), t8keys_p636, 471, 173),
  ((61, 16, 0, 10), t8keys_p637, 9, 0),
  ((61, 32, 0, 13), t8keys_p641, 57, 12),
  ((61, 65, 64, 63), ([] : List ℕ), 0, 0),
  ((61, 255, 32, 3), t8keys_p700, 471, 173),
  ((61, 255, 130, 27), t8keys_p706, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_18_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 49) (survivorCellGroups8.getD 52 []) t8keys_p2 [.cells 0 4] = true := by
  decide +kernel

private theorem p_18_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 49) t8keys_p2 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_18_ok :
    PartRawOK (12, 49, 0, 52) t8keys_p2 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard6_ok.v_p2 t8keys_shard6_ok.l_p2 (by decide +kernel)
    (by decide +kernel) p_18_pb0
    (by rw [t8keys_shard6_ok.l_p2]; decide +kernel) p_18_cb0

private theorem p_20_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 19) (survivorCellGroups8.getD 45 []) t8keys_p20 [.cells 0 3] = true := by
  decide +kernel

private theorem p_20_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 19) t8keys_p20 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_20_ok :
    PartRawOK (13, 19, 0, 45) t8keys_p20 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard0_ok.v_p20 t8keys_shard0_ok.l_p20 (by decide +kernel)
    (by decide +kernel) p_20_pb0
    (by rw [t8keys_shard0_ok.l_p20]; decide +kernel) p_20_cb0

private theorem p_29_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 44) (survivorCellGroups8.getD 45 []) t8keys_p29 [.cells 0 3] = true := by
  decide +kernel

private theorem p_29_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 44) t8keys_p29 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_29_ok :
    PartRawOK (14, 44, 0, 45) t8keys_p29 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard2_ok.v_p29 t8keys_shard2_ok.l_p29 (by decide +kernel)
    (by decide +kernel) p_29_pb0
    (by rw [t8keys_shard2_ok.l_p29]; decide +kernel) p_29_cb0

private theorem p_40_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 52) (survivorCellGroups8.getD 58 []) t8keys_p40 [.cells 0 3] = true := by
  decide +kernel

private theorem p_40_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 52) t8keys_p40 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_40_ok :
    PartRawOK (17, 52, 0, 58) t8keys_p40 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard3_ok.v_p40 t8keys_shard3_ok.l_p40 (by decide +kernel)
    (by decide +kernel) p_40_pb0
    (by rw [t8keys_shard3_ok.l_p40]; decide +kernel) p_40_cb0

private theorem p_42_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 73) (survivorCellGroups8.getD 44 []) t8keys_p42 [.cells 0 4] = true := by
  decide +kernel

private theorem p_42_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 73) t8keys_p42 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_42_ok :
    PartRawOK (20, 73, 0, 44) t8keys_p42 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard7_ok.v_p42 t8keys_shard7_ok.l_p42 (by decide +kernel)
    (by decide +kernel) p_42_pb0
    (by rw [t8keys_shard7_ok.l_p42]; decide +kernel) p_42_cb0

private theorem p_54_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_21 (bitsOf8 25) (survivorCellGroups8.getD 77 []) t8keys_p54 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_54_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 25) t8keys_p54 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_54_ok :
    PartRawOK (21, 25, 8, 77) t8keys_p54 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard0_ok.v_p54 t8keys_shard0_ok.l_p54 (by decide +kernel)
    (by decide +kernel) p_54_pb0
    (by rw [t8keys_shard0_ok.l_p54]; decide +kernel) p_54_cb0

private theorem p_82_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 176) (survivorCellGroups8.getD 48 []) t8keys_p82 [.cells 0 2] = true := by
  decide +kernel

private theorem p_82_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 176) t8keys_p82 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_82_ok :
    PartRawOK (21, 176, 0, 48) t8keys_p82 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard3_ok.v_p82 t8keys_shard3_ok.l_p82 (by decide +kernel)
    (by decide +kernel) p_82_pb0
    (by rw [t8keys_shard3_ok.l_p82]; decide +kernel) p_82_cb0

private theorem p_105_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 44) (survivorCellGroups8.getD 89 []) t8keys_p29 [.cells 0 3] = true := by
  decide +kernel

private theorem p_105_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 44) t8keys_p29 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_105_ok :
    PartRawOK (32, 44, 0, 89) t8keys_p29 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard2_ok.v_p29 t8keys_shard2_ok.l_p29 (by decide +kernel)
    (by decide +kernel) p_105_pb0
    (by rw [t8keys_shard2_ok.l_p29]; decide +kernel) p_105_cb0

private theorem p_119_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_33 (bitsOf8 144) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_119_ok :
    PartRawOK (33, 144, 128, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_119_pb0
    rfl rfl

private theorem p_121_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 215) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_121_ok :
    PartRawOK (33, 215, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_121_pb0
    rfl rfl

private theorem p_156_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 245) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_156_ok :
    PartRawOK (34, 245, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_156_pb0
    rfl rfl

private theorem p_180_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 1) t8Trees_37 (bitsOf8 5) (survivorCellGroups8.getD 82 []) t8keys_p180 [.cells 0 8] = true := by
  decide +kernel

private theorem p_180_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 5) t8keys_p180 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_180_ok :
    PartRawOK (37, 5, 1, 82) t8keys_p180 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard4_ok.v_p180 t8keys_shard4_ok.l_p180 (by decide +kernel)
    (by decide +kernel) p_180_pb0
    (by rw [t8keys_shard4_ok.l_p180]; decide +kernel) p_180_cb0

private theorem p_211_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 16) (survivorCellGroups8.getD 15 []) t8keys_p211 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_211_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 16) t8keys_p211 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_211_ok :
    PartRawOK (39, 16, 0, 15) t8keys_p211 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard2_ok.v_p211 t8keys_shard2_ok.l_p211 (by decide +kernel)
    (by decide +kernel) p_211_pb0
    (by rw [t8keys_shard2_ok.l_p211]; decide +kernel) p_211_cb0

private theorem p_218_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 48) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_218_ok :
    PartRawOK (39, 48, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_218_pb0
    rfl rfl

private theorem p_234_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_39 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p234 [.cells 0 8] = true := by
  decide +kernel

private theorem p_234_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 253) t8keys_p234 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_234_ok :
    PartRawOK (39, 253, 16, 66) t8keys_p234 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard3_ok.v_p234 t8keys_shard3_ok.l_p234 (by decide +kernel)
    (by decide +kernel) p_234_pb0
    (by rw [t8keys_shard3_ok.l_p234]; decide +kernel) p_234_cb0

private theorem p_240_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 191) (survivorCellGroups8.getD 19 []) t8keys_p240 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_240_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 191) t8keys_p240 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_240_ok :
    PartRawOK (40, 191, 0, 19) t8keys_p240 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard7_ok.v_p240 t8keys_shard7_ok.l_p240 (by decide +kernel)
    (by decide +kernel) p_240_pb0
    (by rw [t8keys_shard7_ok.l_p240]; decide +kernel) p_240_cb0

private theorem p_275_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 190) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_275_ok :
    PartRawOK (42, 190, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_275_pb0
    rfl rfl

private theorem p_278_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_42 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p241 [.cells 0 8] = true := by
  decide +kernel

private theorem p_278_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 191) t8keys_p241 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_278_ok :
    PartRawOK (42, 191, 2, 75) t8keys_p241 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard4_ok.v_p241 t8keys_shard4_ok.l_p241 (by decide +kernel)
    (by decide +kernel) p_278_pb0
    (by rw [t8keys_shard4_ok.l_p241]; decide +kernel) p_278_cb0

private theorem p_294_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 11) (survivorCellGroups8.getD 86 []) t8keys_p294 [.cells 0 1] = true := by
  decide +kernel

private theorem p_294_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 11) t8keys_p294 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_294_ok :
    PartRawOK (43, 11, 0, 86) t8keys_p294 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p294 t8keys_shard5_ok.l_p294 (by decide +kernel)
    (by decide +kernel) p_294_pb0
    (by rw [t8keys_shard5_ok.l_p294]; decide +kernel) p_294_cb0

private theorem p_336_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 168) (survivorCellGroups8.getD 86 []) t8keys_p336 [.cells 0 1] = true := by
  decide +kernel

private theorem p_336_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 168) t8keys_p336 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_336_ok :
    PartRawOK (43, 168, 0, 86) t8keys_p336 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p336 t8keys_shard4_ok.l_p336 (by decide +kernel)
    (by decide +kernel) p_336_pb0
    (by rw [t8keys_shard4_ok.l_p336]; decide +kernel) p_336_cb0

private theorem p_341_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 16) (survivorCellGroups8.getD 11 []) t8keys_p341 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_341_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_44 (bitsOf8 16) t8keys_p341 [(0, 24)] = true := by
  decide +kernel

private theorem p_part_341_ok :
    PartRawOK (44, 16, 0, 11) t8keys_p341 24 4 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 24)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    t8keys_shard6_ok.v_p341 t8keys_shard6_ok.l_p341 (by decide +kernel)
    (by decide +kernel) p_341_pb0
    (by rw [t8keys_shard6_ok.l_p341]; decide +kernel) p_341_cb0

private theorem p_377_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_46 (bitsOf8 25) (survivorCellGroups8.getD 92 []) t8keys_p377 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_377_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 25) t8keys_p377 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_377_ok :
    PartRawOK (46, 25, 8, 92) t8keys_p377 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p377 t8keys_shard7_ok.l_p377 (by decide +kernel)
    (by decide +kernel) p_377_pb0
    (by rw [t8keys_shard7_ok.l_p377]; decide +kernel) p_377_cb0

private theorem p_408_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 145) (survivorCellGroups8.getD 39 []) t8keys_p78 [.cells 0 1] = true := by
  decide +kernel

private theorem p_408_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 145) t8keys_p78 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_408_ok :
    PartRawOK (46, 145, 0, 39) t8keys_p78 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard1_ok.v_p78 t8keys_shard1_ok.l_p78 (by decide +kernel)
    (by decide +kernel) p_408_pb0
    (by rw [t8keys_shard1_ok.l_p78]; decide +kernel) p_408_cb0

private theorem p_413_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_46 (bitsOf8 176) (survivorCellGroups8.getD 91 []) t8keys_p413 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_413_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 176) t8keys_p413 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_413_ok :
    PartRawOK (46, 176, 128, 91) t8keys_p413 97 40 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard1_ok.v_p413 t8keys_shard1_ok.l_p413 (by decide +kernel)
    (by decide +kernel) p_413_pb0
    (by rw [t8keys_shard1_ok.l_p413]; decide +kernel) p_413_cb0

private theorem p_426_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 17) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_426_ok :
    PartRawOK (48, 17, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_426_pb0
    rfl rfl

private theorem p_433_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 32) t8Trees_48 (bitsOf8 40) (survivorCellGroups8.getD 84 []) t8keys_p433 [.cells 0 8] = true := by
  decide +kernel

private theorem p_433_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 40) t8keys_p433 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_433_ok :
    PartRawOK (48, 40, 32, 84) t8keys_p433 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard1_ok.v_p433 t8keys_shard1_ok.l_p433 (by decide +kernel)
    (by decide +kernel) p_433_pb0
    (by rw [t8keys_shard1_ok.l_p433]; decide +kernel) p_433_cb0

private theorem p_502_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 144) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_502_ok :
    PartRawOK (55, 144, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_502_pb0
    rfl rfl

private theorem p_512_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 65 []) t8keys_p512 [.cells 0 8] = true := by
  decide +kernel

private theorem p_512_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 127) t8keys_p512 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_512_ok :
    PartRawOK (56, 127, 16, 65) t8keys_p512 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard7_ok.v_p512 t8keys_shard7_ok.l_p512 (by decide +kernel)
    (by decide +kernel) p_512_pb0
    (by rw [t8keys_shard7_ok.l_p512]; decide +kernel) p_512_cb0

private theorem p_531_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 191) (survivorCellGroups8.getD 60 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_531_ok :
    PartRawOK (57, 191, 16, 60) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_531_pb0
    rfl rfl

private theorem p_552_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 81 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_552_ok :
    PartRawOK (57, 251, 8, 81) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_552_pb0
    rfl rfl

private theorem p_566_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 70 []) t8keys_p566 [.cells 0 10, .cells 10 1] = true := by
  decide +kernel

private theorem p_566_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p566 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_566_ok :
    PartRawOK (57, 254, 64, 70) t8keys_p566 9 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 10, .cells 10 1]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p566 t8keys_shard2_ok.l_p566 (by decide +kernel)
    (by decide +kernel) p_566_pb0
    (by rw [t8keys_shard2_ok.l_p566]; decide +kernel) p_566_cb0

private theorem p_593_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 136) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 32 []) t8keys_p593 [.cells 0 3] = true := by
  decide +kernel

private theorem p_593_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p593 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_593_ok :
    PartRawOK (57, 255, 136, 32) t8keys_p593 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard5_ok.v_p593 t8keys_shard5_ok.l_p593 (by decide +kernel)
    (by decide +kernel) p_593_pb0
    (by rw [t8keys_shard5_ok.l_p593]; decide +kernel) p_593_cb0

private theorem p_595_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 80) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 33 []) t8keys_p595 [.cells 0 13] = true := by
  decide +kernel

private theorem p_595_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p595 [(0, 32)] = true := by
  decide +kernel

private theorem p_part_595_ok :
    PartRawOK (57, 255, 80, 33) t8keys_p595 32 10 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 13]) (cchunks := [(0, 32)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p595 t8keys_shard3_ok.l_p595 (by decide +kernel)
    (by decide +kernel) p_595_pb0
    (by rw [t8keys_shard3_ok.l_p595]; decide +kernel) p_595_cb0

private theorem p_613_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 187) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_613_ok :
    PartRawOK (58, 187, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_613_pb0
    rfl rfl

private theorem p_636_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 8) (survivorCellGroups8.getD 3 []) t8keys_p636 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_636_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 8) t8keys_p636 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_636_ok :
    PartRawOK (61, 8, 8, 3) t8keys_p636 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p636 t8keys_shard7_ok.l_p636 (by decide +kernel)
    (by decide +kernel) p_636_pb0
    (by rw [t8keys_shard7_ok.l_p636]; decide +kernel) p_636_cb0

private theorem p_637_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 16) (survivorCellGroups8.getD 10 []) t8keys_p637 [.cells 0 7] = true := by
  decide +kernel

private theorem p_637_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 16) t8keys_p637 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_637_ok :
    PartRawOK (61, 16, 0, 10) t8keys_p637 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p637 t8keys_shard6_ok.l_p637 (by decide +kernel)
    (by decide +kernel) p_637_pb0
    (by rw [t8keys_shard6_ok.l_p637]; decide +kernel) p_637_cb0

private theorem p_641_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 32) (survivorCellGroups8.getD 13 []) t8keys_p641 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_641_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 32) t8keys_p641 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_641_ok :
    PartRawOK (61, 32, 0, 13) t8keys_p641 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p641 t8keys_shard0_ok.l_p641 (by decide +kernel)
    (by decide +kernel) p_641_pb0
    (by rw [t8keys_shard0_ok.l_p641]; decide +kernel) p_641_cb0

private theorem p_654_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 65) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_654_ok :
    PartRawOK (61, 65, 64, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_654_pb0
    rfl rfl

private theorem p_700_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 3 []) t8keys_p700 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_700_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p700 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_700_ok :
    PartRawOK (61, 255, 32, 3) t8keys_p700 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p700 t8keys_shard7_ok.l_p700 (by decide +kernel)
    (by decide +kernel) p_700_pb0
    (by rw [t8keys_shard7_ok.l_p700]; decide +kernel) p_700_cb0

private theorem p_706_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 130) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p706 [.cells 0 4] = true := by
  decide +kernel

private theorem p_706_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p706 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_706_ok :
    PartRawOK (61, 255, 130, 27) t8keys_p706 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p706 t8keys_shard1_ok.l_p706 (by decide +kernel)
    (by decide +kernel) p_706_pb0
    (by rw [t8keys_shard1_ok.l_p706]; decide +kernel) p_706_cb0

theorem t8_shard_32_ok :
    ∀ e ∈ t8ShardEntries_32, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_32, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_18_ok
  · exact p_part_20_ok
  · exact p_part_29_ok
  · exact p_part_40_ok
  · exact p_part_42_ok
  · exact p_part_54_ok
  · exact p_part_82_ok
  · exact p_part_105_ok
  · exact p_part_119_ok
  · exact p_part_121_ok
  · exact p_part_156_ok
  · exact p_part_180_ok
  · exact p_part_211_ok
  · exact p_part_218_ok
  · exact p_part_234_ok
  · exact p_part_240_ok
  · exact p_part_275_ok
  · exact p_part_278_ok
  · exact p_part_294_ok
  · exact p_part_336_ok
  · exact p_part_341_ok
  · exact p_part_377_ok
  · exact p_part_408_ok
  · exact p_part_413_ok
  · exact p_part_426_ok
  · exact p_part_433_ok
  · exact p_part_502_ok
  · exact p_part_512_ok
  · exact p_part_531_ok
  · exact p_part_552_ok
  · exact p_part_566_ok
  · exact p_part_593_ok
  · exact p_part_595_ok
  · exact p_part_613_ok
  · exact p_part_636_ok
  · exact p_part_637_ok
  · exact p_part_641_ok
  · exact p_part_654_ok
  · exact p_part_700_ok
  · exact p_part_706_ok

end Sweep
end KnotVolume
