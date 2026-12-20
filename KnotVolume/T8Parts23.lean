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
public import KnotVolume.T8Keys4
public import KnotVolume.T8Keys6
public import KnotVolume.T8Keys7

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_23 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((11, 56, 0, 52), 7, 0),
  ((16, 52, 0, 23), 6, 0),
  ((21, 41, 0, 48), 1, 0),
  ((21, 52, 4, 76), 113, 16),
  ((21, 97, 64, 77), 101, 12),
  ((31, 42, 0, 89), 5, 5),
  ((33, 48, 32, 66), 3, 0),
  ((33, 223, 2, 34), 0, 0),
  ((34, 16, 0, 15), 140, 28),
  ((34, 253, 4, 67), 0, 0),
  ((34, 253, 8, 66), 3, 0),
  ((36, 11, 0, 89), 5, 5),
  ((39, 207, 0, 57), 0, 0),
  ((40, 175, 0, 54), 0, 0),
  ((41, 191, 1, 74), 3, 0),
  ((43, 13, 0, 43), 1, 0),
  ((43, 42, 2, 93), 94, 54),
  ((44, 10, 0, 42), 0, 0),
  ((46, 50, 0, 88), 1, 1),
  ((46, 168, 0, 39), 1, 0),
  ((48, 9, 1, 84), 4, 0),
  ((48, 16, 0, 24), 18, 0),
  ((49, 52, 0, 53), 6, 0),
  ((52, 48, 16, 65), 3, 0),
  ((55, 3, 2, 82), 1, 0),
  ((56, 111, 0, 49), 0, 0),
  ((57, 239, 32, 69), 13, 0),
  ((57, 247, 4, 72), 0, 0),
  ((57, 255, 3, 29), 60, 25),
  ((58, 127, 4, 84), 4, 0),
  ((58, 159, 0, 59), 0, 0),
  ((61, 6, 4, 64), 0, 0),
  ((61, 33, 33, 26), 1, 0),
  ((61, 65, 65, 25), 7, 0),
  ((61, 239, 8, 63), 0, 0),
  ((61, 251, 0, 13), 57, 12),
  ((61, 255, 128, 2), 1747, 798),
  ((61, 255, 36, 27), 2, 0)
]

def t8ShardEntries_23 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((11, 56, 0, 52), t8keys_p3, 7, 0),
  ((16, 52, 0, 23), t8keys_p35, 6, 0),
  ((21, 41, 0, 48), t8keys_p60, 1, 0),
  ((21, 52, 4, 76), t8keys_p69, 113, 16),
  ((21, 97, 64, 77), t8keys_p75, 101, 12),
  ((31, 42, 0, 89), t8keys_p28, 5, 5),
  ((33, 48, 32, 66), t8keys_p117, 3, 0),
  ((33, 223, 2, 34), ([] : List ℕ), 0, 0),
  ((34, 16, 0, 15), t8keys_p109, 140, 28),
  ((34, 253, 4, 67), ([] : List ℕ), 0, 0),
  ((34, 253, 8, 66), t8keys_p131, 3, 0),
  ((36, 11, 0, 89), t8keys_p162, 5, 5),
  ((39, 207, 0, 57), ([] : List ℕ), 0, 0),
  ((40, 175, 0, 54), ([] : List ℕ), 0, 0),
  ((41, 191, 1, 74), t8keys_p259, 3, 0),
  ((43, 13, 0, 43), t8keys_p296, 1, 0),
  ((43, 42, 2, 93), t8keys_p314, 94, 54),
  ((44, 10, 0, 42), ([] : List ℕ), 0, 0),
  ((46, 50, 0, 88), t8keys_p66, 1, 1),
  ((46, 168, 0, 39), t8keys_p336, 1, 0),
  ((48, 9, 1, 84), t8keys_p420, 4, 0),
  ((48, 16, 0, 24), t8keys_p425, 18, 0),
  ((49, 52, 0, 53), t8keys_p447, 6, 0),
  ((52, 48, 16, 65), t8keys_p458, 3, 0),
  ((55, 3, 2, 82), t8keys_p484, 1, 0),
  ((56, 111, 0, 49), ([] : List ℕ), 0, 0),
  ((57, 239, 32, 69), t8keys_p541, 13, 0),
  ((57, 247, 4, 72), ([] : List ℕ), 0, 0),
  ((57, 255, 3, 29), t8keys_p577, 60, 25),
  ((58, 127, 4, 84), t8keys_p606, 4, 0),
  ((58, 159, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 6, 4, 64), ([] : List ℕ), 0, 0),
  ((61, 33, 33, 26), t8keys_p643, 1, 0),
  ((61, 65, 65, 25), t8keys_p655, 7, 0),
  ((61, 239, 8, 63), ([] : List ℕ), 0, 0),
  ((61, 251, 0, 13), t8keys_p687, 57, 12),
  ((61, 255, 128, 2), t8keys_p702, 1747, 798),
  ((61, 255, 36, 27), t8keys_p709, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_13_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 56) (survivorCellGroups8.getD 52 []) t8keys_p3 [.cells 0 4] = true := by
  decide +kernel

private theorem p_13_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 56) t8keys_p3 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_13_ok :
    PartRawOK (11, 56, 0, 52) t8keys_p3 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard7_ok.v_p3 t8keys_shard7_ok.l_p3 (by decide +kernel)
    (by decide +kernel) p_13_pb0
    (by rw [t8keys_shard7_ok.l_p3]; decide +kernel) p_13_cb0

private theorem p_35_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_16 (bitsOf8 52) (survivorCellGroups8.getD 23 []) t8keys_p35 [.cells 0 3] = true := by
  decide +kernel

private theorem p_35_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_16 (bitsOf8 52) t8keys_p35 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_35_ok :
    PartRawOK (16, 52, 0, 23) t8keys_p35 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_16 t8_trees_ok.nerve_16
    (by decide +kernel)
    t8keys_shard2_ok.v_p35 t8keys_shard2_ok.l_p35 (by decide +kernel)
    (by decide +kernel) p_35_pb0
    (by rw [t8keys_shard2_ok.l_p35]; decide +kernel) p_35_cb0

private theorem p_60_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 41) (survivorCellGroups8.getD 48 []) t8keys_p60 [.cells 0 2] = true := by
  decide +kernel

private theorem p_60_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 41) t8keys_p60 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_60_ok :
    PartRawOK (21, 41, 0, 48) t8keys_p60 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard1_ok.v_p60 t8keys_shard1_ok.l_p60 (by decide +kernel)
    (by decide +kernel) p_60_pb0
    (by rw [t8keys_shard1_ok.l_p60]; decide +kernel) p_60_cb0

private theorem p_69_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_21 (bitsOf8 52) (survivorCellGroups8.getD 76 []) t8keys_p69 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_69_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 52) t8keys_p69 [(0, 113)] = true := by
  decide +kernel

private theorem p_part_69_ok :
    PartRawOK (21, 52, 4, 76) t8keys_p69 113 16 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 113)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p69 t8keys_shard7_ok.l_p69 (by decide +kernel)
    (by decide +kernel) p_69_pb0
    (by rw [t8keys_shard7_ok.l_p69]; decide +kernel) p_69_cb0

private theorem p_75_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 64) t8Trees_21 (bitsOf8 97) (survivorCellGroups8.getD 77 []) t8keys_p75 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_75_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 97) t8keys_p75 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_75_ok :
    PartRawOK (21, 97, 64, 77) t8keys_p75 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p75 t8keys_shard7_ok.l_p75 (by decide +kernel)
    (by decide +kernel) p_75_pb0
    (by rw [t8keys_shard7_ok.l_p75]; decide +kernel) p_75_cb0

private theorem p_96_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 42) (survivorCellGroups8.getD 89 []) t8keys_p28 [.cells 0 3] = true := by
  decide +kernel

private theorem p_96_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 42) t8keys_p28 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_96_ok :
    PartRawOK (31, 42, 0, 89) t8keys_p28 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard0_ok.v_p28 t8keys_shard0_ok.l_p28 (by decide +kernel)
    (by decide +kernel) p_96_pb0
    (by rw [t8keys_shard0_ok.l_p28]; decide +kernel) p_96_cb0

private theorem p_117_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_33 (bitsOf8 48) (survivorCellGroups8.getD 66 []) t8keys_p117 [.cells 0 8] = true := by
  decide +kernel

private theorem p_117_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 48) t8keys_p117 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_117_ok :
    PartRawOK (33, 48, 32, 66) t8keys_p117 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard6_ok.v_p117 t8keys_shard6_ok.l_p117 (by decide +kernel)
    (by decide +kernel) p_117_pb0
    (by rw [t8keys_shard6_ok.l_p117]; decide +kernel) p_117_cb0

private theorem p_123_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_33 (bitsOf8 223) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_123_ok :
    PartRawOK (33, 223, 2, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_123_pb0
    rfl rfl

private theorem p_137_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 16) (survivorCellGroups8.getD 15 []) t8keys_p109 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_137_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 16) t8keys_p109 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_137_ok :
    PartRawOK (34, 16, 0, 15) t8keys_p109 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard7_ok.v_p109 t8keys_shard7_ok.l_p109 (by decide +kernel)
    (by decide +kernel) p_137_pb0
    (by rw [t8keys_shard7_ok.l_p109]; decide +kernel) p_137_cb0

private theorem p_158_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_34 (bitsOf8 253) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_158_ok :
    PartRawOK (34, 253, 4, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_158_pb0
    rfl rfl

private theorem p_159_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_34 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p131 [.cells 0 8] = true := by
  decide +kernel

private theorem p_159_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 253) t8keys_p131 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_159_ok :
    PartRawOK (34, 253, 8, 66) t8keys_p131 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard4_ok.v_p131 t8keys_shard4_ok.l_p131 (by decide +kernel)
    (by decide +kernel) p_159_pb0
    (by rw [t8keys_shard4_ok.l_p131]; decide +kernel) p_159_cb0

private theorem p_170_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 11) (survivorCellGroups8.getD 89 []) t8keys_p162 [.cells 0 3] = true := by
  decide +kernel

private theorem p_170_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 11) t8keys_p162 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_170_ok :
    PartRawOK (36, 11, 0, 89) t8keys_p162 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard7_ok.v_p162 t8keys_shard7_ok.l_p162 (by decide +kernel)
    (by decide +kernel) p_170_pb0
    (by rw [t8keys_shard7_ok.l_p162]; decide +kernel) p_170_cb0

private theorem p_222_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 207) (survivorCellGroups8.getD 57 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_222_ok :
    PartRawOK (39, 207, 0, 57) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_222_pb0
    rfl rfl

private theorem p_236_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 175) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_236_ok :
    PartRawOK (40, 175, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_236_pb0
    rfl rfl

private theorem p_259_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_41 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p259 [.cells 0 8] = true := by
  decide +kernel

private theorem p_259_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 191) t8keys_p259 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_259_ok :
    PartRawOK (41, 191, 1, 74) t8keys_p259 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard0_ok.v_p259 t8keys_shard0_ok.l_p259 (by decide +kernel)
    (by decide +kernel) p_259_pb0
    (by rw [t8keys_shard0_ok.l_p259]; decide +kernel) p_259_cb0

private theorem p_296_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 13) (survivorCellGroups8.getD 43 []) t8keys_p296 [.cells 0 1] = true := by
  decide +kernel

private theorem p_296_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 13) t8keys_p296 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_296_ok :
    PartRawOK (43, 13, 0, 43) t8keys_p296 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard6_ok.v_p296 t8keys_shard6_ok.l_p296 (by decide +kernel)
    (by decide +kernel) p_296_pb0
    (by rw [t8keys_shard6_ok.l_p296]; decide +kernel) p_296_cb0

private theorem p_314_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_43 (bitsOf8 42) (survivorCellGroups8.getD 93 []) t8keys_p314 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_314_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 42) t8keys_p314 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_314_ok :
    PartRawOK (43, 42, 2, 93) t8keys_p314 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard0_ok.v_p314 t8keys_shard0_ok.l_p314 (by decide +kernel)
    (by decide +kernel) p_314_pb0
    (by rw [t8keys_shard0_ok.l_p314]; decide +kernel) p_314_cb0

private theorem p_339_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 10) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_339_ok :
    PartRawOK (44, 10, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_339_pb0
    rfl rfl

private theorem p_391_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 50) (survivorCellGroups8.getD 88 []) t8keys_p66 [.cells 0 2] = true := by
  decide +kernel

private theorem p_391_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 50) t8keys_p66 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_391_ok :
    PartRawOK (46, 50, 0, 88) t8keys_p66 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p66 t8keys_shard2_ok.l_p66 (by decide +kernel)
    (by decide +kernel) p_391_pb0
    (by rw [t8keys_shard2_ok.l_p66]; decide +kernel) p_391_cb0

private theorem p_410_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 168) (survivorCellGroups8.getD 39 []) t8keys_p336 [.cells 0 1] = true := by
  decide +kernel

private theorem p_410_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 168) t8keys_p336 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_410_ok :
    PartRawOK (46, 168, 0, 39) t8keys_p336 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard4_ok.v_p336 t8keys_shard4_ok.l_p336 (by decide +kernel)
    (by decide +kernel) p_410_pb0
    (by rw [t8keys_shard4_ok.l_p336]; decide +kernel) p_410_cb0

private theorem p_420_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 1) t8Trees_48 (bitsOf8 9) (survivorCellGroups8.getD 84 []) t8keys_p420 [.cells 0 8] = true := by
  decide +kernel

private theorem p_420_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 9) t8keys_p420 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_420_ok :
    PartRawOK (48, 9, 1, 84) t8keys_p420 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard7_ok.v_p420 t8keys_shard7_ok.l_p420 (by decide +kernel)
    (by decide +kernel) p_420_pb0
    (by rw [t8keys_shard7_ok.l_p420]; decide +kernel) p_420_cb0

private theorem p_425_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 16) (survivorCellGroups8.getD 24 []) t8keys_p425 [.cells 0 4, .cells 4 2] = true := by
  decide +kernel

private theorem p_425_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 16) t8keys_p425 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_425_ok :
    PartRawOK (48, 16, 0, 24) t8keys_p425 18 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 4, .cells 4 2]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard6_ok.v_p425 t8keys_shard6_ok.l_p425 (by decide +kernel)
    (by decide +kernel) p_425_pb0
    (by rw [t8keys_shard6_ok.l_p425]; decide +kernel) p_425_cb0

private theorem p_447_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 52) (survivorCellGroups8.getD 53 []) t8keys_p447 [.cells 0 4] = true := by
  decide +kernel

private theorem p_447_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 52) t8keys_p447 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_447_ok :
    PartRawOK (49, 52, 0, 53) t8keys_p447 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard2_ok.v_p447 t8keys_shard2_ok.l_p447 (by decide +kernel)
    (by decide +kernel) p_447_pb0
    (by rw [t8keys_shard2_ok.l_p447]; decide +kernel) p_447_cb0

private theorem p_458_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_52 (bitsOf8 48) (survivorCellGroups8.getD 65 []) t8keys_p458 [.cells 0 8] = true := by
  decide +kernel

private theorem p_458_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 48) t8keys_p458 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_458_ok :
    PartRawOK (52, 48, 16, 65) t8keys_p458 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard6_ok.v_p458 t8keys_shard6_ok.l_p458 (by decide +kernel)
    (by decide +kernel) p_458_pb0
    (by rw [t8keys_shard6_ok.l_p458]; decide +kernel) p_458_cb0

private theorem p_484_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 2) t8Trees_55 (bitsOf8 3) (survivorCellGroups8.getD 82 []) t8keys_p484 [.cells 0 8] = true := by
  decide +kernel

private theorem p_484_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 3) t8keys_p484 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_484_ok :
    PartRawOK (55, 3, 2, 82) t8keys_p484 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard6_ok.v_p484 t8keys_shard6_ok.l_p484 (by decide +kernel)
    (by decide +kernel) p_484_pb0
    (by rw [t8keys_shard6_ok.l_p484]; decide +kernel) p_484_cb0

private theorem p_504_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 111) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_504_ok :
    PartRawOK (56, 111, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_504_pb0
    rfl rfl

private theorem p_541_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 69 []) t8keys_p541 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_541_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p541 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_541_ok :
    PartRawOK (57, 239, 32, 69) t8keys_p541 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard0_ok.v_p541 t8keys_shard0_ok.l_p541 (by decide +kernel)
    (by decide +kernel) p_541_pb0
    (by rw [t8keys_shard0_ok.l_p541]; decide +kernel) p_541_cb0

private theorem p_546_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 247) (survivorCellGroups8.getD 72 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_546_ok :
    PartRawOK (57, 247, 4, 72) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_546_pb0
    rfl rfl

private theorem p_577_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 3) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p577 [.cells 0 19] = true := by
  decide +kernel

private theorem p_577_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p577 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_577_ok :
    PartRawOK (57, 255, 3, 29) t8keys_p577 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard7_ok.v_p577 t8keys_shard7_ok.l_p577 (by decide +kernel)
    (by decide +kernel) p_577_pb0
    (by rw [t8keys_shard7_ok.l_p577]; decide +kernel) p_577_cb0

private theorem p_606_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 4) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p606 [.cells 0 8] = true := by
  decide +kernel

private theorem p_606_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p606 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_606_ok :
    PartRawOK (58, 127, 4, 84) t8keys_p606 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard1_ok.v_p606 t8keys_shard1_ok.l_p606 (by decide +kernel)
    (by decide +kernel) p_606_pb0
    (by rw [t8keys_shard1_ok.l_p606]; decide +kernel) p_606_cb0

private theorem p_610_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 159) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_610_ok :
    PartRawOK (58, 159, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_610_pb0
    rfl rfl

private theorem p_633_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 6) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_633_ok :
    PartRawOK (61, 6, 4, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_633_pb0
    rfl rfl

private theorem p_643_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 33) t8Trees_61 (bitsOf8 33) (survivorCellGroups8.getD 26 []) t8keys_p643 [.cells 0 2] = true := by
  decide +kernel

private theorem p_643_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 33) t8keys_p643 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_643_ok :
    PartRawOK (61, 33, 33, 26) t8keys_p643 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p643 t8keys_shard0_ok.l_p643 (by decide +kernel)
    (by decide +kernel) p_643_pb0
    (by rw [t8keys_shard0_ok.l_p643]; decide +kernel) p_643_cb0

private theorem p_655_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 65) t8Trees_61 (bitsOf8 65) (survivorCellGroups8.getD 25 []) t8keys_p655 [.cells 0 7] = true := by
  decide +kernel

private theorem p_655_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 65) t8keys_p655 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_655_ok :
    PartRawOK (61, 65, 65, 25) t8keys_p655 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p655 t8keys_shard7_ok.l_p655 (by decide +kernel)
    (by decide +kernel) p_655_pb0
    (by rw [t8keys_shard7_ok.l_p655]; decide +kernel) p_655_cb0

private theorem p_679_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 239) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_679_ok :
    PartRawOK (61, 239, 8, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_679_pb0
    rfl rfl

private theorem p_687_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 251) (survivorCellGroups8.getD 13 []) t8keys_p687 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_687_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 251) t8keys_p687 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_687_ok :
    PartRawOK (61, 251, 0, 13) t8keys_p687 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p687 t8keys_shard2_ok.l_p687 (by decide +kernel)
    (by decide +kernel) p_687_pb0
    (by rw [t8keys_shard2_ok.l_p687]; decide +kernel) p_687_cb0

private theorem p_702_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p702 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_702_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p702 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_702_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p702 [(0, 786), (786, 302), (1088, 296), (1384, 253)] = true := by
  decide +kernel

private theorem p_702_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p702 [(1637, 110)] = true := by
  decide +kernel

private theorem p_part_702_ok :
    PartRawOK (61, 255, 128, 2) t8keys_p702 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 786), (786, 302), (1088, 296), (1384, 253), (1637, 110)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p702 t8keys_shard0_ok.l_p702 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_702_pb0, p_702_pb1, Bool.and_self])
    (by rw [t8keys_shard0_ok.l_p702]; decide +kernel) (by
    have hsp : ([(0, 786), (786, 302), (1088, 296), (1384, 253), (1637, 110)] : List (ℕ × ℕ)) = [(0, 786), (786, 302), (1088, 296), (1384, 253)] ++ [(1637, 110)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_702_cb0, p_702_cb1, Bool.and_self])

private theorem p_709_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 36) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p709 [.cells 0 4] = true := by
  decide +kernel

private theorem p_709_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p709 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_709_ok :
    PartRawOK (61, 255, 36, 27) t8keys_p709 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p709 t8keys_shard2_ok.l_p709 (by decide +kernel)
    (by decide +kernel) p_709_pb0
    (by rw [t8keys_shard2_ok.l_p709]; decide +kernel) p_709_cb0

theorem t8_shard_23_ok :
    ∀ e ∈ t8ShardEntries_23, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_23, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_13_ok
  · exact p_part_35_ok
  · exact p_part_60_ok
  · exact p_part_69_ok
  · exact p_part_75_ok
  · exact p_part_96_ok
  · exact p_part_117_ok
  · exact p_part_123_ok
  · exact p_part_137_ok
  · exact p_part_158_ok
  · exact p_part_159_ok
  · exact p_part_170_ok
  · exact p_part_222_ok
  · exact p_part_236_ok
  · exact p_part_259_ok
  · exact p_part_296_ok
  · exact p_part_314_ok
  · exact p_part_339_ok
  · exact p_part_391_ok
  · exact p_part_410_ok
  · exact p_part_420_ok
  · exact p_part_425_ok
  · exact p_part_447_ok
  · exact p_part_458_ok
  · exact p_part_484_ok
  · exact p_part_504_ok
  · exact p_part_541_ok
  · exact p_part_546_ok
  · exact p_part_577_ok
  · exact p_part_606_ok
  · exact p_part_610_ok
  · exact p_part_633_ok
  · exact p_part_643_ok
  · exact p_part_655_ok
  · exact p_part_679_ok
  · exact p_part_687_ok
  · exact p_part_702_ok
  · exact p_part_709_ok

end Sweep
end KnotVolume
