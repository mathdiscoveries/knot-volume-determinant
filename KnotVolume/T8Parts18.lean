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

def t8ShardMeta_18 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((12, 25, 0, 52), 7, 0),
  ((17, 13, 0, 58), 6, 0),
  ((21, 112, 0, 48), 1, 0),
  ((21, 161, 128, 77), 101, 12),
  ((32, 35, 0, 89), 5, 5),
  ((33, 245, 0, 38), 0, 0),
  ((33, 253, 8, 66), 3, 0),
  ((36, 50, 0, 89), 5, 5),
  ((37, 6, 0, 56), 0, 0),
  ((39, 1, 0, 15), 140, 28),
  ((39, 18, 2, 66), 3, 0),
  ((39, 253, 4, 67), 0, 0),
  ((40, 187, 0, 47), 0, 0),
  ((41, 191, 16, 74), 3, 0),
  ((41, 207, 0, 54), 0, 0),
  ((43, 37, 32, 90), 63, 24),
  ((43, 38, 0, 86), 1, 1),
  ((43, 73, 64, 93), 94, 54),
  ((44, 10, 2, 61), 0, 0),
  ((44, 207, 0, 42), 0, 0),
  ((44, 223, 8, 61), 0, 0),
  ((46, 11, 2, 94), 105, 62),
  ((48, 9, 0, 59), 0, 0),
  ((48, 12, 4, 84), 4, 0),
  ((48, 20, 0, 59), 0, 0),
  ((49, 74, 0, 53), 6, 0),
  ((52, 48, 0, 37), 0, 0),
  ((52, 80, 16, 65), 3, 0),
  ((55, 24, 8, 82), 1, 0),
  ((56, 231, 0, 49), 0, 0),
  ((57, 239, 128, 69), 13, 0),
  ((57, 251, 128, 81), 0, 0),
  ((57, 255, 4, 5), 1789, 624),
  ((57, 255, 129, 29), 60, 25),
  ((58, 127, 0, 24), 18, 0),
  ((58, 127, 32, 84), 4, 0),
  ((58, 190, 0, 59), 0, 0),
  ((61, 72, 8, 64), 0, 0),
  ((61, 96, 64, 63), 0, 0)
]

def t8ShardEntries_18 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((12, 25, 0, 52), t8keys_p0, 7, 0),
  ((17, 13, 0, 58), t8keys_p36, 6, 0),
  ((21, 112, 0, 48), t8keys_p76, 1, 0),
  ((21, 161, 128, 77), t8keys_p81, 101, 12),
  ((32, 35, 0, 89), t8keys_p22, 5, 5),
  ((33, 245, 0, 38), ([] : List ℕ), 0, 0),
  ((33, 253, 8, 66), t8keys_p131, 3, 0),
  ((36, 50, 0, 89), t8keys_p24, 5, 5),
  ((37, 6, 0, 56), ([] : List ℕ), 0, 0),
  ((39, 1, 0, 15), t8keys_p208, 140, 28),
  ((39, 18, 2, 66), t8keys_p111, 3, 0),
  ((39, 253, 4, 67), ([] : List ℕ), 0, 0),
  ((40, 187, 0, 47), ([] : List ℕ), 0, 0),
  ((41, 191, 16, 74), t8keys_p262, 3, 0),
  ((41, 207, 0, 54), ([] : List ℕ), 0, 0),
  ((43, 37, 32, 90), t8keys_p306, 63, 24),
  ((43, 38, 0, 86), t8keys_p307, 1, 1),
  ((43, 73, 64, 93), t8keys_p325, 94, 54),
  ((44, 10, 2, 61), ([] : List ℕ), 0, 0),
  ((44, 207, 0, 42), ([] : List ℕ), 0, 0),
  ((44, 223, 8, 61), ([] : List ℕ), 0, 0),
  ((46, 11, 2, 94), t8keys_p368, 105, 62),
  ((48, 9, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 12, 4, 84), t8keys_p424, 4, 0),
  ((48, 20, 0, 59), ([] : List ℕ), 0, 0),
  ((49, 74, 0, 53), t8keys_p448, 6, 0),
  ((52, 48, 0, 37), ([] : List ℕ), 0, 0),
  ((52, 80, 16, 65), t8keys_p465, 3, 0),
  ((55, 24, 8, 82), t8keys_p493, 1, 0),
  ((56, 231, 0, 49), ([] : List ℕ), 0, 0),
  ((57, 239, 128, 69), t8keys_p543, 13, 0),
  ((57, 251, 128, 81), ([] : List ℕ), 0, 0),
  ((57, 255, 4, 5), t8keys_p571, 1789, 624),
  ((57, 255, 129, 29), t8keys_p582, 60, 25),
  ((58, 127, 0, 24), t8keys_p603, 18, 0),
  ((58, 127, 32, 84), t8keys_p609, 4, 0),
  ((58, 190, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 72, 8, 64), ([] : List ℕ), 0, 0),
  ((61, 96, 64, 63), ([] : List ℕ), 0, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_14_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 25) (survivorCellGroups8.getD 52 []) t8keys_p0 [.cells 0 4] = true := by
  decide +kernel

private theorem p_14_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 25) t8keys_p0 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_14_ok :
    PartRawOK (12, 25, 0, 52) t8keys_p0 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard0_ok.v_p0 t8keys_shard0_ok.l_p0 (by decide +kernel)
    (by decide +kernel) p_14_pb0
    (by rw [t8keys_shard0_ok.l_p0]; decide +kernel) p_14_cb0

private theorem p_36_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 13) (survivorCellGroups8.getD 58 []) t8keys_p36 [.cells 0 3] = true := by
  decide +kernel

private theorem p_36_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 13) t8keys_p36 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_36_ok :
    PartRawOK (17, 13, 0, 58) t8keys_p36 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard4_ok.v_p36 t8keys_shard4_ok.l_p36 (by decide +kernel)
    (by decide +kernel) p_36_pb0
    (by rw [t8keys_shard4_ok.l_p36]; decide +kernel) p_36_cb0

private theorem p_76_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 112) (survivorCellGroups8.getD 48 []) t8keys_p76 [.cells 0 2] = true := by
  decide +kernel

private theorem p_76_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 112) t8keys_p76 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_76_ok :
    PartRawOK (21, 112, 0, 48) t8keys_p76 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard0_ok.v_p76 t8keys_shard0_ok.l_p76 (by decide +kernel)
    (by decide +kernel) p_76_pb0
    (by rw [t8keys_shard0_ok.l_p76]; decide +kernel) p_76_cb0

private theorem p_81_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_21 (bitsOf8 161) (survivorCellGroups8.getD 77 []) t8keys_p81 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_81_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 161) t8keys_p81 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_81_ok :
    PartRawOK (21, 161, 128, 77) t8keys_p81 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p81 t8keys_shard6_ok.l_p81 (by decide +kernel)
    (by decide +kernel) p_81_pb0
    (by rw [t8keys_shard6_ok.l_p81]; decide +kernel) p_81_cb0

private theorem p_102_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 35) (survivorCellGroups8.getD 89 []) t8keys_p22 [.cells 0 3] = true := by
  decide +kernel

private theorem p_102_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 35) t8keys_p22 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_102_ok :
    PartRawOK (32, 35, 0, 89) t8keys_p22 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard4_ok.v_p22 t8keys_shard4_ok.l_p22 (by decide +kernel)
    (by decide +kernel) p_102_pb0
    (by rw [t8keys_shard4_ok.l_p22]; decide +kernel) p_102_cb0

private theorem p_128_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 245) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_128_ok :
    PartRawOK (33, 245, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_128_pb0
    rfl rfl

private theorem p_131_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_33 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p131 [.cells 0 8] = true := by
  decide +kernel

private theorem p_131_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 253) t8keys_p131 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_131_ok :
    PartRawOK (33, 253, 8, 66) t8keys_p131 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard4_ok.v_p131 t8keys_shard4_ok.l_p131 (by decide +kernel)
    (by decide +kernel) p_131_pb0
    (by rw [t8keys_shard4_ok.l_p131]; decide +kernel) p_131_cb0

private theorem p_176_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 50) (survivorCellGroups8.getD 89 []) t8keys_p24 [.cells 0 3] = true := by
  decide +kernel

private theorem p_176_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 50) t8keys_p24 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_176_ok :
    PartRawOK (36, 50, 0, 89) t8keys_p24 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard7_ok.v_p24 t8keys_shard7_ok.l_p24 (by decide +kernel)
    (by decide +kernel) p_176_pb0
    (by rw [t8keys_shard7_ok.l_p24]; decide +kernel) p_176_cb0

private theorem p_181_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 6) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_181_ok :
    PartRawOK (37, 6, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_181_pb0
    rfl rfl

private theorem p_208_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 1) (survivorCellGroups8.getD 15 []) t8keys_p208 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_208_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 1) t8keys_p208 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_208_ok :
    PartRawOK (39, 1, 0, 15) t8keys_p208 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard4_ok.v_p208 t8keys_shard4_ok.l_p208 (by decide +kernel)
    (by decide +kernel) p_208_pb0
    (by rw [t8keys_shard4_ok.l_p208]; decide +kernel) p_208_cb0

private theorem p_215_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_39 (bitsOf8 18) (survivorCellGroups8.getD 66 []) t8keys_p111 [.cells 0 8] = true := by
  decide +kernel

private theorem p_215_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 18) t8keys_p111 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_215_ok :
    PartRawOK (39, 18, 2, 66) t8keys_p111 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard4_ok.v_p111 t8keys_shard4_ok.l_p111 (by decide +kernel)
    (by decide +kernel) p_215_pb0
    (by rw [t8keys_shard4_ok.l_p111]; decide +kernel) p_215_cb0

private theorem p_233_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_39 (bitsOf8 253) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_233_ok :
    PartRawOK (39, 253, 4, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_233_pb0
    rfl rfl

private theorem p_238_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 187) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_238_ok :
    PartRawOK (40, 187, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_238_pb0
    rfl rfl

private theorem p_262_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_41 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p262 [.cells 0 8] = true := by
  decide +kernel

private theorem p_262_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 191) t8keys_p262 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_262_ok :
    PartRawOK (41, 191, 16, 74) t8keys_p262 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard3_ok.v_p262 t8keys_shard3_ok.l_p262 (by decide +kernel)
    (by decide +kernel) p_262_pb0
    (by rw [t8keys_shard3_ok.l_p262]; decide +kernel) p_262_cb0

private theorem p_263_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 207) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_263_ok :
    PartRawOK (41, 207, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_263_pb0
    rfl rfl

private theorem p_306_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_43 (bitsOf8 37) (survivorCellGroups8.getD 90 []) t8keys_p306 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_306_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 37) t8keys_p306 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_306_ok :
    PartRawOK (43, 37, 32, 90) t8keys_p306 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard6_ok.v_p306 t8keys_shard6_ok.l_p306 (by decide +kernel)
    (by decide +kernel) p_306_pb0
    (by rw [t8keys_shard6_ok.l_p306]; decide +kernel) p_306_cb0

private theorem p_307_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 38) (survivorCellGroups8.getD 86 []) t8keys_p307 [.cells 0 1] = true := by
  decide +kernel

private theorem p_307_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 38) t8keys_p307 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_307_ok :
    PartRawOK (43, 38, 0, 86) t8keys_p307 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p307 t8keys_shard1_ok.l_p307 (by decide +kernel)
    (by decide +kernel) p_307_pb0
    (by rw [t8keys_shard1_ok.l_p307]; decide +kernel) p_307_cb0

private theorem p_325_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_43 (bitsOf8 73) (survivorCellGroups8.getD 93 []) t8keys_p325 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_325_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 73) t8keys_p325 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_325_ok :
    PartRawOK (43, 73, 64, 93) t8keys_p325 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p325 t8keys_shard4_ok.l_p325 (by decide +kernel)
    (by decide +kernel) p_325_pb0
    (by rw [t8keys_shard4_ok.l_p325]; decide +kernel) p_325_cb0

private theorem p_340_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_44 (bitsOf8 10) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_340_ok :
    PartRawOK (44, 10, 2, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_340_pb0
    rfl rfl

private theorem p_348_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 207) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_348_ok :
    PartRawOK (44, 207, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_348_pb0
    rfl rfl

private theorem p_351_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_44 (bitsOf8 223) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_351_ok :
    PartRawOK (44, 223, 8, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_351_pb0
    rfl rfl

private theorem p_368_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_46 (bitsOf8 11) (survivorCellGroups8.getD 94 []) t8keys_p368 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_368_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 11) t8keys_p368 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_368_ok :
    PartRawOK (46, 11, 2, 94) t8keys_p368 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p368 t8keys_shard5_ok.l_p368 (by decide +kernel)
    (by decide +kernel) p_368_pb0
    (by rw [t8keys_shard5_ok.l_p368]; decide +kernel) p_368_cb0

private theorem p_419_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 9) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_419_ok :
    PartRawOK (48, 9, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_419_pb0
    rfl rfl

private theorem p_424_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 4) t8Trees_48 (bitsOf8 12) (survivorCellGroups8.getD 84 []) t8keys_p424 [.cells 0 8] = true := by
  decide +kernel

private theorem p_424_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 12) t8keys_p424 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_424_ok :
    PartRawOK (48, 12, 4, 84) t8keys_p424 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard3_ok.v_p424 t8keys_shard3_ok.l_p424 (by decide +kernel)
    (by decide +kernel) p_424_pb0
    (by rw [t8keys_shard3_ok.l_p424]; decide +kernel) p_424_cb0

private theorem p_430_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 20) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_430_ok :
    PartRawOK (48, 20, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_430_pb0
    rfl rfl

private theorem p_448_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 74) (survivorCellGroups8.getD 53 []) t8keys_p448 [.cells 0 4] = true := by
  decide +kernel

private theorem p_448_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 74) t8keys_p448 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_448_ok :
    PartRawOK (49, 74, 0, 53) t8keys_p448 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard4_ok.v_p448 t8keys_shard4_ok.l_p448 (by decide +kernel)
    (by decide +kernel) p_448_pb0
    (by rw [t8keys_shard4_ok.l_p448]; decide +kernel) p_448_cb0

private theorem p_457_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 48) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_457_ok :
    PartRawOK (52, 48, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_457_pb0
    rfl rfl

private theorem p_465_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_52 (bitsOf8 80) (survivorCellGroups8.getD 65 []) t8keys_p465 [.cells 0 8] = true := by
  decide +kernel

private theorem p_465_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 80) t8keys_p465 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_465_ok :
    PartRawOK (52, 80, 16, 65) t8keys_p465 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard2_ok.v_p465 t8keys_shard2_ok.l_p465 (by decide +kernel)
    (by decide +kernel) p_465_pb0
    (by rw [t8keys_shard2_ok.l_p465]; decide +kernel) p_465_cb0

private theorem p_493_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 8) t8Trees_55 (bitsOf8 24) (survivorCellGroups8.getD 82 []) t8keys_p493 [.cells 0 8] = true := by
  decide +kernel

private theorem p_493_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 24) t8keys_p493 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_493_ok :
    PartRawOK (55, 24, 8, 82) t8keys_p493 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard1_ok.v_p493 t8keys_shard1_ok.l_p493 (by decide +kernel)
    (by decide +kernel) p_493_pb0
    (by rw [t8keys_shard1_ok.l_p493]; decide +kernel) p_493_cb0

private theorem p_513_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 231) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_513_ok :
    PartRawOK (56, 231, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_513_pb0
    rfl rfl

private theorem p_543_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 69 []) t8keys_p543 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_543_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p543 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_543_ok :
    PartRawOK (57, 239, 128, 69) t8keys_p543 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p543 t8keys_shard2_ok.l_p543 (by decide +kernel)
    (by decide +kernel) p_543_pb0
    (by rw [t8keys_shard2_ok.l_p543]; decide +kernel) p_543_cb0

private theorem p_555_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 81 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_555_ok :
    PartRawOK (57, 251, 128, 81) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_555_pb0
    rfl rfl

private theorem p_571_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 5 []) t8keys_p571 [.cells 0 8, .cells 8 3, .cells 11 1, .cells 12 5, .cells 17 7] = true := by
  decide +kernel

private theorem p_571_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 5 []) t8keys_p571 [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] = true := by
  decide +kernel

private theorem p_571_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 5 []) t8keys_p571 [.cells 35 14, .cells 49 8] = true := by
  decide +kernel

private theorem p_571_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p571 [(0, 1289), (1289, 439), (1728, 61)] = true := by
  decide +kernel

private theorem p_part_571_ok :
    PartRawOK (57, 255, 4, 5) t8keys_p571 1789 624 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 3, .cells 11 1, .cells 12 5, .cells 17 7, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8]) (cchunks := [(0, 1289), (1289, 439), (1728, 61)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p571 t8keys_shard4_ok.l_p571 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 3, .cells 11 1, .cells 12 5, .cells 17 7, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8] : List PlaceChunk) = [.cells 0 8, .cells 8 3, .cells 11 1, .cells 12 5, .cells 17 7] ++ [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] ++ [.cells 35 14, .cells 49 8] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_571_pb0, p_571_pb1, p_571_pb2, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p571]; decide +kernel) p_571_cb0

private theorem p_582_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 129) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p582 [.cells 0 19] = true := by
  decide +kernel

private theorem p_582_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p582 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_582_ok :
    PartRawOK (57, 255, 129, 29) t8keys_p582 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p582 t8keys_shard6_ok.l_p582 (by decide +kernel)
    (by decide +kernel) p_582_pb0
    (by rw [t8keys_shard6_ok.l_p582]; decide +kernel) p_582_cb0

private theorem p_603_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 24 []) t8keys_p603 [.cells 0 4, .cells 4 2] = true := by
  decide +kernel

private theorem p_603_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p603 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_603_ok :
    PartRawOK (58, 127, 0, 24) t8keys_p603 18 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 4, .cells 4 2]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard3_ok.v_p603 t8keys_shard3_ok.l_p603 (by decide +kernel)
    (by decide +kernel) p_603_pb0
    (by rw [t8keys_shard3_ok.l_p603]; decide +kernel) p_603_cb0

private theorem p_609_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 32) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p609 [.cells 0 8] = true := by
  decide +kernel

private theorem p_609_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p609 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_609_ok :
    PartRawOK (58, 127, 32, 84) t8keys_p609 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard4_ok.v_p609 t8keys_shard4_ok.l_p609 (by decide +kernel)
    (by decide +kernel) p_609_pb0
    (by rw [t8keys_shard4_ok.l_p609]; decide +kernel) p_609_cb0

private theorem p_615_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 190) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_615_ok :
    PartRawOK (58, 190, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_615_pb0
    rfl rfl

private theorem p_657_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 72) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_657_ok :
    PartRawOK (61, 72, 8, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_657_pb0
    rfl rfl

private theorem p_662_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_61 (bitsOf8 96) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_662_ok :
    PartRawOK (61, 96, 64, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_662_pb0
    rfl rfl

theorem t8_shard_18_ok :
    ∀ e ∈ t8ShardEntries_18, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_18, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_14_ok
  · exact p_part_36_ok
  · exact p_part_76_ok
  · exact p_part_81_ok
  · exact p_part_102_ok
  · exact p_part_128_ok
  · exact p_part_131_ok
  · exact p_part_176_ok
  · exact p_part_181_ok
  · exact p_part_208_ok
  · exact p_part_215_ok
  · exact p_part_233_ok
  · exact p_part_238_ok
  · exact p_part_262_ok
  · exact p_part_263_ok
  · exact p_part_306_ok
  · exact p_part_307_ok
  · exact p_part_325_ok
  · exact p_part_340_ok
  · exact p_part_348_ok
  · exact p_part_351_ok
  · exact p_part_368_ok
  · exact p_part_419_ok
  · exact p_part_424_ok
  · exact p_part_430_ok
  · exact p_part_448_ok
  · exact p_part_457_ok
  · exact p_part_465_ok
  · exact p_part_493_ok
  · exact p_part_513_ok
  · exact p_part_543_ok
  · exact p_part_555_ok
  · exact p_part_571_ok
  · exact p_part_582_ok
  · exact p_part_603_ok
  · exact p_part_609_ok
  · exact p_part_615_ok
  · exact p_part_657_ok
  · exact p_part_662_ok

end Sweep
end KnotVolume
