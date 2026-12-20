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

def t8ShardMeta_24 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((12, 28, 0, 52), 7, 0),
  ((17, 21, 0, 58), 6, 0),
  ((21, 145, 0, 48), 1, 0),
  ((21, 176, 128, 77), 101, 12),
  ((32, 37, 0, 89), 5, 5),
  ((33, 8, 0, 15), 140, 28),
  ((33, 253, 16, 66), 3, 0),
  ((34, 24, 8, 34), 0, 0),
  ((36, 52, 0, 89), 5, 5),
  ((39, 33, 32, 66), 3, 0),
  ((39, 237, 0, 50), 0, 0),
  ((41, 222, 0, 46), 0, 0),
  ((41, 223, 1, 74), 3, 0),
  ((43, 25, 0, 86), 1, 1),
  ((43, 41, 1, 90), 63, 24),
  ((43, 100, 64, 93), 94, 54),
  ((44, 40, 0, 42), 0, 0),
  ((48, 10, 0, 59), 0, 0),
  ((48, 17, 1, 84), 4, 0),
  ((48, 40, 0, 59), 0, 0),
  ((49, 76, 0, 53), 6, 0),
  ((52, 33, 0, 49), 0, 0),
  ((52, 160, 128, 65), 3, 0),
  ((55, 1, 0, 22), 69, 16),
  ((55, 33, 32, 82), 1, 0),
  ((56, 125, 0, 37), 0, 0),
  ((57, 251, 1, 80), 1, 0),
  ((57, 254, 2, 69), 13, 0),
  ((57, 255, 18, 29), 60, 25),
  ((57, 255, 130, 31), 13, 2),
  ((58, 191, 0, 24), 18, 0),
  ((58, 191, 1, 84), 4, 0),
  ((61, 1, 1, 2), 1747, 798),
  ((61, 36, 4, 64), 0, 0),
  ((61, 96, 96, 25), 7, 0),
  ((61, 239, 128, 63), 0, 0),
  ((61, 255, 20, 26), 1, 0),
  ((61, 255, 72, 27), 2, 0)
]

def t8ShardEntries_24 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((12, 28, 0, 52), t8keys_p15, 7, 0),
  ((17, 21, 0, 58), t8keys_p37, 6, 0),
  ((21, 145, 0, 48), t8keys_p78, 1, 0),
  ((21, 176, 128, 77), t8keys_p83, 101, 12),
  ((32, 37, 0, 89), t8keys_p23, 5, 5),
  ((33, 8, 0, 15), t8keys_p106, 140, 28),
  ((33, 253, 16, 66), t8keys_p132, 3, 0),
  ((34, 24, 8, 34), ([] : List ℕ), 0, 0),
  ((36, 52, 0, 89), t8keys_p25, 5, 5),
  ((39, 33, 32, 66), t8keys_p217, 3, 0),
  ((39, 237, 0, 50), ([] : List ℕ), 0, 0),
  ((41, 222, 0, 46), ([] : List ℕ), 0, 0),
  ((41, 223, 1, 74), t8keys_p225, 3, 0),
  ((43, 25, 0, 86), t8keys_p53, 1, 1),
  ((43, 41, 1, 90), t8keys_p311, 63, 24),
  ((43, 100, 64, 93), t8keys_p327, 94, 54),
  ((44, 40, 0, 42), ([] : List ℕ), 0, 0),
  ((48, 10, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 17, 1, 84), t8keys_p427, 4, 0),
  ((48, 40, 0, 59), ([] : List ℕ), 0, 0),
  ((49, 76, 0, 53), t8keys_p449, 6, 0),
  ((52, 33, 0, 49), ([] : List ℕ), 0, 0),
  ((52, 160, 128, 65), t8keys_p467, 3, 0),
  ((55, 1, 0, 22), t8keys_p482, 69, 16),
  ((55, 33, 32, 82), t8keys_p495, 1, 0),
  ((56, 125, 0, 37), ([] : List ℕ), 0, 0),
  ((57, 251, 1, 80), t8keys_p550, 1, 0),
  ((57, 254, 2, 69), t8keys_p562, 13, 0),
  ((57, 255, 18, 29), t8keys_p584, 60, 25),
  ((57, 255, 130, 31), t8keys_p586, 13, 2),
  ((58, 191, 0, 24), t8keys_p616, 18, 0),
  ((58, 191, 1, 84), t8keys_p617, 4, 0),
  ((61, 1, 1, 2), t8keys_p625, 1747, 798),
  ((61, 36, 4, 64), ([] : List ℕ), 0, 0),
  ((61, 96, 96, 25), t8keys_p663, 7, 0),
  ((61, 239, 128, 63), ([] : List ℕ), 0, 0),
  ((61, 255, 20, 26), t8keys_p708, 1, 0),
  ((61, 255, 72, 27), t8keys_p713, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_15_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_12 (bitsOf8 28) (survivorCellGroups8.getD 52 []) t8keys_p15 [.cells 0 4] = true := by
  decide +kernel

private theorem p_15_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_12 (bitsOf8 28) t8keys_p15 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_15_ok :
    PartRawOK (12, 28, 0, 52) t8keys_p15 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_12 t8_trees_ok.nerve_12
    (by decide +kernel)
    t8keys_shard0_ok.v_p15 t8keys_shard0_ok.l_p15 (by decide +kernel)
    (by decide +kernel) p_15_pb0
    (by rw [t8keys_shard0_ok.l_p15]; decide +kernel) p_15_cb0

private theorem p_37_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_17 (bitsOf8 21) (survivorCellGroups8.getD 58 []) t8keys_p37 [.cells 0 3] = true := by
  decide +kernel

private theorem p_37_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_17 (bitsOf8 21) t8keys_p37 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_37_ok :
    PartRawOK (17, 21, 0, 58) t8keys_p37 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_17 t8_trees_ok.nerve_17
    (by decide +kernel)
    t8keys_shard6_ok.v_p37 t8keys_shard6_ok.l_p37 (by decide +kernel)
    (by decide +kernel) p_37_pb0
    (by rw [t8keys_shard6_ok.l_p37]; decide +kernel) p_37_cb0

private theorem p_78_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 145) (survivorCellGroups8.getD 48 []) t8keys_p78 [.cells 0 2] = true := by
  decide +kernel

private theorem p_78_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 145) t8keys_p78 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_78_ok :
    PartRawOK (21, 145, 0, 48) t8keys_p78 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard1_ok.v_p78 t8keys_shard1_ok.l_p78 (by decide +kernel)
    (by decide +kernel) p_78_pb0
    (by rw [t8keys_shard1_ok.l_p78]; decide +kernel) p_78_cb0

private theorem p_83_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_21 (bitsOf8 176) (survivorCellGroups8.getD 77 []) t8keys_p83 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_83_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 176) t8keys_p83 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_83_ok :
    PartRawOK (21, 176, 128, 77) t8keys_p83 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard1_ok.v_p83 t8keys_shard1_ok.l_p83 (by decide +kernel)
    (by decide +kernel) p_83_pb0
    (by rw [t8keys_shard1_ok.l_p83]; decide +kernel) p_83_cb0

private theorem p_103_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 37) (survivorCellGroups8.getD 89 []) t8keys_p23 [.cells 0 3] = true := by
  decide +kernel

private theorem p_103_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 37) t8keys_p23 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_103_ok :
    PartRawOK (32, 37, 0, 89) t8keys_p23 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard6_ok.v_p23 t8keys_shard6_ok.l_p23 (by decide +kernel)
    (by decide +kernel) p_103_pb0
    (by rw [t8keys_shard6_ok.l_p23]; decide +kernel) p_103_cb0

private theorem p_106_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 8) (survivorCellGroups8.getD 15 []) t8keys_p106 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_106_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 8) t8keys_p106 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_106_ok :
    PartRawOK (33, 8, 0, 15) t8keys_p106 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard6_ok.v_p106 t8keys_shard6_ok.l_p106 (by decide +kernel)
    (by decide +kernel) p_106_pb0
    (by rw [t8keys_shard6_ok.l_p106]; decide +kernel) p_106_cb0

private theorem p_132_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_33 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p132 [.cells 0 8] = true := by
  decide +kernel

private theorem p_132_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 253) t8keys_p132 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_132_ok :
    PartRawOK (33, 253, 16, 66) t8keys_p132 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard5_ok.v_p132 t8keys_shard5_ok.l_p132 (by decide +kernel)
    (by decide +kernel) p_132_pb0
    (by rw [t8keys_shard5_ok.l_p132]; decide +kernel) p_132_cb0

private theorem p_140_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_34 (bitsOf8 24) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_140_ok :
    PartRawOK (34, 24, 8, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_140_pb0
    rfl rfl

private theorem p_177_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 52) (survivorCellGroups8.getD 89 []) t8keys_p25 [.cells 0 3] = true := by
  decide +kernel

private theorem p_177_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 52) t8keys_p25 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_177_ok :
    PartRawOK (36, 52, 0, 89) t8keys_p25 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard1_ok.v_p25 t8keys_shard1_ok.l_p25 (by decide +kernel)
    (by decide +kernel) p_177_pb0
    (by rw [t8keys_shard1_ok.l_p25]; decide +kernel) p_177_cb0

private theorem p_217_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_39 (bitsOf8 33) (survivorCellGroups8.getD 66 []) t8keys_p217 [.cells 0 8] = true := by
  decide +kernel

private theorem p_217_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 33) t8keys_p217 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_217_ok :
    PartRawOK (39, 33, 32, 66) t8keys_p217 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard7_ok.v_p217 t8keys_shard7_ok.l_p217 (by decide +kernel)
    (by decide +kernel) p_217_pb0
    (by rw [t8keys_shard7_ok.l_p217]; decide +kernel) p_217_cb0

private theorem p_229_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 237) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_229_ok :
    PartRawOK (39, 237, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_229_pb0
    rfl rfl

private theorem p_266_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 222) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_266_ok :
    PartRawOK (41, 222, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_266_pb0
    rfl rfl

private theorem p_268_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_41 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p225 [.cells 0 8] = true := by
  decide +kernel

private theorem p_268_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 223) t8keys_p225 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_268_ok :
    PartRawOK (41, 223, 1, 74) t8keys_p225 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard1_ok.v_p225 t8keys_shard1_ok.l_p225 (by decide +kernel)
    (by decide +kernel) p_268_pb0
    (by rw [t8keys_shard1_ok.l_p225]; decide +kernel) p_268_cb0

private theorem p_301_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 25) (survivorCellGroups8.getD 86 []) t8keys_p53 [.cells 0 1] = true := by
  decide +kernel

private theorem p_301_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 25) t8keys_p53 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_301_ok :
    PartRawOK (43, 25, 0, 86) t8keys_p53 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p53 t8keys_shard7_ok.l_p53 (by decide +kernel)
    (by decide +kernel) p_301_pb0
    (by rw [t8keys_shard7_ok.l_p53]; decide +kernel) p_301_cb0

private theorem p_311_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_43 (bitsOf8 41) (survivorCellGroups8.getD 90 []) t8keys_p311 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_311_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 41) t8keys_p311 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_311_ok :
    PartRawOK (43, 41, 1, 90) t8keys_p311 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p311 t8keys_shard3_ok.l_p311 (by decide +kernel)
    (by decide +kernel) p_311_pb0
    (by rw [t8keys_shard3_ok.l_p311]; decide +kernel) p_311_cb0

private theorem p_327_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_43 (bitsOf8 100) (survivorCellGroups8.getD 93 []) t8keys_p327 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_327_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 100) t8keys_p327 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_327_ok :
    PartRawOK (43, 100, 64, 93) t8keys_p327 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p327 t8keys_shard2_ok.l_p327 (by decide +kernel)
    (by decide +kernel) p_327_pb0
    (by rw [t8keys_shard2_ok.l_p327]; decide +kernel) p_327_cb0

private theorem p_344_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 40) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_344_ok :
    PartRawOK (44, 40, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_344_pb0
    rfl rfl

private theorem p_421_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 10) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_421_ok :
    PartRawOK (48, 10, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_421_pb0
    rfl rfl

private theorem p_427_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 1) t8Trees_48 (bitsOf8 17) (survivorCellGroups8.getD 84 []) t8keys_p427 [.cells 0 8] = true := by
  decide +kernel

private theorem p_427_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 17) t8keys_p427 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_427_ok :
    PartRawOK (48, 17, 1, 84) t8keys_p427 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard5_ok.v_p427 t8keys_shard5_ok.l_p427 (by decide +kernel)
    (by decide +kernel) p_427_pb0
    (by rw [t8keys_shard5_ok.l_p427]; decide +kernel) p_427_cb0

private theorem p_432_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 40) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_432_ok :
    PartRawOK (48, 40, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_432_pb0
    rfl rfl

private theorem p_449_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 76) (survivorCellGroups8.getD 53 []) t8keys_p449 [.cells 0 4] = true := by
  decide +kernel

private theorem p_449_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 76) t8keys_p449 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_449_ok :
    PartRawOK (49, 76, 0, 53) t8keys_p449 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard6_ok.v_p449 t8keys_shard6_ok.l_p449 (by decide +kernel)
    (by decide +kernel) p_449_pb0
    (by rw [t8keys_shard6_ok.l_p449]; decide +kernel) p_449_cb0

private theorem p_453_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 33) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_453_ok :
    PartRawOK (52, 33, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_453_pb0
    rfl rfl

private theorem p_467_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_52 (bitsOf8 160) (survivorCellGroups8.getD 65 []) t8keys_p467 [.cells 0 8] = true := by
  decide +kernel

private theorem p_467_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 160) t8keys_p467 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_467_ok :
    PartRawOK (52, 160, 128, 65) t8keys_p467 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard0_ok.v_p467 t8keys_shard0_ok.l_p467 (by decide +kernel)
    (by decide +kernel) p_467_pb0
    (by rw [t8keys_shard0_ok.l_p467]; decide +kernel) p_467_cb0

private theorem p_482_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 1) (survivorCellGroups8.getD 22 []) t8keys_p482 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2] = true := by
  decide +kernel

private theorem p_482_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 1) t8keys_p482 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_482_ok :
    PartRawOK (55, 1, 0, 22) t8keys_p482 69 16 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard5_ok.v_p482 t8keys_shard5_ok.l_p482 (by decide +kernel)
    (by decide +kernel) p_482_pb0
    (by rw [t8keys_shard5_ok.l_p482]; decide +kernel) p_482_cb0

private theorem p_495_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 32) t8Trees_55 (bitsOf8 33) (survivorCellGroups8.getD 82 []) t8keys_p495 [.cells 0 8] = true := by
  decide +kernel

private theorem p_495_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 33) t8keys_p495 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_495_ok :
    PartRawOK (55, 33, 32, 82) t8keys_p495 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard2_ok.v_p495 t8keys_shard2_ok.l_p495 (by decide +kernel)
    (by decide +kernel) p_495_pb0
    (by rw [t8keys_shard2_ok.l_p495]; decide +kernel) p_495_cb0

private theorem p_506_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 125) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_506_ok :
    PartRawOK (56, 125, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_506_pb0
    rfl rfl

private theorem p_550_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 80 []) t8keys_p550 [.cells 0 7] = true := by
  decide +kernel

private theorem p_550_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 251) t8keys_p550 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_550_ok :
    PartRawOK (57, 251, 1, 80) t8keys_p550 1 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p550 t8keys_shard6_ok.l_p550 (by decide +kernel)
    (by decide +kernel) p_550_pb0
    (by rw [t8keys_shard6_ok.l_p550]; decide +kernel) p_550_cb0

private theorem p_562_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 69 []) t8keys_p562 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_562_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p562 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_562_ok :
    PartRawOK (57, 254, 2, 69) t8keys_p562 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p562 t8keys_shard4_ok.l_p562 (by decide +kernel)
    (by decide +kernel) p_562_pb0
    (by rw [t8keys_shard4_ok.l_p562]; decide +kernel) p_562_cb0

private theorem p_584_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 18) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p584 [.cells 0 19] = true := by
  decide +kernel

private theorem p_584_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p584 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_584_ok :
    PartRawOK (57, 255, 18, 29) t8keys_p584 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p584 t8keys_shard3_ok.l_p584 (by decide +kernel)
    (by decide +kernel) p_584_pb0
    (by rw [t8keys_shard3_ok.l_p584]; decide +kernel) p_584_cb0

private theorem p_586_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 130) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 31 []) t8keys_p586 [.cells 0 10] = true := by
  decide +kernel

private theorem p_586_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p586 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_586_ok :
    PartRawOK (57, 255, 130, 31) t8keys_p586 13 2 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 10]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p586 t8keys_shard3_ok.l_p586 (by decide +kernel)
    (by decide +kernel) p_586_pb0
    (by rw [t8keys_shard3_ok.l_p586]; decide +kernel) p_586_cb0

private theorem p_616_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 24 []) t8keys_p616 [.cells 0 4, .cells 4 2] = true := by
  decide +kernel

private theorem p_616_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p616 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_616_ok :
    PartRawOK (58, 191, 0, 24) t8keys_p616 18 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 4, .cells 4 2]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard0_ok.v_p616 t8keys_shard0_ok.l_p616 (by decide +kernel)
    (by decide +kernel) p_616_pb0
    (by rw [t8keys_shard0_ok.l_p616]; decide +kernel) p_616_cb0

private theorem p_617_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 1) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p617 [.cells 0 8] = true := by
  decide +kernel

private theorem p_617_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p617 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_617_ok :
    PartRawOK (58, 191, 1, 84) t8keys_p617 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard5_ok.v_p617 t8keys_shard5_ok.l_p617 (by decide +kernel)
    (by decide +kernel) p_617_pb0
    (by rw [t8keys_shard5_ok.l_p617]; decide +kernel) p_617_cb0

private theorem p_625_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 1) (survivorCellGroups8.getD 2 []) t8keys_p625 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_625_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 1) (survivorCellGroups8.getD 2 []) t8keys_p625 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_625_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 1) t8keys_p625 [(0, 622), (622, 464), (1086, 280), (1366, 284)] = true := by
  decide +kernel

private theorem p_625_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 1) t8keys_p625 [(1650, 97)] = true := by
  decide +kernel

private theorem p_part_625_ok :
    PartRawOK (61, 1, 1, 2) t8keys_p625 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 622), (622, 464), (1086, 280), (1366, 284), (1650, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p625 t8keys_shard4_ok.l_p625 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_625_pb0, p_625_pb1, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p625]; decide +kernel) (by
    have hsp : ([(0, 622), (622, 464), (1086, 280), (1366, 284), (1650, 97)] : List (ℕ × ℕ)) = [(0, 622), (622, 464), (1086, 280), (1366, 284)] ++ [(1650, 97)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_625_cb0, p_625_cb1, Bool.and_self])

private theorem p_647_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 36) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_647_ok :
    PartRawOK (61, 36, 4, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_647_pb0
    rfl rfl

private theorem p_663_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 96) t8Trees_61 (bitsOf8 96) (survivorCellGroups8.getD 25 []) t8keys_p663 [.cells 0 7] = true := by
  decide +kernel

private theorem p_663_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 96) t8keys_p663 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_663_ok :
    PartRawOK (61, 96, 96, 25) t8keys_p663 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p663 t8keys_shard1_ok.l_p663 (by decide +kernel)
    (by decide +kernel) p_663_pb0
    (by rw [t8keys_shard1_ok.l_p663]; decide +kernel) p_663_cb0

private theorem p_681_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 239) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_681_ok :
    PartRawOK (61, 239, 128, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_681_pb0
    rfl rfl

private theorem p_708_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 20) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 26 []) t8keys_p708 [.cells 0 2] = true := by
  decide +kernel

private theorem p_708_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p708 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_708_ok :
    PartRawOK (61, 255, 20, 26) t8keys_p708 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p708 t8keys_shard2_ok.l_p708 (by decide +kernel)
    (by decide +kernel) p_708_pb0
    (by rw [t8keys_shard2_ok.l_p708]; decide +kernel) p_708_cb0

private theorem p_713_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 72) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p713 [.cells 0 4] = true := by
  decide +kernel

private theorem p_713_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p713 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_713_ok :
    PartRawOK (61, 255, 72, 27) t8keys_p713 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p713 t8keys_shard4_ok.l_p713 (by decide +kernel)
    (by decide +kernel) p_713_pb0
    (by rw [t8keys_shard4_ok.l_p713]; decide +kernel) p_713_cb0

theorem t8_shard_24_ok :
    ∀ e ∈ t8ShardEntries_24, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_24, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_15_ok
  · exact p_part_37_ok
  · exact p_part_78_ok
  · exact p_part_83_ok
  · exact p_part_103_ok
  · exact p_part_106_ok
  · exact p_part_132_ok
  · exact p_part_140_ok
  · exact p_part_177_ok
  · exact p_part_217_ok
  · exact p_part_229_ok
  · exact p_part_266_ok
  · exact p_part_268_ok
  · exact p_part_301_ok
  · exact p_part_311_ok
  · exact p_part_327_ok
  · exact p_part_344_ok
  · exact p_part_421_ok
  · exact p_part_427_ok
  · exact p_part_432_ok
  · exact p_part_449_ok
  · exact p_part_453_ok
  · exact p_part_467_ok
  · exact p_part_482_ok
  · exact p_part_495_ok
  · exact p_part_506_ok
  · exact p_part_550_ok
  · exact p_part_562_ok
  · exact p_part_584_ok
  · exact p_part_586_ok
  · exact p_part_616_ok
  · exact p_part_617_ok
  · exact p_part_625_ok
  · exact p_part_647_ok
  · exact p_part_663_ok
  · exact p_part_681_ok
  · exact p_part_708_ok
  · exact p_part_713_ok

end Sweep
end KnotVolume
