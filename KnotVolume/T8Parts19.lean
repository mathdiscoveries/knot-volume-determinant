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

def t8ShardMeta_19 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((6, 44, 0, 23), 6, 0),
  ((11, 37, 0, 52), 7, 0),
  ((13, 52, 0, 45), 5, 0),
  ((21, 19, 0, 48), 1, 0),
  ((21, 41, 8, 77), 101, 12),
  ((21, 161, 0, 48), 1, 0),
  ((30, 21, 0, 58), 6, 0),
  ((31, 26, 0, 89), 5, 5),
  ((34, 223, 0, 15), 140, 28),
  ((34, 223, 4, 67), 0, 0),
  ((35, 42, 0, 89), 5, 5),
  ((37, 10, 2, 82), 1, 0),
  ((40, 191, 16, 74), 3, 0),
  ((40, 221, 0, 47), 0, 0),
  ((42, 175, 0, 54), 0, 0),
  ((42, 223, 2, 75), 3, 0),
  ((43, 11, 2, 93), 94, 54),
  ((43, 44, 0, 43), 1, 0),
  ((44, 48, 32, 61), 0, 0),
  ((44, 245, 0, 42), 0, 0),
  ((44, 253, 16, 61), 0, 0),
  ((45, 69, 0, 53), 6, 0),
  ((46, 50, 2, 94), 105, 62),
  ((48, 12, 0, 59), 0, 0),
  ((48, 80, 64, 84), 4, 0),
  ((52, 80, 0, 37), 0, 0),
  ((53, 253, 0, 12), 21, 2),
  ((56, 246, 0, 37), 0, 0),
  ((56, 247, 16, 65), 3, 0),
  ((57, 239, 4, 68), 14, 0),
  ((57, 251, 2, 81), 0, 0),
  ((58, 183, 0, 59), 0, 0),
  ((61, 3, 1, 63), 0, 0),
  ((61, 32, 32, 2), 1747, 798),
  ((61, 64, 0, 13), 57, 12),
  ((61, 127, 2, 64), 0, 0),
  ((61, 247, 16, 63), 0, 0),
  ((61, 253, 0, 10), 9, 0)
]

def t8ShardEntries_19 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((6, 44, 0, 23), t8keys_p5, 6, 0),
  ((11, 37, 0, 52), t8keys_p10, 7, 0),
  ((13, 52, 0, 45), t8keys_p25, 5, 0),
  ((21, 19, 0, 48), t8keys_p49, 1, 0),
  ((21, 41, 8, 77), t8keys_p61, 101, 12),
  ((21, 161, 0, 48), t8keys_p80, 1, 0),
  ((30, 21, 0, 58), t8keys_p37, 6, 0),
  ((31, 26, 0, 89), t8keys_p26, 5, 5),
  ((34, 223, 0, 15), t8keys_p122, 140, 28),
  ((34, 223, 4, 67), ([] : List ℕ), 0, 0),
  ((35, 42, 0, 89), t8keys_p166, 5, 5),
  ((37, 10, 2, 82), t8keys_p187, 1, 0),
  ((40, 191, 16, 74), t8keys_p244, 3, 0),
  ((40, 221, 0, 47), ([] : List ℕ), 0, 0),
  ((42, 175, 0, 54), ([] : List ℕ), 0, 0),
  ((42, 223, 2, 75), t8keys_p250, 3, 0),
  ((43, 11, 2, 93), t8keys_p295, 94, 54),
  ((43, 44, 0, 43), t8keys_p315, 1, 0),
  ((44, 48, 32, 61), ([] : List ℕ), 0, 0),
  ((44, 245, 0, 42), ([] : List ℕ), 0, 0),
  ((44, 253, 16, 61), ([] : List ℕ), 0, 0),
  ((45, 69, 0, 53), t8keys_p363, 6, 0),
  ((46, 50, 2, 94), t8keys_p392, 105, 62),
  ((48, 12, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 80, 64, 84), t8keys_p439, 4, 0),
  ((52, 80, 0, 37), ([] : List ℕ), 0, 0),
  ((53, 253, 0, 12), t8keys_p479, 21, 2),
  ((56, 246, 0, 37), ([] : List ℕ), 0, 0),
  ((56, 247, 16, 65), t8keys_p521, 3, 0),
  ((57, 239, 4, 68), t8keys_p539, 14, 0),
  ((57, 251, 2, 81), ([] : List ℕ), 0, 0),
  ((58, 183, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 3, 1, 63), ([] : List ℕ), 0, 0),
  ((61, 32, 32, 2), t8keys_p642, 1747, 798),
  ((61, 64, 0, 13), t8keys_p651, 57, 12),
  ((61, 127, 2, 64), ([] : List ℕ), 0, 0),
  ((61, 247, 16, 63), ([] : List ℕ), 0, 0),
  ((61, 253, 0, 10), t8keys_p692, 9, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_5_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_6 (bitsOf8 44) (survivorCellGroups8.getD 23 []) t8keys_p5 [.cells 0 3] = true := by
  decide +kernel

private theorem p_5_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_6 (bitsOf8 44) t8keys_p5 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_5_ok :
    PartRawOK (6, 44, 0, 23) t8keys_p5 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_6 t8_trees_ok.nerve_6
    (by decide +kernel)
    t8keys_shard6_ok.v_p5 t8keys_shard6_ok.l_p5 (by decide +kernel)
    (by decide +kernel) p_5_pb0
    (by rw [t8keys_shard6_ok.l_p5]; decide +kernel) p_5_cb0

private theorem p_10_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 37) (survivorCellGroups8.getD 52 []) t8keys_p10 [.cells 0 4] = true := by
  decide +kernel

private theorem p_10_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 37) t8keys_p10 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_10_ok :
    PartRawOK (11, 37, 0, 52) t8keys_p10 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard3_ok.v_p10 t8keys_shard3_ok.l_p10 (by decide +kernel)
    (by decide +kernel) p_10_pb0
    (by rw [t8keys_shard3_ok.l_p10]; decide +kernel) p_10_cb0

private theorem p_25_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 52) (survivorCellGroups8.getD 45 []) t8keys_p25 [.cells 0 3] = true := by
  decide +kernel

private theorem p_25_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 52) t8keys_p25 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_25_ok :
    PartRawOK (13, 52, 0, 45) t8keys_p25 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard1_ok.v_p25 t8keys_shard1_ok.l_p25 (by decide +kernel)
    (by decide +kernel) p_25_pb0
    (by rw [t8keys_shard1_ok.l_p25]; decide +kernel) p_25_cb0

private theorem p_49_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 19) (survivorCellGroups8.getD 48 []) t8keys_p49 [.cells 0 2] = true := by
  decide +kernel

private theorem p_49_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 19) t8keys_p49 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_49_ok :
    PartRawOK (21, 19, 0, 48) t8keys_p49 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p49 t8keys_shard6_ok.l_p49 (by decide +kernel)
    (by decide +kernel) p_49_pb0
    (by rw [t8keys_shard6_ok.l_p49]; decide +kernel) p_49_cb0

private theorem p_61_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_21 (bitsOf8 41) (survivorCellGroups8.getD 77 []) t8keys_p61 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_61_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 41) t8keys_p61 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_61_ok :
    PartRawOK (21, 41, 8, 77) t8keys_p61 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard1_ok.v_p61 t8keys_shard1_ok.l_p61 (by decide +kernel)
    (by decide +kernel) p_61_pb0
    (by rw [t8keys_shard1_ok.l_p61]; decide +kernel) p_61_cb0

private theorem p_80_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 161) (survivorCellGroups8.getD 48 []) t8keys_p80 [.cells 0 2] = true := by
  decide +kernel

private theorem p_80_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 161) t8keys_p80 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_80_ok :
    PartRawOK (21, 161, 0, 48) t8keys_p80 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard2_ok.v_p80 t8keys_shard2_ok.l_p80 (by decide +kernel)
    (by decide +kernel) p_80_pb0
    (by rw [t8keys_shard2_ok.l_p80]; decide +kernel) p_80_cb0

private theorem p_85_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 21) (survivorCellGroups8.getD 58 []) t8keys_p37 [.cells 0 3] = true := by
  decide +kernel

private theorem p_85_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 21) t8keys_p37 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_85_ok :
    PartRawOK (30, 21, 0, 58) t8keys_p37 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard6_ok.v_p37 t8keys_shard6_ok.l_p37 (by decide +kernel)
    (by decide +kernel) p_85_pb0
    (by rw [t8keys_shard6_ok.l_p37]; decide +kernel) p_85_cb0

private theorem p_92_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 26) (survivorCellGroups8.getD 89 []) t8keys_p26 [.cells 0 3] = true := by
  decide +kernel

private theorem p_92_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 26) t8keys_p26 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_92_ok :
    PartRawOK (31, 26, 0, 89) t8keys_p26 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard3_ok.v_p26 t8keys_shard3_ok.l_p26 (by decide +kernel)
    (by decide +kernel) p_92_pb0
    (by rw [t8keys_shard3_ok.l_p26]; decide +kernel) p_92_cb0

private theorem p_150_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 223) (survivorCellGroups8.getD 15 []) t8keys_p122 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_150_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 223) t8keys_p122 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_150_ok :
    PartRawOK (34, 223, 0, 15) t8keys_p122 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard0_ok.v_p122 t8keys_shard0_ok.l_p122 (by decide +kernel)
    (by decide +kernel) p_150_pb0
    (by rw [t8keys_shard0_ok.l_p122]; decide +kernel) p_150_cb0

private theorem p_152_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_34 (bitsOf8 223) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_152_ok :
    PartRawOK (34, 223, 4, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_152_pb0
    rfl rfl

private theorem p_166_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 42) (survivorCellGroups8.getD 89 []) t8keys_p166 [.cells 0 3] = true := by
  decide +kernel

private theorem p_166_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 42) t8keys_p166 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_166_ok :
    PartRawOK (35, 42, 0, 89) t8keys_p166 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard3_ok.v_p166 t8keys_shard3_ok.l_p166 (by decide +kernel)
    (by decide +kernel) p_166_pb0
    (by rw [t8keys_shard3_ok.l_p166]; decide +kernel) p_166_cb0

private theorem p_187_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 2) t8Trees_37 (bitsOf8 10) (survivorCellGroups8.getD 82 []) t8keys_p187 [.cells 0 8] = true := by
  decide +kernel

private theorem p_187_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 10) t8keys_p187 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_187_ok :
    PartRawOK (37, 10, 2, 82) t8keys_p187 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard7_ok.v_p187 t8keys_shard7_ok.l_p187 (by decide +kernel)
    (by decide +kernel) p_187_pb0
    (by rw [t8keys_shard7_ok.l_p187]; decide +kernel) p_187_cb0

private theorem p_244_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_40 (bitsOf8 191) (survivorCellGroups8.getD 74 []) t8keys_p244 [.cells 0 8] = true := by
  decide +kernel

private theorem p_244_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 191) t8keys_p244 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_244_ok :
    PartRawOK (40, 191, 16, 74) t8keys_p244 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard7_ok.v_p244 t8keys_shard7_ok.l_p244 (by decide +kernel)
    (by decide +kernel) p_244_pb0
    (by rw [t8keys_shard7_ok.l_p244]; decide +kernel) p_244_cb0

private theorem p_248_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 221) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_248_ok :
    PartRawOK (40, 221, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_248_pb0
    rfl rfl

private theorem p_272_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 175) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_272_ok :
    PartRawOK (42, 175, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_272_pb0
    rfl rfl

private theorem p_287_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_42 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p250 [.cells 0 8] = true := by
  decide +kernel

private theorem p_287_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 223) t8keys_p250 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_287_ok :
    PartRawOK (42, 223, 2, 75) t8keys_p250 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard1_ok.v_p250 t8keys_shard1_ok.l_p250 (by decide +kernel)
    (by decide +kernel) p_287_pb0
    (by rw [t8keys_shard1_ok.l_p250]; decide +kernel) p_287_cb0

private theorem p_295_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_43 (bitsOf8 11) (survivorCellGroups8.getD 93 []) t8keys_p295 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_295_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 11) t8keys_p295 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_295_ok :
    PartRawOK (43, 11, 2, 93) t8keys_p295 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p295 t8keys_shard4_ok.l_p295 (by decide +kernel)
    (by decide +kernel) p_295_pb0
    (by rw [t8keys_shard4_ok.l_p295]; decide +kernel) p_295_cb0

private theorem p_315_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 44) (survivorCellGroups8.getD 43 []) t8keys_p315 [.cells 0 1] = true := by
  decide +kernel

private theorem p_315_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 44) t8keys_p315 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_315_ok :
    PartRawOK (43, 44, 0, 43) t8keys_p315 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p315 t8keys_shard3_ok.l_p315 (by decide +kernel)
    (by decide +kernel) p_315_pb0
    (by rw [t8keys_shard3_ok.l_p315]; decide +kernel) p_315_cb0

private theorem p_347_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_44 (bitsOf8 48) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_347_ok :
    PartRawOK (44, 48, 32, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_347_pb0
    rfl rfl

private theorem p_354_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 245) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_354_ok :
    PartRawOK (44, 245, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_354_pb0
    rfl rfl

private theorem p_357_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_44 (bitsOf8 253) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_357_ok :
    PartRawOK (44, 253, 16, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_357_pb0
    rfl rfl

private theorem p_363_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 69) (survivorCellGroups8.getD 53 []) t8keys_p363 [.cells 0 4] = true := by
  decide +kernel

private theorem p_363_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 69) t8keys_p363 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_363_ok :
    PartRawOK (45, 69, 0, 53) t8keys_p363 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard5_ok.v_p363 t8keys_shard5_ok.l_p363 (by decide +kernel)
    (by decide +kernel) p_363_pb0
    (by rw [t8keys_shard5_ok.l_p363]; decide +kernel) p_363_cb0

private theorem p_392_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_46 (bitsOf8 50) (survivorCellGroups8.getD 94 []) t8keys_p392 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_392_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 50) t8keys_p392 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_392_ok :
    PartRawOK (46, 50, 2, 94) t8keys_p392 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p392 t8keys_shard2_ok.l_p392 (by decide +kernel)
    (by decide +kernel) p_392_pb0
    (by rw [t8keys_shard2_ok.l_p392]; decide +kernel) p_392_cb0

private theorem p_423_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 12) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_423_ok :
    PartRawOK (48, 12, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_423_pb0
    rfl rfl

private theorem p_439_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 64) t8Trees_48 (bitsOf8 80) (survivorCellGroups8.getD 84 []) t8keys_p439 [.cells 0 8] = true := by
  decide +kernel

private theorem p_439_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 80) t8keys_p439 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_439_ok :
    PartRawOK (48, 80, 64, 84) t8keys_p439 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard4_ok.v_p439 t8keys_shard4_ok.l_p439 (by decide +kernel)
    (by decide +kernel) p_439_pb0
    (by rw [t8keys_shard4_ok.l_p439]; decide +kernel) p_439_cb0

private theorem p_464_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 80) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_464_ok :
    PartRawOK (52, 80, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_464_pb0
    rfl rfl

private theorem p_479_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_53 (bitsOf8 253) (survivorCellGroups8.getD 12 []) t8keys_p479 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_479_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_53 (bitsOf8 253) t8keys_p479 [(0, 21)] = true := by
  decide +kernel

private theorem p_part_479_ok :
    PartRawOK (53, 253, 0, 12) t8keys_p479 21 2 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    t8keys_shard1_ok.v_p479 t8keys_shard1_ok.l_p479 (by decide +kernel)
    (by decide +kernel) p_479_pb0
    (by rw [t8keys_shard1_ok.l_p479]; decide +kernel) p_479_cb0

private theorem p_516_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 246) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_516_ok :
    PartRawOK (56, 246, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_516_pb0
    rfl rfl

private theorem p_521_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 65 []) t8keys_p521 [.cells 0 8] = true := by
  decide +kernel

private theorem p_521_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 247) t8keys_p521 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_521_ok :
    PartRawOK (56, 247, 16, 65) t8keys_p521 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard3_ok.v_p521 t8keys_shard3_ok.l_p521 (by decide +kernel)
    (by decide +kernel) p_521_pb0
    (by rw [t8keys_shard3_ok.l_p521]; decide +kernel) p_521_cb0

private theorem p_539_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 68 []) t8keys_p539 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_539_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p539 [(0, 14)] = true := by
  decide +kernel

private theorem p_part_539_ok :
    PartRawOK (57, 239, 4, 68) t8keys_p539 14 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 14)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p539 t8keys_shard6_ok.l_p539 (by decide +kernel)
    (by decide +kernel) p_539_pb0
    (by rw [t8keys_shard6_ok.l_p539]; decide +kernel) p_539_cb0

private theorem p_551_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_57 (bitsOf8 251) (survivorCellGroups8.getD 81 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_551_ok :
    PartRawOK (57, 251, 2, 81) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_551_pb0
    rfl rfl

private theorem p_612_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 183) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_612_ok :
    PartRawOK (58, 183, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_612_pb0
    rfl rfl

private theorem p_628_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 3) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_628_ok :
    PartRawOK (61, 3, 1, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_628_pb0
    rfl rfl

private theorem p_642_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 32) (survivorCellGroups8.getD 2 []) t8keys_p642 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_642_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 32) (survivorCellGroups8.getD 2 []) t8keys_p642 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_642_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 32) t8keys_p642 [(0, 779), (779, 309), (1088, 296), (1384, 255)] = true := by
  decide +kernel

private theorem p_642_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 32) t8keys_p642 [(1639, 108)] = true := by
  decide +kernel

private theorem p_part_642_ok :
    PartRawOK (61, 32, 32, 2) t8keys_p642 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 779), (779, 309), (1088, 296), (1384, 255), (1639, 108)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p642 t8keys_shard2_ok.l_p642 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_642_pb0, p_642_pb1, Bool.and_self])
    (by rw [t8keys_shard2_ok.l_p642]; decide +kernel) (by
    have hsp : ([(0, 779), (779, 309), (1088, 296), (1384, 255), (1639, 108)] : List (ℕ × ℕ)) = [(0, 779), (779, 309), (1088, 296), (1384, 255)] ++ [(1639, 108)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_642_cb0, p_642_cb1, Bool.and_self])

private theorem p_651_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 64) (survivorCellGroups8.getD 13 []) t8keys_p651 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_651_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 64) t8keys_p651 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_651_ok :
    PartRawOK (61, 64, 0, 13) t8keys_p651 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p651 t8keys_shard6_ok.l_p651 (by decide +kernel)
    (by decide +kernel) p_651_pb0
    (by rw [t8keys_shard6_ok.l_p651]; decide +kernel) p_651_cb0

private theorem p_666_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 127) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_666_ok :
    PartRawOK (61, 127, 2, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_666_pb0
    rfl rfl

private theorem p_684_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 247) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_684_ok :
    PartRawOK (61, 247, 16, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_684_pb0
    rfl rfl

private theorem p_692_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 253) (survivorCellGroups8.getD 10 []) t8keys_p692 [.cells 0 7] = true := by
  decide +kernel

private theorem p_692_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 253) t8keys_p692 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_692_ok :
    PartRawOK (61, 253, 0, 10) t8keys_p692 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p692 t8keys_shard5_ok.l_p692 (by decide +kernel)
    (by decide +kernel) p_692_pb0
    (by rw [t8keys_shard5_ok.l_p692]; decide +kernel) p_692_cb0

theorem t8_shard_19_ok :
    ∀ e ∈ t8ShardEntries_19, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_19, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_5_ok
  · exact p_part_10_ok
  · exact p_part_25_ok
  · exact p_part_49_ok
  · exact p_part_61_ok
  · exact p_part_80_ok
  · exact p_part_85_ok
  · exact p_part_92_ok
  · exact p_part_150_ok
  · exact p_part_152_ok
  · exact p_part_166_ok
  · exact p_part_187_ok
  · exact p_part_244_ok
  · exact p_part_248_ok
  · exact p_part_272_ok
  · exact p_part_287_ok
  · exact p_part_295_ok
  · exact p_part_315_ok
  · exact p_part_347_ok
  · exact p_part_354_ok
  · exact p_part_357_ok
  · exact p_part_363_ok
  · exact p_part_392_ok
  · exact p_part_423_ok
  · exact p_part_439_ok
  · exact p_part_464_ok
  · exact p_part_479_ok
  · exact p_part_516_ok
  · exact p_part_521_ok
  · exact p_part_539_ok
  · exact p_part_551_ok
  · exact p_part_612_ok
  · exact p_part_628_ok
  · exact p_part_642_ok
  · exact p_part_651_ok
  · exact p_part_666_ok
  · exact p_part_684_ok
  · exact p_part_692_ok

end Sweep
end KnotVolume
