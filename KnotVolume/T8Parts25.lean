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

def t8ShardMeta_25 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((16, 21, 0, 23), 6, 0),
  ((21, 49, 16, 35), 40, 0),
  ((21, 97, 0, 48), 1, 0),
  ((32, 28, 0, 89), 5, 5),
  ((33, 16, 0, 15), 140, 28),
  ((33, 223, 16, 66), 3, 0),
  ((36, 44, 0, 89), 5, 5),
  ((37, 36, 0, 56), 0, 0),
  ((39, 3, 2, 78), 3, 0),
  ((39, 223, 4, 79), 0, 0),
  ((41, 190, 0, 46), 0, 0),
  ((41, 191, 4, 75), 3, 0),
  ((41, 219, 0, 47), 0, 0),
  ((43, 13, 8, 90), 63, 24),
  ((43, 56, 16, 93), 94, 54),
  ((43, 69, 0, 86), 1, 1),
  ((46, 49, 0, 40), 1, 0),
  ((46, 56, 8, 92), 59, 23),
  ((46, 73, 64, 95), 97, 55),
  ((47, 13, 0, 23), 6, 0),
  ((49, 42, 0, 53), 6, 0),
  ((52, 66, 2, 65), 3, 0),
  ((53, 3, 2, 62), 0, 0),
  ((55, 3, 0, 56), 0, 0),
  ((55, 16, 0, 22), 69, 16),
  ((55, 18, 2, 82), 1, 0),
  ((57, 16, 0, 8), 18, 0),
  ((57, 223, 4, 72), 0, 0),
  ((57, 253, 1, 71), 0, 0),
  ((57, 255, 33, 29), 60, 25),
  ((57, 255, 132, 30), 15, 3),
  ((58, 119, 0, 59), 0, 0),
  ((58, 127, 16, 84), 4, 0),
  ((61, 2, 2, 2), 1747, 798),
  ((61, 3, 3, 25), 7, 0),
  ((61, 36, 36, 27), 2, 0),
  ((61, 127, 4, 63), 0, 0),
  ((61, 129, 128, 64), 0, 0)
]

def t8ShardEntries_25 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((16, 21, 0, 23), t8keys_p32, 6, 0),
  ((21, 49, 16, 35), t8keys_p64, 40, 0),
  ((21, 97, 0, 48), t8keys_p74, 1, 0),
  ((32, 28, 0, 89), t8keys_p27, 5, 5),
  ((33, 16, 0, 15), t8keys_p109, 140, 28),
  ((33, 223, 16, 66), t8keys_p126, 3, 0),
  ((36, 44, 0, 89), t8keys_p167, 5, 5),
  ((37, 36, 0, 56), ([] : List ℕ), 0, 0),
  ((39, 3, 2, 78), t8keys_p210, 3, 0),
  ((39, 223, 4, 79), ([] : List ℕ), 0, 0),
  ((41, 190, 0, 46), ([] : List ℕ), 0, 0),
  ((41, 191, 4, 75), t8keys_p242, 3, 0),
  ((41, 219, 0, 47), ([] : List ℕ), 0, 0),
  ((43, 13, 8, 90), t8keys_p298, 63, 24),
  ((43, 56, 16, 93), t8keys_p321, 94, 54),
  ((43, 69, 0, 86), t8keys_p322, 1, 1),
  ((46, 49, 0, 40), t8keys_p388, 1, 0),
  ((46, 56, 8, 92), t8keys_p396, 59, 23),
  ((46, 73, 64, 95), t8keys_p399, 97, 55),
  ((47, 13, 0, 23), t8keys_p414, 6, 0),
  ((49, 42, 0, 53), t8keys_p444, 6, 0),
  ((52, 66, 2, 65), t8keys_p463, 3, 0),
  ((53, 3, 2, 62), ([] : List ℕ), 0, 0),
  ((55, 3, 0, 56), ([] : List ℕ), 0, 0),
  ((55, 16, 0, 22), t8keys_p487, 69, 16),
  ((55, 18, 2, 82), t8keys_p491, 1, 0),
  ((57, 16, 0, 8), t8keys_p523, 18, 0),
  ((57, 223, 4, 72), ([] : List ℕ), 0, 0),
  ((57, 253, 1, 71), ([] : List ℕ), 0, 0),
  ((57, 255, 33, 29), t8keys_p580, 60, 25),
  ((57, 255, 132, 30), t8keys_p590, 15, 3),
  ((58, 119, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 127, 16, 84), t8keys_p608, 4, 0),
  ((61, 2, 2, 2), t8keys_p627, 1747, 798),
  ((61, 3, 3, 25), t8keys_p630, 7, 0),
  ((61, 36, 36, 27), t8keys_p648, 2, 0),
  ((61, 127, 4, 63), ([] : List ℕ), 0, 0),
  ((61, 129, 128, 64), ([] : List ℕ), 0, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_32_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_16 (bitsOf8 21) (survivorCellGroups8.getD 23 []) t8keys_p32 [.cells 0 3] = true := by
  decide +kernel

private theorem p_32_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_16 (bitsOf8 21) t8keys_p32 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_32_ok :
    PartRawOK (16, 21, 0, 23) t8keys_p32 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_16 t8_trees_ok.nerve_16
    (by decide +kernel)
    t8keys_shard3_ok.v_p32 t8keys_shard3_ok.l_p32 (by decide +kernel)
    (by decide +kernel) p_32_pb0
    (by rw [t8keys_shard3_ok.l_p32]; decide +kernel) p_32_cb0

private theorem p_64_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_21 (bitsOf8 49) (survivorCellGroups8.getD 35 []) t8keys_p64 [.cells 0 7, .cells 7 5] = true := by
  decide +kernel

private theorem p_64_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 49) t8keys_p64 [(0, 40)] = true := by
  decide +kernel

private theorem p_part_64_ok :
    PartRawOK (21, 49, 16, 35) t8keys_p64 40 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 5]) (cchunks := [(0, 40)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard5_ok.v_p64 t8keys_shard5_ok.l_p64 (by decide +kernel)
    (by decide +kernel) p_64_pb0
    (by rw [t8keys_shard5_ok.l_p64]; decide +kernel) p_64_cb0

private theorem p_74_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 97) (survivorCellGroups8.getD 48 []) t8keys_p74 [.cells 0 2] = true := by
  decide +kernel

private theorem p_74_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 97) t8keys_p74 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_74_ok :
    PartRawOK (21, 97, 0, 48) t8keys_p74 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p74 t8keys_shard7_ok.l_p74 (by decide +kernel)
    (by decide +kernel) p_74_pb0
    (by rw [t8keys_shard7_ok.l_p74]; decide +kernel) p_74_cb0

private theorem p_101_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 28) (survivorCellGroups8.getD 89 []) t8keys_p27 [.cells 0 3] = true := by
  decide +kernel

private theorem p_101_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 28) t8keys_p27 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_101_ok :
    PartRawOK (32, 28, 0, 89) t8keys_p27 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard5_ok.v_p27 t8keys_shard5_ok.l_p27 (by decide +kernel)
    (by decide +kernel) p_101_pb0
    (by rw [t8keys_shard5_ok.l_p27]; decide +kernel) p_101_cb0

private theorem p_109_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 16) (survivorCellGroups8.getD 15 []) t8keys_p109 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_109_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 16) t8keys_p109 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_109_ok :
    PartRawOK (33, 16, 0, 15) t8keys_p109 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard7_ok.v_p109 t8keys_shard7_ok.l_p109 (by decide +kernel)
    (by decide +kernel) p_109_pb0
    (by rw [t8keys_shard7_ok.l_p109]; decide +kernel) p_109_cb0

private theorem p_126_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_33 (bitsOf8 223) (survivorCellGroups8.getD 66 []) t8keys_p126 [.cells 0 8] = true := by
  decide +kernel

private theorem p_126_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 223) t8keys_p126 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_126_ok :
    PartRawOK (33, 223, 16, 66) t8keys_p126 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard3_ok.v_p126 t8keys_shard3_ok.l_p126 (by decide +kernel)
    (by decide +kernel) p_126_pb0
    (by rw [t8keys_shard3_ok.l_p126]; decide +kernel) p_126_cb0

private theorem p_175_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 44) (survivorCellGroups8.getD 89 []) t8keys_p167 [.cells 0 3] = true := by
  decide +kernel

private theorem p_175_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 44) t8keys_p167 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_175_ok :
    PartRawOK (36, 44, 0, 89) t8keys_p167 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard5_ok.v_p167 t8keys_shard5_ok.l_p167 (by decide +kernel)
    (by decide +kernel) p_175_pb0
    (by rw [t8keys_shard5_ok.l_p167]; decide +kernel) p_175_cb0

private theorem p_190_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 36) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_190_ok :
    PartRawOK (37, 36, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_190_pb0
    rfl rfl

private theorem p_210_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_39 (bitsOf8 3) (survivorCellGroups8.getD 78 []) t8keys_p210 [.cells 0 8] = true := by
  decide +kernel

private theorem p_210_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_39 (bitsOf8 3) t8keys_p210 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_210_ok :
    PartRawOK (39, 3, 2, 78) t8keys_p210 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard6_ok.v_p210 t8keys_shard6_ok.l_p210 (by decide +kernel)
    (by decide +kernel) p_210_pb0
    (by rw [t8keys_shard6_ok.l_p210]; decide +kernel) p_210_cb0

private theorem p_227_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_39 (bitsOf8 223) (survivorCellGroups8.getD 79 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_227_ok :
    PartRawOK (39, 223, 4, 79) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_227_pb0
    rfl rfl

private theorem p_257_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 190) (survivorCellGroups8.getD 46 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_257_ok :
    PartRawOK (41, 190, 0, 46) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_257_pb0
    rfl rfl

private theorem p_261_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_41 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p242 [.cells 0 8] = true := by
  decide +kernel

private theorem p_261_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 191) t8keys_p242 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_261_ok :
    PartRawOK (41, 191, 4, 75) t8keys_p242 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard5_ok.v_p242 t8keys_shard5_ok.l_p242 (by decide +kernel)
    (by decide +kernel) p_261_pb0
    (by rw [t8keys_shard5_ok.l_p242]; decide +kernel) p_261_cb0

private theorem p_264_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 219) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_264_ok :
    PartRawOK (41, 219, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_264_pb0
    rfl rfl

private theorem p_298_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_43 (bitsOf8 13) (survivorCellGroups8.getD 90 []) t8keys_p298 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_298_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 13) t8keys_p298 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_298_ok :
    PartRawOK (43, 13, 8, 90) t8keys_p298 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p298 t8keys_shard5_ok.l_p298 (by decide +kernel)
    (by decide +kernel) p_298_pb0
    (by rw [t8keys_shard5_ok.l_p298]; decide +kernel) p_298_cb0

private theorem p_321_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_43 (bitsOf8 56) (survivorCellGroups8.getD 93 []) t8keys_p321 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_321_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 56) t8keys_p321 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_321_ok :
    PartRawOK (43, 56, 16, 93) t8keys_p321 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p321 t8keys_shard1_ok.l_p321 (by decide +kernel)
    (by decide +kernel) p_321_pb0
    (by rw [t8keys_shard1_ok.l_p321]; decide +kernel) p_321_cb0

private theorem p_322_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 69) (survivorCellGroups8.getD 86 []) t8keys_p322 [.cells 0 1] = true := by
  decide +kernel

private theorem p_322_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 69) t8keys_p322 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_322_ok :
    PartRawOK (43, 69, 0, 86) t8keys_p322 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p322 t8keys_shard5_ok.l_p322 (by decide +kernel)
    (by decide +kernel) p_322_pb0
    (by rw [t8keys_shard5_ok.l_p322]; decide +kernel) p_322_cb0

private theorem p_388_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 49) (survivorCellGroups8.getD 40 []) t8keys_p388 [.cells 0 1] = true := by
  decide +kernel

private theorem p_388_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 49) t8keys_p388 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_388_ok :
    PartRawOK (46, 49, 0, 40) t8keys_p388 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p388 t8keys_shard5_ok.l_p388 (by decide +kernel)
    (by decide +kernel) p_388_pb0
    (by rw [t8keys_shard5_ok.l_p388]; decide +kernel) p_388_cb0

private theorem p_396_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_46 (bitsOf8 56) (survivorCellGroups8.getD 92 []) t8keys_p396 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_396_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 56) t8keys_p396 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_396_ok :
    PartRawOK (46, 56, 8, 92) t8keys_p396 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard4_ok.v_p396 t8keys_shard4_ok.l_p396 (by decide +kernel)
    (by decide +kernel) p_396_pb0
    (by rw [t8keys_shard4_ok.l_p396]; decide +kernel) p_396_cb0

private theorem p_399_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_46 (bitsOf8 73) (survivorCellGroups8.getD 95 []) t8keys_p399 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_399_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 73) t8keys_p399 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_399_ok :
    PartRawOK (46, 73, 64, 95) t8keys_p399 97 55 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p399 t8keys_shard3_ok.l_p399 (by decide +kernel)
    (by decide +kernel) p_399_pb0
    (by rw [t8keys_shard3_ok.l_p399]; decide +kernel) p_399_cb0

private theorem p_414_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_47 (bitsOf8 13) (survivorCellGroups8.getD 23 []) t8keys_p414 [.cells 0 3] = true := by
  decide +kernel

private theorem p_414_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_47 (bitsOf8 13) t8keys_p414 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_414_ok :
    PartRawOK (47, 13, 0, 23) t8keys_p414 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_47 t8_trees_ok.nerve_47
    (by decide +kernel)
    t8keys_shard4_ok.v_p414 t8keys_shard4_ok.l_p414 (by decide +kernel)
    (by decide +kernel) p_414_pb0
    (by rw [t8keys_shard4_ok.l_p414]; decide +kernel) p_414_cb0

private theorem p_444_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 42) (survivorCellGroups8.getD 53 []) t8keys_p444 [.cells 0 4] = true := by
  decide +kernel

private theorem p_444_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 42) t8keys_p444 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_444_ok :
    PartRawOK (49, 42, 0, 53) t8keys_p444 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard3_ok.v_p444 t8keys_shard3_ok.l_p444 (by decide +kernel)
    (by decide +kernel) p_444_pb0
    (by rw [t8keys_shard3_ok.l_p444]; decide +kernel) p_444_cb0

private theorem p_463_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_52 (bitsOf8 66) (survivorCellGroups8.getD 65 []) t8keys_p463 [.cells 0 8] = true := by
  decide +kernel

private theorem p_463_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 66) t8keys_p463 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_463_ok :
    PartRawOK (52, 66, 2, 65) t8keys_p463 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard1_ok.v_p463 t8keys_shard1_ok.l_p463 (by decide +kernel)
    (by decide +kernel) p_463_pb0
    (by rw [t8keys_shard1_ok.l_p463]; decide +kernel) p_463_cb0

private theorem p_471_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_53 (bitsOf8 3) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_471_ok :
    PartRawOK (53, 3, 2, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_471_pb0
    rfl rfl

private theorem p_483_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 3) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_483_ok :
    PartRawOK (55, 3, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_483_pb0
    rfl rfl

private theorem p_487_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 16) (survivorCellGroups8.getD 22 []) t8keys_p487 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2] = true := by
  decide +kernel

private theorem p_487_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 16) t8keys_p487 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_487_ok :
    PartRawOK (55, 16, 0, 22) t8keys_p487 69 16 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard0_ok.v_p487 t8keys_shard0_ok.l_p487 (by decide +kernel)
    (by decide +kernel) p_487_pb0
    (by rw [t8keys_shard0_ok.l_p487]; decide +kernel) p_487_cb0

private theorem p_491_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 2) t8Trees_55 (bitsOf8 18) (survivorCellGroups8.getD 82 []) t8keys_p491 [.cells 0 8] = true := by
  decide +kernel

private theorem p_491_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 18) t8keys_p491 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_491_ok :
    PartRawOK (55, 18, 2, 82) t8keys_p491 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard0_ok.v_p491 t8keys_shard0_ok.l_p491 (by decide +kernel)
    (by decide +kernel) p_491_pb0
    (by rw [t8keys_shard0_ok.l_p491]; decide +kernel) p_491_cb0

private theorem p_523_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 16) (survivorCellGroups8.getD 8 []) t8keys_p523 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_523_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_57 (bitsOf8 16) t8keys_p523 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_523_ok :
    PartRawOK (57, 16, 0, 8) t8keys_p523 18 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p523 t8keys_shard4_ok.l_p523 (by decide +kernel)
    (by decide +kernel) p_523_pb0
    (by rw [t8keys_shard4_ok.l_p523]; decide +kernel) p_523_cb0

private theorem p_534_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 223) (survivorCellGroups8.getD 72 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_534_ok :
    PartRawOK (57, 223, 4, 72) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_534_pb0
    rfl rfl

private theorem p_557_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 253) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_557_ok :
    PartRawOK (57, 253, 1, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_557_pb0
    rfl rfl

private theorem p_580_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 33) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p580 [.cells 0 19] = true := by
  decide +kernel

private theorem p_580_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p580 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_580_ok :
    PartRawOK (57, 255, 33, 29) t8keys_p580 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard0_ok.v_p580 t8keys_shard0_ok.l_p580 (by decide +kernel)
    (by decide +kernel) p_580_pb0
    (by rw [t8keys_shard0_ok.l_p580]; decide +kernel) p_580_cb0

private theorem p_590_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 132) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 30 []) t8keys_p590 [.cells 0 12] = true := by
  decide +kernel

private theorem p_590_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p590 [(0, 15)] = true := by
  decide +kernel

private theorem p_part_590_ok :
    PartRawOK (57, 255, 132, 30) t8keys_p590 15 3 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 12]) (cchunks := [(0, 15)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard5_ok.v_p590 t8keys_shard5_ok.l_p590 (by decide +kernel)
    (by decide +kernel) p_590_pb0
    (by rw [t8keys_shard5_ok.l_p590]; decide +kernel) p_590_cb0

private theorem p_599_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 119) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_599_ok :
    PartRawOK (58, 119, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_599_pb0
    rfl rfl

private theorem p_608_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 16) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p608 [.cells 0 8] = true := by
  decide +kernel

private theorem p_608_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p608 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_608_ok :
    PartRawOK (58, 127, 16, 84) t8keys_p608 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard3_ok.v_p608 t8keys_shard3_ok.l_p608 (by decide +kernel)
    (by decide +kernel) p_608_pb0
    (by rw [t8keys_shard3_ok.l_p608]; decide +kernel) p_608_cb0

private theorem p_627_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 2) (survivorCellGroups8.getD 2 []) t8keys_p627 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_627_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 2) (survivorCellGroups8.getD 2 []) t8keys_p627 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_627_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 2) t8keys_p627 [(0, 614), (614, 472), (1086, 284), (1370, 280)] = true := by
  decide +kernel

private theorem p_627_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 2) t8keys_p627 [(1650, 97)] = true := by
  decide +kernel

private theorem p_part_627_ok :
    PartRawOK (61, 2, 2, 2) t8keys_p627 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 614), (614, 472), (1086, 284), (1370, 280), (1650, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p627 t8keys_shard6_ok.l_p627 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_627_pb0, p_627_pb1, Bool.and_self])
    (by rw [t8keys_shard6_ok.l_p627]; decide +kernel) (by
    have hsp : ([(0, 614), (614, 472), (1086, 284), (1370, 280), (1650, 97)] : List (ℕ × ℕ)) = [(0, 614), (614, 472), (1086, 284), (1370, 280)] ++ [(1650, 97)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_627_cb0, p_627_cb1, Bool.and_self])

private theorem p_630_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 3) t8Trees_61 (bitsOf8 3) (survivorCellGroups8.getD 25 []) t8keys_p630 [.cells 0 7] = true := by
  decide +kernel

private theorem p_630_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 3) t8keys_p630 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_630_ok :
    PartRawOK (61, 3, 3, 25) t8keys_p630 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p630 t8keys_shard4_ok.l_p630 (by decide +kernel)
    (by decide +kernel) p_630_pb0
    (by rw [t8keys_shard4_ok.l_p630]; decide +kernel) p_630_cb0

private theorem p_648_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 36) t8Trees_61 (bitsOf8 36) (survivorCellGroups8.getD 27 []) t8keys_p648 [.cells 0 4] = true := by
  decide +kernel

private theorem p_648_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 36) t8keys_p648 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_648_ok :
    PartRawOK (61, 36, 36, 27) t8keys_p648 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p648 t8keys_shard6_ok.l_p648 (by decide +kernel)
    (by decide +kernel) p_648_pb0
    (by rw [t8keys_shard6_ok.l_p648]; decide +kernel) p_648_cb0

private theorem p_667_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 127) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_667_ok :
    PartRawOK (61, 127, 4, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_667_pb0
    rfl rfl

private theorem p_671_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 129) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_671_ok :
    PartRawOK (61, 129, 128, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_671_pb0
    rfl rfl

theorem t8_shard_25_ok :
    ∀ e ∈ t8ShardEntries_25, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_25, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_32_ok
  · exact p_part_64_ok
  · exact p_part_74_ok
  · exact p_part_101_ok
  · exact p_part_109_ok
  · exact p_part_126_ok
  · exact p_part_175_ok
  · exact p_part_190_ok
  · exact p_part_210_ok
  · exact p_part_227_ok
  · exact p_part_257_ok
  · exact p_part_261_ok
  · exact p_part_264_ok
  · exact p_part_298_ok
  · exact p_part_321_ok
  · exact p_part_322_ok
  · exact p_part_388_ok
  · exact p_part_396_ok
  · exact p_part_399_ok
  · exact p_part_414_ok
  · exact p_part_444_ok
  · exact p_part_463_ok
  · exact p_part_471_ok
  · exact p_part_483_ok
  · exact p_part_487_ok
  · exact p_part_491_ok
  · exact p_part_523_ok
  · exact p_part_534_ok
  · exact p_part_557_ok
  · exact p_part_580_ok
  · exact p_part_590_ok
  · exact p_part_599_ok
  · exact p_part_608_ok
  · exact p_part_627_ok
  · exact p_part_630_ok
  · exact p_part_648_ok
  · exact p_part_667_ok
  · exact p_part_671_ok

end Sweep
end KnotVolume
