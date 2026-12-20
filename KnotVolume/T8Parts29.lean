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

def t8ShardMeta_29 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((11, 21, 0, 52), 7, 0),
  ((20, 152, 0, 44), 5, 0),
  ((21, 19, 2, 77), 101, 12),
  ((21, 52, 0, 55), 5, 0),
  ((32, 19, 0, 89), 5, 5),
  ((33, 40, 0, 38), 0, 0),
  ((33, 223, 8, 66), 3, 0),
  ((34, 207, 0, 50), 0, 0),
  ((34, 253, 16, 66), 3, 0),
  ((36, 19, 0, 89), 5, 5),
  ((39, 3, 0, 57), 0, 0),
  ((39, 129, 128, 79), 0, 0),
  ((39, 223, 2, 34), 0, 0),
  ((40, 207, 0, 54), 0, 0),
  ((41, 191, 2, 75), 3, 0),
  ((42, 191, 0, 19), 116, 20),
  ((42, 219, 0, 47), 0, 0),
  ((43, 133, 0, 86), 1, 1),
  ((43, 164, 128, 93), 94, 54),
  ((45, 44, 0, 53), 6, 0),
  ((46, 49, 1, 92), 59, 23),
  ((46, 104, 0, 85), 1, 1),
  ((46, 137, 128, 91), 97, 40),
  ((48, 10, 2, 84), 4, 0),
  ((48, 144, 0, 59), 0, 0),
  ((52, 65, 1, 65), 3, 0),
  ((53, 16, 0, 12), 21, 2),
  ((53, 253, 1, 62), 0, 0),
  ((55, 9, 8, 82), 1, 0),
  ((55, 33, 0, 56), 0, 0),
  ((57, 223, 16, 71), 0, 0),
  ((57, 253, 0, 17), 69, 19),
  ((57, 255, 32, 6), 1158, 345),
  ((57, 255, 9, 29), 60, 25),
  ((57, 255, 6, 30), 15, 3),
  ((58, 127, 8, 84), 4, 0),
  ((61, 34, 32, 63), 0, 0),
  ((61, 251, 2, 64), 0, 0),
  ((61, 255, 17, 27), 2, 0)
]

def t8ShardEntries_29 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((11, 21, 0, 52), t8keys_p8, 7, 0),
  ((20, 152, 0, 44), t8keys_p47, 5, 0),
  ((21, 19, 2, 77), t8keys_p50, 101, 12),
  ((21, 52, 0, 55), t8keys_p31, 5, 0),
  ((32, 19, 0, 89), t8keys_p20, 5, 5),
  ((33, 40, 0, 38), ([] : List ℕ), 0, 0),
  ((33, 223, 8, 66), t8keys_p125, 3, 0),
  ((34, 207, 0, 50), ([] : List ℕ), 0, 0),
  ((34, 253, 16, 66), t8keys_p132, 3, 0),
  ((36, 19, 0, 89), t8keys_p20, 5, 5),
  ((39, 3, 0, 57), ([] : List ℕ), 0, 0),
  ((39, 129, 128, 79), ([] : List ℕ), 0, 0),
  ((39, 223, 2, 34), ([] : List ℕ), 0, 0),
  ((40, 207, 0, 54), ([] : List ℕ), 0, 0),
  ((41, 191, 2, 75), t8keys_p241, 3, 0),
  ((42, 191, 0, 19), t8keys_p258, 116, 20),
  ((42, 219, 0, 47), ([] : List ℕ), 0, 0),
  ((43, 133, 0, 86), t8keys_p330, 1, 1),
  ((43, 164, 128, 93), t8keys_p335, 94, 54),
  ((45, 44, 0, 53), t8keys_p361, 6, 0),
  ((46, 49, 1, 92), t8keys_p389, 59, 23),
  ((46, 104, 0, 85), t8keys_p328, 1, 1),
  ((46, 137, 128, 91), t8keys_p407, 97, 40),
  ((48, 10, 2, 84), t8keys_p422, 4, 0),
  ((48, 144, 0, 59), ([] : List ℕ), 0, 0),
  ((52, 65, 1, 65), t8keys_p461, 3, 0),
  ((53, 16, 0, 12), t8keys_p472, 21, 2),
  ((53, 253, 1, 62), ([] : List ℕ), 0, 0),
  ((55, 9, 8, 82), t8keys_p486, 1, 0),
  ((55, 33, 0, 56), ([] : List ℕ), 0, 0),
  ((57, 223, 16, 71), ([] : List ℕ), 0, 0),
  ((57, 253, 0, 17), t8keys_p556, 69, 19),
  ((57, 255, 32, 6), t8keys_p574, 1158, 345),
  ((57, 255, 9, 29), t8keys_p579, 60, 25),
  ((57, 255, 6, 30), t8keys_p583, 15, 3),
  ((58, 127, 8, 84), t8keys_p607, 4, 0),
  ((61, 34, 32, 63), ([] : List ℕ), 0, 0),
  ((61, 251, 2, 64), ([] : List ℕ), 0, 0),
  ((61, 255, 17, 27), t8keys_p703, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_8_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 21) (survivorCellGroups8.getD 52 []) t8keys_p8 [.cells 0 4] = true := by
  decide +kernel

private theorem p_8_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 21) t8keys_p8 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_8_ok :
    PartRawOK (11, 21, 0, 52) t8keys_p8 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard1_ok.v_p8 t8keys_shard1_ok.l_p8 (by decide +kernel)
    (by decide +kernel) p_8_pb0
    (by rw [t8keys_shard1_ok.l_p8]; decide +kernel) p_8_cb0

private theorem p_47_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 152) (survivorCellGroups8.getD 44 []) t8keys_p47 [.cells 0 4] = true := by
  decide +kernel

private theorem p_47_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 152) t8keys_p47 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_47_ok :
    PartRawOK (20, 152, 0, 44) t8keys_p47 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard2_ok.v_p47 t8keys_shard2_ok.l_p47 (by decide +kernel)
    (by decide +kernel) p_47_pb0
    (by rw [t8keys_shard2_ok.l_p47]; decide +kernel) p_47_cb0

private theorem p_50_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_21 (bitsOf8 19) (survivorCellGroups8.getD 77 []) t8keys_p50 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_50_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 19) t8keys_p50 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_50_ok :
    PartRawOK (21, 19, 2, 77) t8keys_p50 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p50 t8keys_shard7_ok.l_p50 (by decide +kernel)
    (by decide +kernel) p_50_pb0
    (by rw [t8keys_shard7_ok.l_p50]; decide +kernel) p_50_cb0

private theorem p_68_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 52) (survivorCellGroups8.getD 55 []) t8keys_p31 [.cells 0 2] = true := by
  decide +kernel

private theorem p_68_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 52) t8keys_p31 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_68_ok :
    PartRawOK (21, 52, 0, 55) t8keys_p31 5 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p31 t8keys_shard6_ok.l_p31 (by decide +kernel)
    (by decide +kernel) p_68_pb0
    (by rw [t8keys_shard6_ok.l_p31]; decide +kernel) p_68_cb0

private theorem p_98_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 19) (survivorCellGroups8.getD 89 []) t8keys_p20 [.cells 0 3] = true := by
  decide +kernel

private theorem p_98_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 19) t8keys_p20 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_98_ok :
    PartRawOK (32, 19, 0, 89) t8keys_p20 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard0_ok.v_p20 t8keys_shard0_ok.l_p20 (by decide +kernel)
    (by decide +kernel) p_98_pb0
    (by rw [t8keys_shard0_ok.l_p20]; decide +kernel) p_98_cb0

private theorem p_114_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 40) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_114_ok :
    PartRawOK (33, 40, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_114_pb0
    rfl rfl

private theorem p_125_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_33 (bitsOf8 223) (survivorCellGroups8.getD 66 []) t8keys_p125 [.cells 0 8] = true := by
  decide +kernel

private theorem p_125_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 223) t8keys_p125 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_125_ok :
    PartRawOK (33, 223, 8, 66) t8keys_p125 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard0_ok.v_p125 t8keys_shard0_ok.l_p125 (by decide +kernel)
    (by decide +kernel) p_125_pb0
    (by rw [t8keys_shard0_ok.l_p125]; decide +kernel) p_125_cb0

private theorem p_148_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 207) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_148_ok :
    PartRawOK (34, 207, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_148_pb0
    rfl rfl

private theorem p_160_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_34 (bitsOf8 253) (survivorCellGroups8.getD 66 []) t8keys_p132 [.cells 0 8] = true := by
  decide +kernel

private theorem p_160_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 253) t8keys_p132 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_160_ok :
    PartRawOK (34, 253, 16, 66) t8keys_p132 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard5_ok.v_p132 t8keys_shard5_ok.l_p132 (by decide +kernel)
    (by decide +kernel) p_160_pb0
    (by rw [t8keys_shard5_ok.l_p132]; decide +kernel) p_160_cb0

private theorem p_172_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 19) (survivorCellGroups8.getD 89 []) t8keys_p20 [.cells 0 3] = true := by
  decide +kernel

private theorem p_172_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 19) t8keys_p20 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_172_ok :
    PartRawOK (36, 19, 0, 89) t8keys_p20 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard0_ok.v_p20 t8keys_shard0_ok.l_p20 (by decide +kernel)
    (by decide +kernel) p_172_pb0
    (by rw [t8keys_shard0_ok.l_p20]; decide +kernel) p_172_cb0

private theorem p_209_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 3) (survivorCellGroups8.getD 57 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_209_ok :
    PartRawOK (39, 3, 0, 57) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_209_pb0
    rfl rfl

private theorem p_220_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_39 (bitsOf8 129) (survivorCellGroups8.getD 79 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_220_ok :
    PartRawOK (39, 129, 128, 79) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_220_pb0
    rfl rfl

private theorem p_226_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_39 (bitsOf8 223) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_226_ok :
    PartRawOK (39, 223, 2, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_226_pb0
    rfl rfl

private theorem p_245_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 207) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_245_ok :
    PartRawOK (40, 207, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_245_pb0
    rfl rfl

private theorem p_260_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_41 (bitsOf8 191) (survivorCellGroups8.getD 75 []) t8keys_p241 [.cells 0 8] = true := by
  decide +kernel

private theorem p_260_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 191) t8keys_p241 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_260_ok :
    PartRawOK (41, 191, 2, 75) t8keys_p241 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard4_ok.v_p241 t8keys_shard4_ok.l_p241 (by decide +kernel)
    (by decide +kernel) p_260_pb0
    (by rw [t8keys_shard4_ok.l_p241]; decide +kernel) p_260_cb0

private theorem p_276_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 191) (survivorCellGroups8.getD 19 []) t8keys_p258 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_276_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 191) t8keys_p258 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_276_ok :
    PartRawOK (42, 191, 0, 19) t8keys_p258 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard1_ok.v_p258 t8keys_shard1_ok.l_p258 (by decide +kernel)
    (by decide +kernel) p_276_pb0
    (by rw [t8keys_shard1_ok.l_p258]; decide +kernel) p_276_cb0

private theorem p_282_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 219) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_282_ok :
    PartRawOK (42, 219, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_282_pb0
    rfl rfl

private theorem p_330_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 133) (survivorCellGroups8.getD 86 []) t8keys_p330 [.cells 0 1] = true := by
  decide +kernel

private theorem p_330_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 133) t8keys_p330 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_330_ok :
    PartRawOK (43, 133, 0, 86) t8keys_p330 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard1_ok.v_p330 t8keys_shard1_ok.l_p330 (by decide +kernel)
    (by decide +kernel) p_330_pb0
    (by rw [t8keys_shard1_ok.l_p330]; decide +kernel) p_330_cb0

private theorem p_335_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_43 (bitsOf8 164) (survivorCellGroups8.getD 93 []) t8keys_p335 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_335_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 164) t8keys_p335 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_335_ok :
    PartRawOK (43, 164, 128, 93) t8keys_p335 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard6_ok.v_p335 t8keys_shard6_ok.l_p335 (by decide +kernel)
    (by decide +kernel) p_335_pb0
    (by rw [t8keys_shard6_ok.l_p335]; decide +kernel) p_335_cb0

private theorem p_361_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 44) (survivorCellGroups8.getD 53 []) t8keys_p361 [.cells 0 4] = true := by
  decide +kernel

private theorem p_361_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 44) t8keys_p361 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_361_ok :
    PartRawOK (45, 44, 0, 53) t8keys_p361 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard1_ok.v_p361 t8keys_shard1_ok.l_p361 (by decide +kernel)
    (by decide +kernel) p_361_pb0
    (by rw [t8keys_shard1_ok.l_p361]; decide +kernel) p_361_cb0

private theorem p_389_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_46 (bitsOf8 49) (survivorCellGroups8.getD 92 []) t8keys_p389 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_389_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 49) t8keys_p389 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_389_ok :
    PartRawOK (46, 49, 1, 92) t8keys_p389 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p389 t8keys_shard3_ok.l_p389 (by decide +kernel)
    (by decide +kernel) p_389_pb0
    (by rw [t8keys_shard3_ok.l_p389]; decide +kernel) p_389_cb0

private theorem p_402_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 104) (survivorCellGroups8.getD 85 []) t8keys_p328 [.cells 0 1] = true := by
  decide +kernel

private theorem p_402_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 104) t8keys_p328 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_402_ok :
    PartRawOK (46, 104, 0, 85) t8keys_p328 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard0_ok.v_p328 t8keys_shard0_ok.l_p328 (by decide +kernel)
    (by decide +kernel) p_402_pb0
    (by rw [t8keys_shard0_ok.l_p328]; decide +kernel) p_402_cb0

private theorem p_407_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_46 (bitsOf8 137) (survivorCellGroups8.getD 91 []) t8keys_p407 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_407_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 137) t8keys_p407 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_407_ok :
    PartRawOK (46, 137, 128, 91) t8keys_p407 97 40 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p407 t8keys_shard5_ok.l_p407 (by decide +kernel)
    (by decide +kernel) p_407_pb0
    (by rw [t8keys_shard5_ok.l_p407]; decide +kernel) p_407_cb0

private theorem p_422_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 2) t8Trees_48 (bitsOf8 10) (survivorCellGroups8.getD 84 []) t8keys_p422 [.cells 0 8] = true := by
  decide +kernel

private theorem p_422_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 10) t8keys_p422 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_422_ok :
    PartRawOK (48, 10, 2, 84) t8keys_p422 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard1_ok.v_p422 t8keys_shard1_ok.l_p422 (by decide +kernel)
    (by decide +kernel) p_422_pb0
    (by rw [t8keys_shard1_ok.l_p422]; decide +kernel) p_422_cb0

private theorem p_442_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 144) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_442_ok :
    PartRawOK (48, 144, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_442_pb0
    rfl rfl

private theorem p_461_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_52 (bitsOf8 65) (survivorCellGroups8.getD 65 []) t8keys_p461 [.cells 0 8] = true := by
  decide +kernel

private theorem p_461_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 65) t8keys_p461 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_461_ok :
    PartRawOK (52, 65, 1, 65) t8keys_p461 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard7_ok.v_p461 t8keys_shard7_ok.l_p461 (by decide +kernel)
    (by decide +kernel) p_461_pb0
    (by rw [t8keys_shard7_ok.l_p461]; decide +kernel) p_461_cb0

private theorem p_472_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_53 (bitsOf8 16) (survivorCellGroups8.getD 12 []) t8keys_p472 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_472_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_53 (bitsOf8 16) t8keys_p472 [(0, 21)] = true := by
  decide +kernel

private theorem p_part_472_ok :
    PartRawOK (53, 16, 0, 12) t8keys_p472 21 2 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    t8keys_shard4_ok.v_p472 t8keys_shard4_ok.l_p472 (by decide +kernel)
    (by decide +kernel) p_472_pb0
    (by rw [t8keys_shard4_ok.l_p472]; decide +kernel) p_472_cb0

private theorem p_480_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_53 (bitsOf8 253) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_480_ok :
    PartRawOK (53, 253, 1, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_480_pb0
    rfl rfl

private theorem p_486_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 8) t8Trees_55 (bitsOf8 9) (survivorCellGroups8.getD 82 []) t8keys_p486 [.cells 0 8] = true := by
  decide +kernel

private theorem p_486_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 9) t8keys_p486 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_486_ok :
    PartRawOK (55, 9, 8, 82) t8keys_p486 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard7_ok.v_p486 t8keys_shard7_ok.l_p486 (by decide +kernel)
    (by decide +kernel) p_486_pb0
    (by rw [t8keys_shard7_ok.l_p486]; decide +kernel) p_486_cb0

private theorem p_494_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 33) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_494_ok :
    PartRawOK (55, 33, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_494_pb0
    rfl rfl

private theorem p_536_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 223) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_536_ok :
    PartRawOK (57, 223, 16, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_536_pb0
    rfl rfl

private theorem p_556_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 253) (survivorCellGroups8.getD 17 []) t8keys_p556 [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1] = true := by
  decide +kernel

private theorem p_556_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 253) t8keys_p556 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_556_ok :
    PartRawOK (57, 253, 0, 17) t8keys_p556 69 19 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4, .cells 4 2, .cells 6 5, .cells 11 1]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p556 t8keys_shard4_ok.l_p556 (by decide +kernel)
    (by decide +kernel) p_556_pb0
    (by rw [t8keys_shard4_ok.l_p556]; decide +kernel) p_556_cb0

private theorem p_574_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p574 [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] = true := by
  decide +kernel

private theorem p_574_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p574 [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] = true := by
  decide +kernel

private theorem p_574_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p574 [.cells 35 14, .cells 49 8] = true := by
  decide +kernel

private theorem p_574_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p574 [(0, 1136), (1136, 22)] = true := by
  decide +kernel

private theorem p_part_574_ok :
    PartRawOK (57, 255, 32, 6) t8keys_p574 1158 345 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8]) (cchunks := [(0, 1136), (1136, 22)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard5_ok.v_p574 t8keys_shard5_ok.l_p574 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8] : List PlaceChunk) = [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] ++ [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] ++ [.cells 35 14, .cells 49 8] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_574_pb0, p_574_pb1, p_574_pb2, Bool.and_self])
    (by rw [t8keys_shard5_ok.l_p574]; decide +kernel) p_574_cb0

private theorem p_579_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 9) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p579 [.cells 0 19] = true := by
  decide +kernel

private theorem p_579_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p579 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_579_ok :
    PartRawOK (57, 255, 9, 29) t8keys_p579 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard5_ok.v_p579 t8keys_shard5_ok.l_p579 (by decide +kernel)
    (by decide +kernel) p_579_pb0
    (by rw [t8keys_shard5_ok.l_p579]; decide +kernel) p_579_cb0

private theorem p_583_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 6) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 30 []) t8keys_p583 [.cells 0 12] = true := by
  decide +kernel

private theorem p_583_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p583 [(0, 15)] = true := by
  decide +kernel

private theorem p_part_583_ok :
    PartRawOK (57, 255, 6, 30) t8keys_p583 15 3 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 12]) (cchunks := [(0, 15)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p583 t8keys_shard1_ok.l_p583 (by decide +kernel)
    (by decide +kernel) p_583_pb0
    (by rw [t8keys_shard1_ok.l_p583]; decide +kernel) p_583_cb0

private theorem p_607_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 8) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p607 [.cells 0 8] = true := by
  decide +kernel

private theorem p_607_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p607 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_607_ok :
    PartRawOK (58, 127, 8, 84) t8keys_p607 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard2_ok.v_p607 t8keys_shard2_ok.l_p607 (by decide +kernel)
    (by decide +kernel) p_607_pb0
    (by rw [t8keys_shard2_ok.l_p607]; decide +kernel) p_607_cb0

private theorem p_645_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 34) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_645_ok :
    PartRawOK (61, 34, 32, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_645_pb0
    rfl rfl

private theorem p_688_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 251) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_688_ok :
    PartRawOK (61, 251, 2, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_688_pb0
    rfl rfl

private theorem p_703_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 17) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p703 [.cells 0 4] = true := by
  decide +kernel

private theorem p_703_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p703 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_703_ok :
    PartRawOK (61, 255, 17, 27) t8keys_p703 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p703 t8keys_shard6_ok.l_p703 (by decide +kernel)
    (by decide +kernel) p_703_pb0
    (by rw [t8keys_shard6_ok.l_p703]; decide +kernel) p_703_cb0

theorem t8_shard_29_ok :
    ∀ e ∈ t8ShardEntries_29, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_29, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_8_ok
  · exact p_part_47_ok
  · exact p_part_50_ok
  · exact p_part_68_ok
  · exact p_part_98_ok
  · exact p_part_114_ok
  · exact p_part_125_ok
  · exact p_part_148_ok
  · exact p_part_160_ok
  · exact p_part_172_ok
  · exact p_part_209_ok
  · exact p_part_220_ok
  · exact p_part_226_ok
  · exact p_part_245_ok
  · exact p_part_260_ok
  · exact p_part_276_ok
  · exact p_part_282_ok
  · exact p_part_330_ok
  · exact p_part_335_ok
  · exact p_part_361_ok
  · exact p_part_389_ok
  · exact p_part_402_ok
  · exact p_part_407_ok
  · exact p_part_422_ok
  · exact p_part_442_ok
  · exact p_part_461_ok
  · exact p_part_472_ok
  · exact p_part_480_ok
  · exact p_part_486_ok
  · exact p_part_494_ok
  · exact p_part_536_ok
  · exact p_part_556_ok
  · exact p_part_574_ok
  · exact p_part_579_ok
  · exact p_part_583_ok
  · exact p_part_607_ok
  · exact p_part_645_ok
  · exact p_part_688_ok
  · exact p_part_703_ok

end Sweep
end KnotVolume
