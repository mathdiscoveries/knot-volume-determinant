/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys0
public import KnotVolume.T8Keys2
public import KnotVolume.T8Keys3
public import KnotVolume.T8Keys4
public import KnotVolume.T8Keys5
public import KnotVolume.T8Keys6
public import KnotVolume.T8Keys7

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_30 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((5, 41, 0, 18), 7, 0),
  ((14, 28, 0, 45), 5, 0),
  ((20, 88, 0, 44), 5, 0),
  ((21, 35, 0, 48), 1, 0),
  ((30, 49, 0, 58), 6, 0),
  ((31, 35, 0, 89), 5, 5),
  ((33, 18, 0, 50), 0, 0),
  ((33, 18, 2, 66), 3, 0),
  ((33, 24, 8, 34), 0, 0),
  ((34, 48, 0, 50), 0, 0),
  ((34, 223, 8, 66), 3, 0),
  ((35, 50, 0, 89), 5, 5),
  ((37, 4, 0, 22), 69, 16),
  ((37, 68, 64, 82), 1, 0),
  ((37, 72, 0, 56), 0, 0),
  ((38, 82, 0, 87), 5, 5),
  ((39, 17, 16, 34), 0, 0),
  ((40, 223, 8, 74), 3, 0),
  ((42, 189, 0, 47), 0, 0),
  ((42, 223, 0, 19), 116, 20),
  ((43, 104, 0, 86), 1, 1),
  ((43, 104, 64, 93), 94, 54),
  ((44, 223, 0, 11), 24, 4),
  ((45, 35, 0, 53), 6, 0),
  ((46, 13, 4, 94), 105, 62),
  ((46, 25, 16, 92), 59, 23),
  ((46, 42, 0, 88), 1, 1),
  ((46, 81, 0, 85), 1, 1),
  ((46, 81, 64, 95), 97, 55),
  ((52, 33, 1, 65), 3, 0),
  ((53, 223, 1, 62), 0, 0),
  ((55, 24, 0, 56), 0, 0),
  ((55, 65, 64, 83), 0, 0),
  ((57, 255, 128, 6), 1158, 345),
  ((58, 125, 0, 59), 0, 0),
  ((58, 127, 1, 84), 4, 0),
  ((61, 34, 2, 63), 0, 0),
  ((61, 129, 129, 27), 2, 0),
  ((61, 247, 32, 64), 0, 0)
]

def t8ShardEntries_30 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((5, 41, 0, 18), t8keys_p1, 7, 0),
  ((14, 28, 0, 45), t8keys_p27, 5, 0),
  ((20, 88, 0, 44), t8keys_p44, 5, 0),
  ((21, 35, 0, 48), t8keys_p56, 1, 0),
  ((30, 49, 0, 58), t8keys_p88, 6, 0),
  ((31, 35, 0, 89), t8keys_p22, 5, 5),
  ((33, 18, 0, 50), ([] : List ℕ), 0, 0),
  ((33, 18, 2, 66), t8keys_p111, 3, 0),
  ((33, 24, 8, 34), ([] : List ℕ), 0, 0),
  ((34, 48, 0, 50), ([] : List ℕ), 0, 0),
  ((34, 223, 8, 66), t8keys_p125, 3, 0),
  ((35, 50, 0, 89), t8keys_p24, 5, 5),
  ((37, 4, 0, 22), t8keys_p178, 69, 16),
  ((37, 68, 64, 82), t8keys_p195, 1, 0),
  ((37, 72, 0, 56), ([] : List ℕ), 0, 0),
  ((38, 82, 0, 87), t8keys_p206, 5, 5),
  ((39, 17, 16, 34), ([] : List ℕ), 0, 0),
  ((40, 223, 8, 74), t8keys_p125, 3, 0),
  ((42, 189, 0, 47), ([] : List ℕ), 0, 0),
  ((42, 223, 0, 19), t8keys_p267, 116, 20),
  ((43, 104, 0, 86), t8keys_p328, 1, 1),
  ((43, 104, 64, 93), t8keys_p329, 94, 54),
  ((44, 223, 0, 11), t8keys_p350, 24, 4),
  ((45, 35, 0, 53), t8keys_p358, 6, 0),
  ((46, 13, 4, 94), t8keys_p370, 105, 62),
  ((46, 25, 16, 92), t8keys_p378, 59, 23),
  ((46, 42, 0, 88), t8keys_p313, 1, 1),
  ((46, 81, 0, 85), t8keys_p72, 1, 1),
  ((46, 81, 64, 95), t8keys_p401, 97, 55),
  ((52, 33, 1, 65), t8keys_p454, 3, 0),
  ((53, 223, 1, 62), ([] : List ℕ), 0, 0),
  ((55, 24, 0, 56), ([] : List ℕ), 0, 0),
  ((55, 65, 64, 83), ([] : List ℕ), 0, 0),
  ((57, 255, 128, 6), t8keys_p576, 1158, 345),
  ((58, 125, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 127, 1, 84), t8keys_p604, 4, 0),
  ((61, 34, 2, 63), ([] : List ℕ), 0, 0),
  ((61, 129, 129, 27), t8keys_p672, 2, 0),
  ((61, 247, 32, 64), ([] : List ℕ), 0, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_1_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_5 (bitsOf8 41) (survivorCellGroups8.getD 18 []) t8keys_p1 [.cells 0 4] = true := by
  decide +kernel

private theorem p_1_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_5 (bitsOf8 41) t8keys_p1 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_1_ok :
    PartRawOK (5, 41, 0, 18) t8keys_p1 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_5 t8_trees_ok.nerve_5
    (by decide +kernel)
    t8keys_shard4_ok.v_p1 t8keys_shard4_ok.l_p1 (by decide +kernel)
    (by decide +kernel) p_1_pb0
    (by rw [t8keys_shard4_ok.l_p1]; decide +kernel) p_1_cb0

private theorem p_27_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 28) (survivorCellGroups8.getD 45 []) t8keys_p27 [.cells 0 3] = true := by
  decide +kernel

private theorem p_27_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 28) t8keys_p27 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_27_ok :
    PartRawOK (14, 28, 0, 45) t8keys_p27 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard5_ok.v_p27 t8keys_shard5_ok.l_p27 (by decide +kernel)
    (by decide +kernel) p_27_pb0
    (by rw [t8keys_shard5_ok.l_p27]; decide +kernel) p_27_cb0

private theorem p_44_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 88) (survivorCellGroups8.getD 44 []) t8keys_p44 [.cells 0 4] = true := by
  decide +kernel

private theorem p_44_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 88) t8keys_p44 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_44_ok :
    PartRawOK (20, 88, 0, 44) t8keys_p44 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard3_ok.v_p44 t8keys_shard3_ok.l_p44 (by decide +kernel)
    (by decide +kernel) p_44_pb0
    (by rw [t8keys_shard3_ok.l_p44]; decide +kernel) p_44_cb0

private theorem p_56_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 35) (survivorCellGroups8.getD 48 []) t8keys_p56 [.cells 0 2] = true := by
  decide +kernel

private theorem p_56_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 35) t8keys_p56 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_56_ok :
    PartRawOK (21, 35, 0, 48) t8keys_p56 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard0_ok.v_p56 t8keys_shard0_ok.l_p56 (by decide +kernel)
    (by decide +kernel) p_56_pb0
    (by rw [t8keys_shard0_ok.l_p56]; decide +kernel) p_56_cb0

private theorem p_88_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 49) (survivorCellGroups8.getD 58 []) t8keys_p88 [.cells 0 3] = true := by
  decide +kernel

private theorem p_88_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 49) t8keys_p88 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_88_ok :
    PartRawOK (30, 49, 0, 58) t8keys_p88 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard2_ok.v_p88 t8keys_shard2_ok.l_p88 (by decide +kernel)
    (by decide +kernel) p_88_pb0
    (by rw [t8keys_shard2_ok.l_p88]; decide +kernel) p_88_cb0

private theorem p_94_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 35) (survivorCellGroups8.getD 89 []) t8keys_p22 [.cells 0 3] = true := by
  decide +kernel

private theorem p_94_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 35) t8keys_p22 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_94_ok :
    PartRawOK (31, 35, 0, 89) t8keys_p22 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard4_ok.v_p22 t8keys_shard4_ok.l_p22 (by decide +kernel)
    (by decide +kernel) p_94_pb0
    (by rw [t8keys_shard4_ok.l_p22]; decide +kernel) p_94_cb0

private theorem p_110_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 18) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_110_ok :
    PartRawOK (33, 18, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_110_pb0
    rfl rfl

private theorem p_111_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_33 (bitsOf8 18) (survivorCellGroups8.getD 66 []) t8keys_p111 [.cells 0 8] = true := by
  decide +kernel

private theorem p_111_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 18) t8keys_p111 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_111_ok :
    PartRawOK (33, 18, 2, 66) t8keys_p111 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard4_ok.v_p111 t8keys_shard4_ok.l_p111 (by decide +kernel)
    (by decide +kernel) p_111_pb0
    (by rw [t8keys_shard4_ok.l_p111]; decide +kernel) p_111_cb0

private theorem p_112_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_33 (bitsOf8 24) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_112_ok :
    PartRawOK (33, 24, 8, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_112_pb0
    rfl rfl

private theorem p_144_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 48) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_144_ok :
    PartRawOK (34, 48, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_144_pb0
    rfl rfl

private theorem p_153_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_34 (bitsOf8 223) (survivorCellGroups8.getD 66 []) t8keys_p125 [.cells 0 8] = true := by
  decide +kernel

private theorem p_153_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 223) t8keys_p125 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_153_ok :
    PartRawOK (34, 223, 8, 66) t8keys_p125 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard0_ok.v_p125 t8keys_shard0_ok.l_p125 (by decide +kernel)
    (by decide +kernel) p_153_pb0
    (by rw [t8keys_shard0_ok.l_p125]; decide +kernel) p_153_cb0

private theorem p_168_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 50) (survivorCellGroups8.getD 89 []) t8keys_p24 [.cells 0 3] = true := by
  decide +kernel

private theorem p_168_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 50) t8keys_p24 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_168_ok :
    PartRawOK (35, 50, 0, 89) t8keys_p24 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard7_ok.v_p24 t8keys_shard7_ok.l_p24 (by decide +kernel)
    (by decide +kernel) p_168_pb0
    (by rw [t8keys_shard7_ok.l_p24]; decide +kernel) p_168_cb0

private theorem p_178_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 4) (survivorCellGroups8.getD 22 []) t8keys_p178 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2] = true := by
  decide +kernel

private theorem p_178_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 4) t8keys_p178 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_178_ok :
    PartRawOK (37, 4, 0, 22) t8keys_p178 69 16 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard2_ok.v_p178 t8keys_shard2_ok.l_p178 (by decide +kernel)
    (by decide +kernel) p_178_pb0
    (by rw [t8keys_shard2_ok.l_p178]; decide +kernel) p_178_cb0

private theorem p_195_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 64) t8Trees_37 (bitsOf8 68) (survivorCellGroups8.getD 82 []) t8keys_p195 [.cells 0 8] = true := by
  decide +kernel

private theorem p_195_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 68) t8keys_p195 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_195_ok :
    PartRawOK (37, 68, 64, 82) t8keys_p195 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard2_ok.v_p195 t8keys_shard2_ok.l_p195 (by decide +kernel)
    (by decide +kernel) p_195_pb0
    (by rw [t8keys_shard2_ok.l_p195]; decide +kernel) p_195_cb0

private theorem p_196_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 72) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_196_ok :
    PartRawOK (37, 72, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_196_pb0
    rfl rfl

private theorem p_206_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 82) (survivorCellGroups8.getD 87 []) t8keys_p206 [.cells 0 2] = true := by
  decide +kernel

private theorem p_206_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 82) t8keys_p206 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_206_ok :
    PartRawOK (38, 82, 0, 87) t8keys_p206 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard4_ok.v_p206 t8keys_shard4_ok.l_p206 (by decide +kernel)
    (by decide +kernel) p_206_pb0
    (by rw [t8keys_shard4_ok.l_p206]; decide +kernel) p_206_cb0

private theorem p_213_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_39 (bitsOf8 17) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_213_ok :
    PartRawOK (39, 17, 16, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_213_pb0
    rfl rfl

private theorem p_252_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 8) t8Trees_40 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p125 [.cells 0 8] = true := by
  decide +kernel

private theorem p_252_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 223) t8keys_p125 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_252_ok :
    PartRawOK (40, 223, 8, 74) t8keys_p125 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard0_ok.v_p125 t8keys_shard0_ok.l_p125 (by decide +kernel)
    (by decide +kernel) p_252_pb0
    (by rw [t8keys_shard0_ok.l_p125]; decide +kernel) p_252_cb0

private theorem p_274_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 189) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_274_ok :
    PartRawOK (42, 189, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_274_pb0
    rfl rfl

private theorem p_285_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 223) (survivorCellGroups8.getD 19 []) t8keys_p267 [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1] = true := by
  decide +kernel

private theorem p_285_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 223) t8keys_p267 [(0, 116)] = true := by
  decide +kernel

private theorem p_part_285_ok :
    PartRawOK (42, 223, 0, 19) t8keys_p267 116 20 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4, .cells 4 3, .cells 7 2, .cells 9 3, .cells 12 1]) (cchunks := [(0, 116)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard3_ok.v_p267 t8keys_shard3_ok.l_p267 (by decide +kernel)
    (by decide +kernel) p_285_pb0
    (by rw [t8keys_shard3_ok.l_p267]; decide +kernel) p_285_cb0

private theorem p_328_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 104) (survivorCellGroups8.getD 86 []) t8keys_p328 [.cells 0 1] = true := by
  decide +kernel

private theorem p_328_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 104) t8keys_p328 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_328_ok :
    PartRawOK (43, 104, 0, 86) t8keys_p328 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard0_ok.v_p328 t8keys_shard0_ok.l_p328 (by decide +kernel)
    (by decide +kernel) p_328_pb0
    (by rw [t8keys_shard0_ok.l_p328]; decide +kernel) p_328_cb0

private theorem p_329_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 64) t8Trees_43 (bitsOf8 104) (survivorCellGroups8.getD 93 []) t8keys_p329 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_329_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 104) t8keys_p329 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_329_ok :
    PartRawOK (43, 104, 64, 93) t8keys_p329 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p329 t8keys_shard7_ok.l_p329 (by decide +kernel)
    (by decide +kernel) p_329_pb0
    (by rw [t8keys_shard7_ok.l_p329]; decide +kernel) p_329_cb0

private theorem p_350_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 223) (survivorCellGroups8.getD 11 []) t8keys_p350 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_350_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_44 (bitsOf8 223) t8keys_p350 [(0, 24)] = true := by
  decide +kernel

private theorem p_part_350_ok :
    PartRawOK (44, 223, 0, 11) t8keys_p350 24 4 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 24)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    t8keys_shard7_ok.v_p350 t8keys_shard7_ok.l_p350 (by decide +kernel)
    (by decide +kernel) p_350_pb0
    (by rw [t8keys_shard7_ok.l_p350]; decide +kernel) p_350_cb0

private theorem p_358_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 35) (survivorCellGroups8.getD 53 []) t8keys_p358 [.cells 0 4] = true := by
  decide +kernel

private theorem p_358_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 35) t8keys_p358 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_358_ok :
    PartRawOK (45, 35, 0, 53) t8keys_p358 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard4_ok.v_p358 t8keys_shard4_ok.l_p358 (by decide +kernel)
    (by decide +kernel) p_358_pb0
    (by rw [t8keys_shard4_ok.l_p358]; decide +kernel) p_358_cb0

private theorem p_370_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_46 (bitsOf8 13) (survivorCellGroups8.getD 94 []) t8keys_p370 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_370_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 13) t8keys_p370 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_370_ok :
    PartRawOK (46, 13, 4, 94) t8keys_p370 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard0_ok.v_p370 t8keys_shard0_ok.l_p370 (by decide +kernel)
    (by decide +kernel) p_370_pb0
    (by rw [t8keys_shard0_ok.l_p370]; decide +kernel) p_370_cb0

private theorem p_378_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_46 (bitsOf8 25) (survivorCellGroups8.getD 92 []) t8keys_p378 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_378_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 25) t8keys_p378 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_378_ok :
    PartRawOK (46, 25, 16, 92) t8keys_p378 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p378 t8keys_shard5_ok.l_p378 (by decide +kernel)
    (by decide +kernel) p_378_pb0
    (by rw [t8keys_shard5_ok.l_p378]; decide +kernel) p_378_cb0

private theorem p_383_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 42) (survivorCellGroups8.getD 88 []) t8keys_p313 [.cells 0 2] = true := by
  decide +kernel

private theorem p_383_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 42) t8keys_p313 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_383_ok :
    PartRawOK (46, 42, 0, 88) t8keys_p313 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p313 t8keys_shard2_ok.l_p313 (by decide +kernel)
    (by decide +kernel) p_383_pb0
    (by rw [t8keys_shard2_ok.l_p313]; decide +kernel) p_383_cb0

private theorem p_400_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 81) (survivorCellGroups8.getD 85 []) t8keys_p72 [.cells 0 1] = true := by
  decide +kernel

private theorem p_400_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 81) t8keys_p72 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_400_ok :
    PartRawOK (46, 81, 0, 85) t8keys_p72 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p72 t8keys_shard6_ok.l_p72 (by decide +kernel)
    (by decide +kernel) p_400_pb0
    (by rw [t8keys_shard6_ok.l_p72]; decide +kernel) p_400_cb0

private theorem p_401_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_46 (bitsOf8 81) (survivorCellGroups8.getD 95 []) t8keys_p401 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_401_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 81) t8keys_p401 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_401_ok :
    PartRawOK (46, 81, 64, 95) t8keys_p401 97 55 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard4_ok.v_p401 t8keys_shard4_ok.l_p401 (by decide +kernel)
    (by decide +kernel) p_401_pb0
    (by rw [t8keys_shard4_ok.l_p401]; decide +kernel) p_401_cb0

private theorem p_454_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_52 (bitsOf8 33) (survivorCellGroups8.getD 65 []) t8keys_p454 [.cells 0 8] = true := by
  decide +kernel

private theorem p_454_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 33) t8keys_p454 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_454_ok :
    PartRawOK (52, 33, 1, 65) t8keys_p454 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard4_ok.v_p454 t8keys_shard4_ok.l_p454 (by decide +kernel)
    (by decide +kernel) p_454_pb0
    (by rw [t8keys_shard4_ok.l_p454]; decide +kernel) p_454_cb0

private theorem p_477_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_53 (bitsOf8 223) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_477_ok :
    PartRawOK (53, 223, 1, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_477_pb0
    rfl rfl

private theorem p_492_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 24) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_492_ok :
    PartRawOK (55, 24, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_492_pb0
    rfl rfl

private theorem p_498_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 64) t8Trees_55 (bitsOf8 65) (survivorCellGroups8.getD 83 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_498_ok :
    PartRawOK (55, 65, 64, 83) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_498_pb0
    rfl rfl

private theorem p_576_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p576 [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] = true := by
  decide +kernel

private theorem p_576_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p576 [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] = true := by
  decide +kernel

private theorem p_576_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 6 []) t8keys_p576 [.cells 35 14, .cells 49 8] = true := by
  decide +kernel

private theorem p_576_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p576 [(0, 1137), (1137, 21)] = true := by
  decide +kernel

private theorem p_part_576_ok :
    PartRawOK (57, 255, 128, 6) t8keys_p576 1158 345 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8]) (cchunks := [(0, 1137), (1137, 21)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p576 t8keys_shard3_ok.l_p576 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2, .cells 35 14, .cells 49 8] : List PlaceChunk) = [.cells 0 8, .cells 8 4, .cells 12 1, .cells 13 5, .cells 18 6] ++ [.cells 24 3, .cells 27 1, .cells 28 1, .cells 29 4, .cells 33 2] ++ [.cells 35 14, .cells 49 8] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_576_pb0, p_576_pb1, p_576_pb2, Bool.and_self])
    (by rw [t8keys_shard3_ok.l_p576]; decide +kernel) p_576_cb0

private theorem p_601_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 125) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_601_ok :
    PartRawOK (58, 125, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_601_pb0
    rfl rfl

private theorem p_604_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 1) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p604 [.cells 0 8] = true := by
  decide +kernel

private theorem p_604_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p604 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_604_ok :
    PartRawOK (58, 127, 1, 84) t8keys_p604 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard0_ok.v_p604 t8keys_shard0_ok.l_p604 (by decide +kernel)
    (by decide +kernel) p_604_pb0
    (by rw [t8keys_shard0_ok.l_p604]; decide +kernel) p_604_cb0

private theorem p_644_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 34) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_644_ok :
    PartRawOK (61, 34, 2, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_644_pb0
    rfl rfl

private theorem p_672_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 129) t8Trees_61 (bitsOf8 129) (survivorCellGroups8.getD 27 []) t8keys_p672 [.cells 0 4] = true := by
  decide +kernel

private theorem p_672_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 129) t8keys_p672 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_672_ok :
    PartRawOK (61, 129, 129, 27) t8keys_p672 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p672 t8keys_shard4_ok.l_p672 (by decide +kernel)
    (by decide +kernel) p_672_pb0
    (by rw [t8keys_shard4_ok.l_p672]; decide +kernel) p_672_cb0

private theorem p_685_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 247) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_685_ok :
    PartRawOK (61, 247, 32, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_685_pb0
    rfl rfl

theorem t8_shard_30_ok :
    ∀ e ∈ t8ShardEntries_30, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_30, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_1_ok
  · exact p_part_27_ok
  · exact p_part_44_ok
  · exact p_part_56_ok
  · exact p_part_88_ok
  · exact p_part_94_ok
  · exact p_part_110_ok
  · exact p_part_111_ok
  · exact p_part_112_ok
  · exact p_part_144_ok
  · exact p_part_153_ok
  · exact p_part_168_ok
  · exact p_part_178_ok
  · exact p_part_195_ok
  · exact p_part_196_ok
  · exact p_part_206_ok
  · exact p_part_213_ok
  · exact p_part_252_ok
  · exact p_part_274_ok
  · exact p_part_285_ok
  · exact p_part_328_ok
  · exact p_part_329_ok
  · exact p_part_350_ok
  · exact p_part_358_ok
  · exact p_part_370_ok
  · exact p_part_378_ok
  · exact p_part_383_ok
  · exact p_part_400_ok
  · exact p_part_401_ok
  · exact p_part_454_ok
  · exact p_part_477_ok
  · exact p_part_492_ok
  · exact p_part_498_ok
  · exact p_part_576_ok
  · exact p_part_601_ok
  · exact p_part_604_ok
  · exact p_part_644_ok
  · exact p_part_672_ok
  · exact p_part_685_ok

end Sweep
end KnotVolume
