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

def t8ShardMeta_35 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((6, 56, 0, 23), 6, 0),
  ((11, 41, 0, 52), 7, 0),
  ((14, 26, 0, 45), 5, 0),
  ((21, 25, 0, 48), 1, 0),
  ((21, 112, 64, 77), 101, 12),
  ((30, 44, 0, 58), 6, 0),
  ((31, 28, 0, 89), 5, 5),
  ((33, 10, 2, 66), 3, 0),
  ((34, 48, 32, 66), 3, 0),
  ((35, 44, 0, 89), 5, 5),
  ((37, 40, 0, 56), 0, 0),
  ((37, 40, 32, 82), 1, 0),
  ((37, 136, 128, 83), 0, 0),
  ((38, 69, 0, 87), 5, 5),
  ((39, 253, 0, 15), 140, 28),
  ((40, 223, 4, 75), 3, 0),
  ((41, 221, 0, 47), 0, 0),
  ((42, 223, 16, 74), 3, 0),
  ((43, 13, 4, 90), 63, 24),
  ((43, 44, 4, 90), 63, 24),
  ((43, 52, 16, 93), 94, 54),
  ((43, 73, 0, 86), 1, 1),
  ((45, 76, 0, 53), 6, 0),
  ((46, 21, 0, 88), 1, 1),
  ((46, 56, 0, 40), 1, 0),
  ((48, 144, 128, 84), 4, 0),
  ((52, 32, 0, 14), 161, 36),
  ((52, 64, 0, 14), 161, 36),
  ((53, 18, 2, 62), 0, 0),
  ((55, 9, 0, 56), 0, 0),
  ((57, 223, 8, 73), 0, 0),
  ((57, 253, 16, 71), 0, 0),
  ((57, 254, 32, 69), 13, 0),
  ((58, 123, 0, 59), 0, 0),
  ((61, 34, 34, 25), 7, 0),
  ((61, 40, 40, 27), 2, 0),
  ((61, 127, 16, 63), 0, 0),
  ((61, 130, 128, 64), 0, 0),
  ((61, 255, 1, 3), 471, 173)
]

def t8ShardEntries_35 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((6, 56, 0, 23), t8keys_p7, 6, 0),
  ((11, 41, 0, 52), t8keys_p1, 7, 0),
  ((14, 26, 0, 45), t8keys_p26, 5, 0),
  ((21, 25, 0, 48), t8keys_p53, 1, 0),
  ((21, 112, 64, 77), t8keys_p77, 101, 12),
  ((30, 44, 0, 58), t8keys_p39, 6, 0),
  ((31, 28, 0, 89), t8keys_p27, 5, 5),
  ((33, 10, 2, 66), t8keys_p108, 3, 0),
  ((34, 48, 32, 66), t8keys_p117, 3, 0),
  ((35, 44, 0, 89), t8keys_p167, 5, 5),
  ((37, 40, 0, 56), ([] : List ℕ), 0, 0),
  ((37, 40, 32, 82), t8keys_p193, 1, 0),
  ((37, 136, 128, 83), ([] : List ℕ), 0, 0),
  ((38, 69, 0, 87), t8keys_p205, 5, 5),
  ((39, 253, 0, 15), t8keys_p231, 140, 28),
  ((40, 223, 4, 75), t8keys_p251, 3, 0),
  ((41, 221, 0, 47), ([] : List ℕ), 0, 0),
  ((42, 223, 16, 74), t8keys_p228, 3, 0),
  ((43, 13, 4, 90), t8keys_p297, 63, 24),
  ((43, 44, 4, 90), t8keys_p316, 63, 24),
  ((43, 52, 16, 93), t8keys_p319, 94, 54),
  ((43, 73, 0, 86), t8keys_p324, 1, 1),
  ((45, 76, 0, 53), t8keys_p365, 6, 0),
  ((46, 21, 0, 88), t8keys_p299, 1, 1),
  ((46, 56, 0, 40), t8keys_p70, 1, 0),
  ((48, 144, 128, 84), t8keys_p443, 4, 0),
  ((52, 32, 0, 14), t8keys_p452, 161, 36),
  ((52, 64, 0, 14), t8keys_p459, 161, 36),
  ((53, 18, 2, 62), ([] : List ℕ), 0, 0),
  ((55, 9, 0, 56), ([] : List ℕ), 0, 0),
  ((57, 223, 8, 73), ([] : List ℕ), 0, 0),
  ((57, 253, 16, 71), ([] : List ℕ), 0, 0),
  ((57, 254, 32, 69), t8keys_p565, 13, 0),
  ((58, 123, 0, 59), ([] : List ℕ), 0, 0),
  ((61, 34, 34, 25), t8keys_p646, 7, 0),
  ((61, 40, 40, 27), t8keys_p650, 2, 0),
  ((61, 127, 16, 63), ([] : List ℕ), 0, 0),
  ((61, 130, 128, 64), ([] : List ℕ), 0, 0),
  ((61, 255, 1, 3), t8keys_p695, 471, 173)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_7_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_6 (bitsOf8 56) (survivorCellGroups8.getD 23 []) t8keys_p7 [.cells 0 3] = true := by
  decide +kernel

private theorem p_7_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_6 (bitsOf8 56) t8keys_p7 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_7_ok :
    PartRawOK (6, 56, 0, 23) t8keys_p7 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_6 t8_trees_ok.nerve_6
    (by decide +kernel)
    t8keys_shard1_ok.v_p7 t8keys_shard1_ok.l_p7 (by decide +kernel)
    (by decide +kernel) p_7_pb0
    (by rw [t8keys_shard1_ok.l_p7]; decide +kernel) p_7_cb0

private theorem p_11_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 41) (survivorCellGroups8.getD 52 []) t8keys_p1 [.cells 0 4] = true := by
  decide +kernel

private theorem p_11_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 41) t8keys_p1 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_11_ok :
    PartRawOK (11, 41, 0, 52) t8keys_p1 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard4_ok.v_p1 t8keys_shard4_ok.l_p1 (by decide +kernel)
    (by decide +kernel) p_11_pb0
    (by rw [t8keys_shard4_ok.l_p1]; decide +kernel) p_11_cb0

private theorem p_26_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 26) (survivorCellGroups8.getD 45 []) t8keys_p26 [.cells 0 3] = true := by
  decide +kernel

private theorem p_26_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 26) t8keys_p26 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_26_ok :
    PartRawOK (14, 26, 0, 45) t8keys_p26 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard3_ok.v_p26 t8keys_shard3_ok.l_p26 (by decide +kernel)
    (by decide +kernel) p_26_pb0
    (by rw [t8keys_shard3_ok.l_p26]; decide +kernel) p_26_cb0

private theorem p_53_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 25) (survivorCellGroups8.getD 48 []) t8keys_p53 [.cells 0 2] = true := by
  decide +kernel

private theorem p_53_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 25) t8keys_p53 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_53_ok :
    PartRawOK (21, 25, 0, 48) t8keys_p53 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p53 t8keys_shard7_ok.l_p53 (by decide +kernel)
    (by decide +kernel) p_53_pb0
    (by rw [t8keys_shard7_ok.l_p53]; decide +kernel) p_53_cb0

private theorem p_77_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 64) t8Trees_21 (bitsOf8 112) (survivorCellGroups8.getD 77 []) t8keys_p77 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_77_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 112) t8keys_p77 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_77_ok :
    PartRawOK (21, 112, 64, 77) t8keys_p77 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard5_ok.v_p77 t8keys_shard5_ok.l_p77 (by decide +kernel)
    (by decide +kernel) p_77_pb0
    (by rw [t8keys_shard5_ok.l_p77]; decide +kernel) p_77_cb0

private theorem p_87_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 44) (survivorCellGroups8.getD 58 []) t8keys_p39 [.cells 0 3] = true := by
  decide +kernel

private theorem p_87_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 44) t8keys_p39 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_87_ok :
    PartRawOK (30, 44, 0, 58) t8keys_p39 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard1_ok.v_p39 t8keys_shard1_ok.l_p39 (by decide +kernel)
    (by decide +kernel) p_87_pb0
    (by rw [t8keys_shard1_ok.l_p39]; decide +kernel) p_87_cb0

private theorem p_93_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 28) (survivorCellGroups8.getD 89 []) t8keys_p27 [.cells 0 3] = true := by
  decide +kernel

private theorem p_93_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 28) t8keys_p27 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_93_ok :
    PartRawOK (31, 28, 0, 89) t8keys_p27 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard5_ok.v_p27 t8keys_shard5_ok.l_p27 (by decide +kernel)
    (by decide +kernel) p_93_pb0
    (by rw [t8keys_shard5_ok.l_p27]; decide +kernel) p_93_cb0

private theorem p_108_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_33 (bitsOf8 10) (survivorCellGroups8.getD 66 []) t8keys_p108 [.cells 0 8] = true := by
  decide +kernel

private theorem p_108_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 10) t8keys_p108 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_108_ok :
    PartRawOK (33, 10, 2, 66) t8keys_p108 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard3_ok.v_p108 t8keys_shard3_ok.l_p108 (by decide +kernel)
    (by decide +kernel) p_108_pb0
    (by rw [t8keys_shard3_ok.l_p108]; decide +kernel) p_108_cb0

private theorem p_145_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_34 (bitsOf8 48) (survivorCellGroups8.getD 66 []) t8keys_p117 [.cells 0 8] = true := by
  decide +kernel

private theorem p_145_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 48) t8keys_p117 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_145_ok :
    PartRawOK (34, 48, 32, 66) t8keys_p117 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard6_ok.v_p117 t8keys_shard6_ok.l_p117 (by decide +kernel)
    (by decide +kernel) p_145_pb0
    (by rw [t8keys_shard6_ok.l_p117]; decide +kernel) p_145_cb0

private theorem p_167_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 44) (survivorCellGroups8.getD 89 []) t8keys_p167 [.cells 0 3] = true := by
  decide +kernel

private theorem p_167_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 44) t8keys_p167 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_167_ok :
    PartRawOK (35, 44, 0, 89) t8keys_p167 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard5_ok.v_p167 t8keys_shard5_ok.l_p167 (by decide +kernel)
    (by decide +kernel) p_167_pb0
    (by rw [t8keys_shard5_ok.l_p167]; decide +kernel) p_167_cb0

private theorem p_192_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 40) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_192_ok :
    PartRawOK (37, 40, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_192_pb0
    rfl rfl

private theorem p_193_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 32) t8Trees_37 (bitsOf8 40) (survivorCellGroups8.getD 82 []) t8keys_p193 [.cells 0 8] = true := by
  decide +kernel

private theorem p_193_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 40) t8keys_p193 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_193_ok :
    PartRawOK (37, 40, 32, 82) t8keys_p193 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard1_ok.v_p193 t8keys_shard1_ok.l_p193 (by decide +kernel)
    (by decide +kernel) p_193_pb0
    (by rw [t8keys_shard1_ok.l_p193]; decide +kernel) p_193_cb0

private theorem p_199_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 128) t8Trees_37 (bitsOf8 136) (survivorCellGroups8.getD 83 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_199_ok :
    PartRawOK (37, 136, 128, 83) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_199_pb0
    rfl rfl

private theorem p_205_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 69) (survivorCellGroups8.getD 87 []) t8keys_p205 [.cells 0 2] = true := by
  decide +kernel

private theorem p_205_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 69) t8keys_p205 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_205_ok :
    PartRawOK (38, 69, 0, 87) t8keys_p205 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard2_ok.v_p205 t8keys_shard2_ok.l_p205 (by decide +kernel)
    (by decide +kernel) p_205_pb0
    (by rw [t8keys_shard2_ok.l_p205]; decide +kernel) p_205_cb0

private theorem p_231_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 253) (survivorCellGroups8.getD 15 []) t8keys_p231 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_231_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_39 (bitsOf8 253) t8keys_p231 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_231_ok :
    PartRawOK (39, 253, 0, 15) t8keys_p231 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard6_ok.v_p231 t8keys_shard6_ok.l_p231 (by decide +kernel)
    (by decide +kernel) p_231_pb0
    (by rw [t8keys_shard6_ok.l_p231]; decide +kernel) p_231_cb0

private theorem p_251_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_40 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p251 [.cells 0 8] = true := by
  decide +kernel

private theorem p_251_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 223) t8keys_p251 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_251_ok :
    PartRawOK (40, 223, 4, 75) t8keys_p251 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard2_ok.v_p251 t8keys_shard2_ok.l_p251 (by decide +kernel)
    (by decide +kernel) p_251_pb0
    (by rw [t8keys_shard2_ok.l_p251]; decide +kernel) p_251_cb0

private theorem p_265_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 221) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_265_ok :
    PartRawOK (41, 221, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_265_pb0
    rfl rfl

private theorem p_289_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_42 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p228 [.cells 0 8] = true := by
  decide +kernel

private theorem p_289_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 223) t8keys_p228 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_289_ok :
    PartRawOK (42, 223, 16, 74) t8keys_p228 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard2_ok.v_p228 t8keys_shard2_ok.l_p228 (by decide +kernel)
    (by decide +kernel) p_289_pb0
    (by rw [t8keys_shard2_ok.l_p228]; decide +kernel) p_289_cb0

private theorem p_297_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_43 (bitsOf8 13) (survivorCellGroups8.getD 90 []) t8keys_p297 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_297_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 13) t8keys_p297 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_297_ok :
    PartRawOK (43, 13, 4, 90) t8keys_p297 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard7_ok.v_p297 t8keys_shard7_ok.l_p297 (by decide +kernel)
    (by decide +kernel) p_297_pb0
    (by rw [t8keys_shard7_ok.l_p297]; decide +kernel) p_297_cb0

private theorem p_316_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_43 (bitsOf8 44) (survivorCellGroups8.getD 90 []) t8keys_p316 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_316_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 44) t8keys_p316 [(0, 63)] = true := by
  decide +kernel

private theorem p_part_316_ok :
    PartRawOK (43, 44, 4, 90) t8keys_p316 63 24 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 63)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p316 t8keys_shard4_ok.l_p316 (by decide +kernel)
    (by decide +kernel) p_316_pb0
    (by rw [t8keys_shard4_ok.l_p316]; decide +kernel) p_316_cb0

private theorem p_319_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_43 (bitsOf8 52) (survivorCellGroups8.getD 93 []) t8keys_p319 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_319_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 52) t8keys_p319 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_319_ok :
    PartRawOK (43, 52, 16, 93) t8keys_p319 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard6_ok.v_p319 t8keys_shard6_ok.l_p319 (by decide +kernel)
    (by decide +kernel) p_319_pb0
    (by rw [t8keys_shard6_ok.l_p319]; decide +kernel) p_319_cb0

private theorem p_324_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 73) (survivorCellGroups8.getD 86 []) t8keys_p324 [.cells 0 1] = true := by
  decide +kernel

private theorem p_324_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 73) t8keys_p324 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_324_ok :
    PartRawOK (43, 73, 0, 86) t8keys_p324 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard6_ok.v_p324 t8keys_shard6_ok.l_p324 (by decide +kernel)
    (by decide +kernel) p_324_pb0
    (by rw [t8keys_shard6_ok.l_p324]; decide +kernel) p_324_cb0

private theorem p_365_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 76) (survivorCellGroups8.getD 53 []) t8keys_p365 [.cells 0 4] = true := by
  decide +kernel

private theorem p_365_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 76) t8keys_p365 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_365_ok :
    PartRawOK (45, 76, 0, 53) t8keys_p365 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard2_ok.v_p365 t8keys_shard2_ok.l_p365 (by decide +kernel)
    (by decide +kernel) p_365_pb0
    (by rw [t8keys_shard2_ok.l_p365]; decide +kernel) p_365_cb0

private theorem p_374_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 21) (survivorCellGroups8.getD 88 []) t8keys_p299 [.cells 0 2] = true := by
  decide +kernel

private theorem p_374_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 21) t8keys_p299 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_374_ok :
    PartRawOK (46, 21, 0, 88) t8keys_p299 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p299 t8keys_shard7_ok.l_p299 (by decide +kernel)
    (by decide +kernel) p_374_pb0
    (by rw [t8keys_shard7_ok.l_p299]; decide +kernel) p_374_cb0

private theorem p_395_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 56) (survivorCellGroups8.getD 40 []) t8keys_p70 [.cells 0 1] = true := by
  decide +kernel

private theorem p_395_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 56) t8keys_p70 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_395_ok :
    PartRawOK (46, 56, 0, 40) t8keys_p70 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p70 t8keys_shard3_ok.l_p70 (by decide +kernel)
    (by decide +kernel) p_395_pb0
    (by rw [t8keys_shard3_ok.l_p70]; decide +kernel) p_395_cb0

private theorem p_443_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 128) t8Trees_48 (bitsOf8 144) (survivorCellGroups8.getD 84 []) t8keys_p443 [.cells 0 8] = true := by
  decide +kernel

private theorem p_443_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 144) t8keys_p443 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_443_ok :
    PartRawOK (48, 144, 128, 84) t8keys_p443 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard6_ok.v_p443 t8keys_shard6_ok.l_p443 (by decide +kernel)
    (by decide +kernel) p_443_pb0
    (by rw [t8keys_shard6_ok.l_p443]; decide +kernel) p_443_cb0

private theorem p_452_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 32) (survivorCellGroups8.getD 14 []) t8keys_p452 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] = true := by
  decide +kernel

private theorem p_452_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 32) (survivorCellGroups8.getD 14 []) t8keys_p452 [.cells 12 4] = true := by
  decide +kernel

private theorem p_452_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 32) t8keys_p452 [(0, 161)] = true := by
  decide +kernel

private theorem p_part_452_ok :
    PartRawOK (52, 32, 0, 14) t8keys_p452 161 36 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4]) (cchunks := [(0, 161)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard6_ok.v_p452 t8keys_shard6_ok.l_p452 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4] : List PlaceChunk) = [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] ++ [.cells 12 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_452_pb0, p_452_pb1, Bool.and_self])
    (by rw [t8keys_shard6_ok.l_p452]; decide +kernel) p_452_cb0

private theorem p_459_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 64) (survivorCellGroups8.getD 14 []) t8keys_p459 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] = true := by
  decide +kernel

private theorem p_459_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 64) (survivorCellGroups8.getD 14 []) t8keys_p459 [.cells 12 4] = true := by
  decide +kernel

private theorem p_459_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 64) t8keys_p459 [(0, 161)] = true := by
  decide +kernel

private theorem p_part_459_ok :
    PartRawOK (52, 64, 0, 14) t8keys_p459 161 36 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4]) (cchunks := [(0, 161)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard0_ok.v_p459 t8keys_shard0_ok.l_p459 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4] : List PlaceChunk) = [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] ++ [.cells 12 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_459_pb0, p_459_pb1, Bool.and_self])
    (by rw [t8keys_shard0_ok.l_p459]; decide +kernel) p_459_cb0

private theorem p_473_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_53 (bitsOf8 18) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_473_ok :
    PartRawOK (53, 18, 2, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_473_pb0
    rfl rfl

private theorem p_485_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 9) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_485_ok :
    PartRawOK (55, 9, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_485_pb0
    rfl rfl

private theorem p_535_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 223) (survivorCellGroups8.getD 73 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_535_ok :
    PartRawOK (57, 223, 8, 73) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_535_pb0
    rfl rfl

private theorem p_559_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 253) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_559_ok :
    PartRawOK (57, 253, 16, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_559_pb0
    rfl rfl

private theorem p_565_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 69 []) t8keys_p565 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_565_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p565 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_565_ok :
    PartRawOK (57, 254, 32, 69) t8keys_p565 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard7_ok.v_p565 t8keys_shard7_ok.l_p565 (by decide +kernel)
    (by decide +kernel) p_565_pb0
    (by rw [t8keys_shard7_ok.l_p565]; decide +kernel) p_565_cb0

private theorem p_600_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 123) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_600_ok :
    PartRawOK (58, 123, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_600_pb0
    rfl rfl

private theorem p_646_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 34) t8Trees_61 (bitsOf8 34) (survivorCellGroups8.getD 25 []) t8keys_p646 [.cells 0 7] = true := by
  decide +kernel

private theorem p_646_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 34) t8keys_p646 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_646_ok :
    PartRawOK (61, 34, 34, 25) t8keys_p646 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard6_ok.v_p646 t8keys_shard6_ok.l_p646 (by decide +kernel)
    (by decide +kernel) p_646_pb0
    (by rw [t8keys_shard6_ok.l_p646]; decide +kernel) p_646_cb0

private theorem p_650_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 40) t8Trees_61 (bitsOf8 40) (survivorCellGroups8.getD 27 []) t8keys_p650 [.cells 0 4] = true := by
  decide +kernel

private theorem p_650_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 40) t8keys_p650 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_650_ok :
    PartRawOK (61, 40, 40, 27) t8keys_p650 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p650 t8keys_shard7_ok.l_p650 (by decide +kernel)
    (by decide +kernel) p_650_pb0
    (by rw [t8keys_shard7_ok.l_p650]; decide +kernel) p_650_cb0

private theorem p_668_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_61 (bitsOf8 127) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_668_ok :
    PartRawOK (61, 127, 16, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_668_pb0
    rfl rfl

private theorem p_673_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_61 (bitsOf8 130) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_673_ok :
    PartRawOK (61, 130, 128, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_673_pb0
    rfl rfl

private theorem p_695_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 3 []) t8keys_p695 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_695_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p695 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_695_ok :
    PartRawOK (61, 255, 1, 3) t8keys_p695 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p695 t8keys_shard4_ok.l_p695 (by decide +kernel)
    (by decide +kernel) p_695_pb0
    (by rw [t8keys_shard4_ok.l_p695]; decide +kernel) p_695_cb0

theorem t8_shard_35_ok :
    ∀ e ∈ t8ShardEntries_35, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_35, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_7_ok
  · exact p_part_11_ok
  · exact p_part_26_ok
  · exact p_part_53_ok
  · exact p_part_77_ok
  · exact p_part_87_ok
  · exact p_part_93_ok
  · exact p_part_108_ok
  · exact p_part_145_ok
  · exact p_part_167_ok
  · exact p_part_192_ok
  · exact p_part_193_ok
  · exact p_part_199_ok
  · exact p_part_205_ok
  · exact p_part_231_ok
  · exact p_part_251_ok
  · exact p_part_265_ok
  · exact p_part_289_ok
  · exact p_part_297_ok
  · exact p_part_316_ok
  · exact p_part_319_ok
  · exact p_part_324_ok
  · exact p_part_365_ok
  · exact p_part_374_ok
  · exact p_part_395_ok
  · exact p_part_443_ok
  · exact p_part_452_ok
  · exact p_part_459_ok
  · exact p_part_473_ok
  · exact p_part_485_ok
  · exact p_part_535_ok
  · exact p_part_559_ok
  · exact p_part_565_ok
  · exact p_part_600_ok
  · exact p_part_646_ok
  · exact p_part_650_ok
  · exact p_part_668_ok
  · exact p_part_673_ok
  · exact p_part_695_ok

end Sweep
end KnotVolume
