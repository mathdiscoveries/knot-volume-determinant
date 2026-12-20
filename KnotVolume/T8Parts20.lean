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

def t8ShardMeta_20 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((6, 52, 0, 23), 6, 0),
  ((13, 37, 0, 45), 5, 0),
  ((21, 49, 1, 35), 40, 0),
  ((21, 50, 2, 77), 101, 12),
  ((30, 41, 0, 58), 6, 0),
  ((31, 19, 0, 89), 5, 5),
  ((34, 24, 16, 34), 0, 0),
  ((34, 136, 128, 67), 0, 0),
  ((34, 253, 0, 15), 140, 28),
  ((35, 19, 0, 89), 5, 5),
  ((37, 36, 32, 82), 1, 0),
  ((37, 132, 128, 83), 0, 0),
  ((38, 50, 0, 87), 5, 5),
  ((40, 223, 2, 75), 3, 0),
  ((41, 187, 0, 47), 0, 0),
  ((42, 223, 4, 75), 3, 0),
  ((43, 21, 16, 93), 94, 54),
  ((43, 52, 0, 86), 1, 1),
  ((45, 74, 0, 53), 6, 0),
  ((46, 11, 0, 88), 1, 1),
  ((46, 25, 0, 40), 1, 0),
  ((46, 52, 4, 94), 105, 62),
  ((48, 72, 0, 59), 0, 0),
  ((48, 136, 128, 84), 4, 0),
  ((52, 160, 0, 37), 0, 0),
  ((53, 33, 32, 62), 0, 0),
  ((55, 17, 1, 36), 0, 0),
  ((57, 1, 0, 8), 18, 0),
  ((57, 127, 1, 71), 0, 0),
  ((57, 254, 4, 68), 14, 0),
  ((61, 6, 6, 27), 2, 0),
  ((61, 72, 72, 27), 2, 0),
  ((61, 127, 0, 13), 57, 12),
  ((61, 239, 1, 64), 0, 0),
  ((61, 251, 8, 63), 0, 0),
  ((61, 254, 0, 10), 9, 0),
  ((61, 255, 4, 2), 1747, 798),
  ((61, 255, 132, 25), 7, 0)
]

def t8ShardEntries_20 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((6, 52, 0, 23), t8keys_p6, 6, 0),
  ((13, 37, 0, 45), t8keys_p23, 5, 0),
  ((21, 49, 1, 35), t8keys_p63, 40, 0),
  ((21, 50, 2, 77), t8keys_p67, 101, 12),
  ((30, 41, 0, 58), t8keys_p86, 6, 0),
  ((31, 19, 0, 89), t8keys_p20, 5, 5),
  ((34, 24, 16, 34), ([] : List ℕ), 0, 0),
  ((34, 136, 128, 67), ([] : List ℕ), 0, 0),
  ((34, 253, 0, 15), t8keys_p129, 140, 28),
  ((35, 19, 0, 89), t8keys_p20, 5, 5),
  ((37, 36, 32, 82), t8keys_p191, 1, 0),
  ((37, 132, 128, 83), ([] : List ℕ), 0, 0),
  ((38, 50, 0, 87), t8keys_p24, 5, 5),
  ((40, 223, 2, 75), t8keys_p250, 3, 0),
  ((41, 187, 0, 47), ([] : List ℕ), 0, 0),
  ((42, 223, 4, 75), t8keys_p251, 3, 0),
  ((43, 21, 16, 93), t8keys_p300, 94, 54),
  ((43, 52, 0, 86), t8keys_p318, 1, 1),
  ((45, 74, 0, 53), t8keys_p364, 6, 0),
  ((46, 11, 0, 88), t8keys_p294, 1, 1),
  ((46, 25, 0, 40), t8keys_p53, 1, 0),
  ((46, 52, 4, 94), t8keys_p394, 105, 62),
  ((48, 72, 0, 59), ([] : List ℕ), 0, 0),
  ((48, 136, 128, 84), t8keys_p441, 4, 0),
  ((52, 160, 0, 37), ([] : List ℕ), 0, 0),
  ((53, 33, 32, 62), ([] : List ℕ), 0, 0),
  ((55, 17, 1, 36), ([] : List ℕ), 0, 0),
  ((57, 1, 0, 8), t8keys_p522, 18, 0),
  ((57, 127, 1, 71), ([] : List ℕ), 0, 0),
  ((57, 254, 4, 68), t8keys_p563, 14, 0),
  ((61, 6, 6, 27), t8keys_p634, 2, 0),
  ((61, 72, 72, 27), t8keys_p658, 2, 0),
  ((61, 127, 0, 13), t8keys_p664, 57, 12),
  ((61, 239, 1, 64), ([] : List ℕ), 0, 0),
  ((61, 251, 8, 63), ([] : List ℕ), 0, 0),
  ((61, 254, 0, 10), t8keys_p693, 9, 0),
  ((61, 255, 4, 2), t8keys_p697, 1747, 798),
  ((61, 255, 132, 25), t8keys_p710, 7, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_6_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_6 (bitsOf8 52) (survivorCellGroups8.getD 23 []) t8keys_p6 [.cells 0 3] = true := by
  decide +kernel

private theorem p_6_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_6 (bitsOf8 52) t8keys_p6 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_6_ok :
    PartRawOK (6, 52, 0, 23) t8keys_p6 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_6 t8_trees_ok.nerve_6
    (by decide +kernel)
    t8keys_shard7_ok.v_p6 t8keys_shard7_ok.l_p6 (by decide +kernel)
    (by decide +kernel) p_6_pb0
    (by rw [t8keys_shard7_ok.l_p6]; decide +kernel) p_6_cb0

private theorem p_23_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_13 (bitsOf8 37) (survivorCellGroups8.getD 45 []) t8keys_p23 [.cells 0 3] = true := by
  decide +kernel

private theorem p_23_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_13 (bitsOf8 37) t8keys_p23 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_23_ok :
    PartRawOK (13, 37, 0, 45) t8keys_p23 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_13 t8_trees_ok.nerve_13
    (by decide +kernel)
    t8keys_shard6_ok.v_p23 t8keys_shard6_ok.l_p23 (by decide +kernel)
    (by decide +kernel) p_23_pb0
    (by rw [t8keys_shard6_ok.l_p23]; decide +kernel) p_23_cb0

private theorem p_63_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_21 (bitsOf8 49) (survivorCellGroups8.getD 35 []) t8keys_p63 [.cells 0 7, .cells 7 5] = true := by
  decide +kernel

private theorem p_63_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 49) t8keys_p63 [(0, 40)] = true := by
  decide +kernel

private theorem p_part_63_ok :
    PartRawOK (21, 49, 1, 35) t8keys_p63 40 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 5]) (cchunks := [(0, 40)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard7_ok.v_p63 t8keys_shard7_ok.l_p63 (by decide +kernel)
    (by decide +kernel) p_63_pb0
    (by rw [t8keys_shard7_ok.l_p63]; decide +kernel) p_63_cb0

private theorem p_67_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_21 (bitsOf8 50) (survivorCellGroups8.getD 77 []) t8keys_p67 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_67_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 50) t8keys_p67 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_67_ok :
    PartRawOK (21, 50, 2, 77) t8keys_p67 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard3_ok.v_p67 t8keys_shard3_ok.l_p67 (by decide +kernel)
    (by decide +kernel) p_67_pb0
    (by rw [t8keys_shard3_ok.l_p67]; decide +kernel) p_67_cb0

private theorem p_86_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 41) (survivorCellGroups8.getD 58 []) t8keys_p86 [.cells 0 3] = true := by
  decide +kernel

private theorem p_86_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 41) t8keys_p86 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_86_ok :
    PartRawOK (30, 41, 0, 58) t8keys_p86 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard0_ok.v_p86 t8keys_shard0_ok.l_p86 (by decide +kernel)
    (by decide +kernel) p_86_pb0
    (by rw [t8keys_shard0_ok.l_p86]; decide +kernel) p_86_cb0

private theorem p_90_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 19) (survivorCellGroups8.getD 89 []) t8keys_p20 [.cells 0 3] = true := by
  decide +kernel

private theorem p_90_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 19) t8keys_p20 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_90_ok :
    PartRawOK (31, 19, 0, 89) t8keys_p20 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard0_ok.v_p20 t8keys_shard0_ok.l_p20 (by decide +kernel)
    (by decide +kernel) p_90_pb0
    (by rw [t8keys_shard0_ok.l_p20]; decide +kernel) p_90_cb0

private theorem p_141_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_34 (bitsOf8 24) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_141_ok :
    PartRawOK (34, 24, 16, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_141_pb0
    rfl rfl

private theorem p_146_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_34 (bitsOf8 136) (survivorCellGroups8.getD 67 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_146_ok :
    PartRawOK (34, 136, 128, 67) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_146_pb0
    rfl rfl

private theorem p_157_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 253) (survivorCellGroups8.getD 15 []) t8keys_p129 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_157_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 253) t8keys_p129 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_157_ok :
    PartRawOK (34, 253, 0, 15) t8keys_p129 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard3_ok.v_p129 t8keys_shard3_ok.l_p129 (by decide +kernel)
    (by decide +kernel) p_157_pb0
    (by rw [t8keys_shard3_ok.l_p129]; decide +kernel) p_157_cb0

private theorem p_164_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 19) (survivorCellGroups8.getD 89 []) t8keys_p20 [.cells 0 3] = true := by
  decide +kernel

private theorem p_164_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 19) t8keys_p20 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_164_ok :
    PartRawOK (35, 19, 0, 89) t8keys_p20 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard0_ok.v_p20 t8keys_shard0_ok.l_p20 (by decide +kernel)
    (by decide +kernel) p_164_pb0
    (by rw [t8keys_shard0_ok.l_p20]; decide +kernel) p_164_cb0

private theorem p_191_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 32) t8Trees_37 (bitsOf8 36) (survivorCellGroups8.getD 82 []) t8keys_p191 [.cells 0 8] = true := by
  decide +kernel

private theorem p_191_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 36) t8keys_p191 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_191_ok :
    PartRawOK (37, 36, 32, 82) t8keys_p191 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard0_ok.v_p191 t8keys_shard0_ok.l_p191 (by decide +kernel)
    (by decide +kernel) p_191_pb0
    (by rw [t8keys_shard0_ok.l_p191]; decide +kernel) p_191_cb0

private theorem p_198_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 128) t8Trees_37 (bitsOf8 132) (survivorCellGroups8.getD 83 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_198_ok :
    PartRawOK (37, 132, 128, 83) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_198_pb0
    rfl rfl

private theorem p_202_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 50) (survivorCellGroups8.getD 87 []) t8keys_p24 [.cells 0 2] = true := by
  decide +kernel

private theorem p_202_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 50) t8keys_p24 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_202_ok :
    PartRawOK (38, 50, 0, 87) t8keys_p24 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard7_ok.v_p24 t8keys_shard7_ok.l_p24 (by decide +kernel)
    (by decide +kernel) p_202_pb0
    (by rw [t8keys_shard7_ok.l_p24]; decide +kernel) p_202_cb0

private theorem p_250_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 2) t8Trees_40 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p250 [.cells 0 8] = true := by
  decide +kernel

private theorem p_250_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 223) t8keys_p250 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_250_ok :
    PartRawOK (40, 223, 2, 75) t8keys_p250 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard1_ok.v_p250 t8keys_shard1_ok.l_p250 (by decide +kernel)
    (by decide +kernel) p_250_pb0
    (by rw [t8keys_shard1_ok.l_p250]; decide +kernel) p_250_cb0

private theorem p_255_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 187) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_255_ok :
    PartRawOK (41, 187, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_255_pb0
    rfl rfl

private theorem p_288_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_42 (bitsOf8 223) (survivorCellGroups8.getD 75 []) t8keys_p251 [.cells 0 8] = true := by
  decide +kernel

private theorem p_288_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_42 (bitsOf8 223) t8keys_p251 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_288_ok :
    PartRawOK (42, 223, 4, 75) t8keys_p251 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    t8keys_shard2_ok.v_p251 t8keys_shard2_ok.l_p251 (by decide +kernel)
    (by decide +kernel) p_288_pb0
    (by rw [t8keys_shard2_ok.l_p251]; decide +kernel) p_288_cb0

private theorem p_300_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_43 (bitsOf8 21) (survivorCellGroups8.getD 93 []) t8keys_p300 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_300_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 21) t8keys_p300 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_300_ok :
    PartRawOK (43, 21, 16, 93) t8keys_p300 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p300 t8keys_shard2_ok.l_p300 (by decide +kernel)
    (by decide +kernel) p_300_pb0
    (by rw [t8keys_shard2_ok.l_p300]; decide +kernel) p_300_cb0

private theorem p_318_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 52) (survivorCellGroups8.getD 86 []) t8keys_p318 [.cells 0 1] = true := by
  decide +kernel

private theorem p_318_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 52) t8keys_p318 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_318_ok :
    PartRawOK (43, 52, 0, 86) t8keys_p318 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p318 t8keys_shard4_ok.l_p318 (by decide +kernel)
    (by decide +kernel) p_318_pb0
    (by rw [t8keys_shard4_ok.l_p318]; decide +kernel) p_318_cb0

private theorem p_364_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 74) (survivorCellGroups8.getD 53 []) t8keys_p364 [.cells 0 4] = true := by
  decide +kernel

private theorem p_364_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 74) t8keys_p364 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_364_ok :
    PartRawOK (45, 74, 0, 53) t8keys_p364 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard0_ok.v_p364 t8keys_shard0_ok.l_p364 (by decide +kernel)
    (by decide +kernel) p_364_pb0
    (by rw [t8keys_shard0_ok.l_p364]; decide +kernel) p_364_cb0

private theorem p_367_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 11) (survivorCellGroups8.getD 88 []) t8keys_p294 [.cells 0 2] = true := by
  decide +kernel

private theorem p_367_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 11) t8keys_p294 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_367_ok :
    PartRawOK (46, 11, 0, 88) t8keys_p294 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p294 t8keys_shard5_ok.l_p294 (by decide +kernel)
    (by decide +kernel) p_367_pb0
    (by rw [t8keys_shard5_ok.l_p294]; decide +kernel) p_367_cb0

private theorem p_376_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 25) (survivorCellGroups8.getD 40 []) t8keys_p53 [.cells 0 1] = true := by
  decide +kernel

private theorem p_376_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 25) t8keys_p53 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_376_ok :
    PartRawOK (46, 25, 0, 40) t8keys_p53 1 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p53 t8keys_shard7_ok.l_p53 (by decide +kernel)
    (by decide +kernel) p_376_pb0
    (by rw [t8keys_shard7_ok.l_p53]; decide +kernel) p_376_cb0

private theorem p_394_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_46 (bitsOf8 52) (survivorCellGroups8.getD 94 []) t8keys_p394 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_394_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 52) t8keys_p394 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_394_ok :
    PartRawOK (46, 52, 4, 94) t8keys_p394 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard5_ok.v_p394 t8keys_shard5_ok.l_p394 (by decide +kernel)
    (by decide +kernel) p_394_pb0
    (by rw [t8keys_shard5_ok.l_p394]; decide +kernel) p_394_cb0

private theorem p_436_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 72) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_436_ok :
    PartRawOK (48, 72, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_436_pb0
    rfl rfl

private theorem p_441_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 128) t8Trees_48 (bitsOf8 136) (survivorCellGroups8.getD 84 []) t8keys_p441 [.cells 0 8] = true := by
  decide +kernel

private theorem p_441_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 136) t8keys_p441 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_441_ok :
    PartRawOK (48, 136, 128, 84) t8keys_p441 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard5_ok.v_p441 t8keys_shard5_ok.l_p441 (by decide +kernel)
    (by decide +kernel) p_441_pb0
    (by rw [t8keys_shard5_ok.l_p441]; decide +kernel) p_441_cb0

private theorem p_466_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 160) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_466_ok :
    PartRawOK (52, 160, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_466_pb0
    rfl rfl

private theorem p_474_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_53 (bitsOf8 33) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_474_ok :
    PartRawOK (53, 33, 32, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_474_pb0
    rfl rfl

private theorem p_488_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 1) t8Trees_55 (bitsOf8 17) (survivorCellGroups8.getD 36 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_488_ok :
    PartRawOK (55, 17, 1, 36) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_488_pb0
    rfl rfl

private theorem p_522_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 1) (survivorCellGroups8.getD 8 []) t8keys_p522 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_522_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_57 (bitsOf8 1) t8keys_p522 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_522_ok :
    PartRawOK (57, 1, 0, 8) t8keys_p522 18 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard7_ok.v_p522 t8keys_shard7_ok.l_p522 (by decide +kernel)
    (by decide +kernel) p_522_pb0
    (by rw [t8keys_shard7_ok.l_p522]; decide +kernel) p_522_cb0

private theorem p_525_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 127) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_525_ok :
    PartRawOK (57, 127, 1, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_525_pb0
    rfl rfl

private theorem p_563_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 68 []) t8keys_p563 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_563_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p563 [(0, 14)] = true := by
  decide +kernel

private theorem p_part_563_ok :
    PartRawOK (57, 254, 4, 68) t8keys_p563 14 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 14)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard7_ok.v_p563 t8keys_shard7_ok.l_p563 (by decide +kernel)
    (by decide +kernel) p_563_pb0
    (by rw [t8keys_shard7_ok.l_p563]; decide +kernel) p_563_cb0

private theorem p_634_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 6) t8Trees_61 (bitsOf8 6) (survivorCellGroups8.getD 27 []) t8keys_p634 [.cells 0 4] = true := by
  decide +kernel

private theorem p_634_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 6) t8keys_p634 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_634_ok :
    PartRawOK (61, 6, 6, 27) t8keys_p634 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p634 t8keys_shard4_ok.l_p634 (by decide +kernel)
    (by decide +kernel) p_634_pb0
    (by rw [t8keys_shard4_ok.l_p634]; decide +kernel) p_634_cb0

private theorem p_658_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 72) t8Trees_61 (bitsOf8 72) (survivorCellGroups8.getD 27 []) t8keys_p658 [.cells 0 4] = true := by
  decide +kernel

private theorem p_658_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 72) t8keys_p658 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_658_ok :
    PartRawOK (61, 72, 72, 27) t8keys_p658 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p658 t8keys_shard1_ok.l_p658 (by decide +kernel)
    (by decide +kernel) p_658_pb0
    (by rw [t8keys_shard1_ok.l_p658]; decide +kernel) p_658_cb0

private theorem p_664_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 127) (survivorCellGroups8.getD 13 []) t8keys_p664 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_664_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 127) t8keys_p664 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_664_ok :
    PartRawOK (61, 127, 0, 13) t8keys_p664 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard3_ok.v_p664 t8keys_shard3_ok.l_p664 (by decide +kernel)
    (by decide +kernel) p_664_pb0
    (by rw [t8keys_shard3_ok.l_p664]; decide +kernel) p_664_cb0

private theorem p_678_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 239) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_678_ok :
    PartRawOK (61, 239, 1, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_678_pb0
    rfl rfl

private theorem p_689_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 251) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_689_ok :
    PartRawOK (61, 251, 8, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_689_pb0
    rfl rfl

private theorem p_693_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 13) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 254) (survivorCellGroups8.getD 10 []) t8keys_p693 [.cells 0 7] = true := by
  decide +kernel

private theorem p_693_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 13) bcbFloor8 t8Trees_61 (bitsOf8 254) t8keys_p693 [(0, 9)] = true := by
  decide +kernel

private theorem p_part_693_ok :
    PartRawOK (61, 254, 0, 10) t8keys_p693 9 0 :=
  partRawOK_of_chunks (D := 13) (pchunks := [.cells 0 7]) (cchunks := [(0, 9)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p693 t8keys_shard2_ok.l_p693 (by decide +kernel)
    (by decide +kernel) p_693_pb0
    (by rw [t8keys_shard2_ok.l_p693]; decide +kernel) p_693_cb0

private theorem p_697_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p697 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_697_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p697 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_697_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p697 [(0, 529), (529, 557), (1086, 300), (1386, 265)] = true := by
  decide +kernel

private theorem p_697_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p697 [(1651, 96)] = true := by
  decide +kernel

private theorem p_part_697_ok :
    PartRawOK (61, 255, 4, 2) t8keys_p697 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 529), (529, 557), (1086, 300), (1386, 265), (1651, 96)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p697 t8keys_shard4_ok.l_p697 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_697_pb0, p_697_pb1, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p697]; decide +kernel) (by
    have hsp : ([(0, 529), (529, 557), (1086, 300), (1386, 265), (1651, 96)] : List (ℕ × ℕ)) = [(0, 529), (529, 557), (1086, 300), (1386, 265)] ++ [(1651, 96)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_697_cb0, p_697_cb1, Bool.and_self])

private theorem p_710_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 132) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 25 []) t8keys_p710 [.cells 0 7] = true := by
  decide +kernel

private theorem p_710_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p710 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_710_ok :
    PartRawOK (61, 255, 132, 25) t8keys_p710 7 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard5_ok.v_p710 t8keys_shard5_ok.l_p710 (by decide +kernel)
    (by decide +kernel) p_710_pb0
    (by rw [t8keys_shard5_ok.l_p710]; decide +kernel) p_710_cb0

theorem t8_shard_20_ok :
    ∀ e ∈ t8ShardEntries_20, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_20, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_6_ok
  · exact p_part_23_ok
  · exact p_part_63_ok
  · exact p_part_67_ok
  · exact p_part_86_ok
  · exact p_part_90_ok
  · exact p_part_141_ok
  · exact p_part_146_ok
  · exact p_part_157_ok
  · exact p_part_164_ok
  · exact p_part_191_ok
  · exact p_part_198_ok
  · exact p_part_202_ok
  · exact p_part_250_ok
  · exact p_part_255_ok
  · exact p_part_288_ok
  · exact p_part_300_ok
  · exact p_part_318_ok
  · exact p_part_364_ok
  · exact p_part_367_ok
  · exact p_part_376_ok
  · exact p_part_394_ok
  · exact p_part_436_ok
  · exact p_part_441_ok
  · exact p_part_466_ok
  · exact p_part_474_ok
  · exact p_part_488_ok
  · exact p_part_522_ok
  · exact p_part_525_ok
  · exact p_part_563_ok
  · exact p_part_634_ok
  · exact p_part_658_ok
  · exact p_part_664_ok
  · exact p_part_678_ok
  · exact p_part_689_ok
  · exact p_part_693_ok
  · exact p_part_697_ok
  · exact p_part_710_ok

end Sweep
end KnotVolume
