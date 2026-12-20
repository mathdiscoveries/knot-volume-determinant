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

def t8ShardMeta_31 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((5, 49, 0, 18), 7, 0),
  ((14, 42, 0, 45), 5, 0),
  ((20, 137, 0, 44), 5, 0),
  ((21, 37, 0, 55), 5, 0),
  ((30, 52, 0, 58), 6, 0),
  ((31, 37, 0, 89), 5, 5),
  ((33, 24, 16, 34), 0, 0),
  ((33, 40, 32, 66), 3, 0),
  ((33, 48, 0, 38), 0, 0),
  ((34, 215, 0, 38), 0, 0),
  ((34, 223, 16, 66), 3, 0),
  ((35, 52, 0, 89), 5, 5),
  ((37, 8, 0, 22), 69, 16),
  ((37, 72, 64, 82), 1, 0),
  ((38, 84, 0, 87), 5, 5),
  ((39, 18, 0, 50), 0, 0),
  ((39, 253, 32, 34), 0, 0),
  ((40, 223, 16, 74), 3, 0),
  ((42, 221, 0, 47), 0, 0),
  ((43, 133, 128, 93), 94, 54),
  ((43, 137, 0, 86), 1, 1),
  ((44, 253, 0, 11), 24, 4),
  ((45, 37, 0, 53), 6, 0),
  ((46, 19, 2, 94), 105, 62),
  ((46, 41, 1, 92), 59, 23),
  ((46, 44, 0, 88), 1, 1),
  ((46, 104, 64, 95), 97, 55),
  ((46, 112, 0, 85), 1, 1),
  ((52, 34, 2, 65), 3, 0),
  ((53, 253, 16, 62), 0, 0),
  ((55, 48, 0, 56), 0, 0),
  ((55, 80, 64, 83), 0, 0),
  ((56, 247, 0, 14), 161, 36),
  ((58, 126, 0, 59), 0, 0),
  ((58, 127, 2, 84), 4, 0),
  ((61, 4, 4, 3), 471, 173),
  ((61, 65, 1, 63), 0, 0),
  ((61, 251, 32, 64), 0, 0),
  ((61, 255, 2, 3), 471, 173),
  ((61, 255, 129, 27), 2, 0)
]

def t8ShardEntries_31 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((5, 49, 0, 18), t8keys_p2, 7, 0),
  ((14, 42, 0, 45), t8keys_p28, 5, 0),
  ((20, 137, 0, 44), t8keys_p45, 5, 0),
  ((21, 37, 0, 55), t8keys_p58, 5, 0),
  ((30, 52, 0, 58), t8keys_p40, 6, 0),
  ((31, 37, 0, 89), t8keys_p23, 5, 5),
  ((33, 24, 16, 34), ([] : List ℕ), 0, 0),
  ((33, 40, 32, 66), t8keys_p115, 3, 0),
  ((33, 48, 0, 38), ([] : List ℕ), 0, 0),
  ((34, 215, 0, 38), ([] : List ℕ), 0, 0),
  ((34, 223, 16, 66), t8keys_p126, 3, 0),
  ((35, 52, 0, 89), t8keys_p25, 5, 5),
  ((37, 8, 0, 22), t8keys_p183, 69, 16),
  ((37, 72, 64, 82), t8keys_p197, 1, 0),
  ((38, 84, 0, 87), t8keys_p207, 5, 5),
  ((39, 18, 0, 50), ([] : List ℕ), 0, 0),
  ((39, 253, 32, 34), ([] : List ℕ), 0, 0),
  ((40, 223, 16, 74), t8keys_p126, 3, 0),
  ((42, 221, 0, 47), ([] : List ℕ), 0, 0),
  ((43, 133, 128, 93), t8keys_p331, 94, 54),
  ((43, 137, 0, 86), t8keys_p332, 1, 1),
  ((44, 253, 0, 11), t8keys_p355, 24, 4),
  ((45, 37, 0, 53), t8keys_p359, 6, 0),
  ((46, 19, 2, 94), t8keys_p373, 105, 62),
  ((46, 41, 1, 92), t8keys_p381, 59, 23),
  ((46, 44, 0, 88), t8keys_p315, 1, 1),
  ((46, 104, 64, 95), t8keys_p403, 97, 55),
  ((46, 112, 0, 85), t8keys_p76, 1, 1),
  ((52, 34, 2, 65), t8keys_p456, 3, 0),
  ((53, 253, 16, 62), ([] : List ℕ), 0, 0),
  ((55, 48, 0, 56), ([] : List ℕ), 0, 0),
  ((55, 80, 64, 83), ([] : List ℕ), 0, 0),
  ((56, 247, 0, 14), t8keys_p517, 161, 36),
  ((58, 126, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 127, 2, 84), t8keys_p605, 4, 0),
  ((61, 4, 4, 3), t8keys_p632, 471, 173),
  ((61, 65, 1, 63), ([] : List ℕ), 0, 0),
  ((61, 251, 32, 64), ([] : List ℕ), 0, 0),
  ((61, 255, 2, 3), t8keys_p696, 471, 173),
  ((61, 255, 129, 27), t8keys_p704, 2, 0)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_2_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_5 (bitsOf8 49) (survivorCellGroups8.getD 18 []) t8keys_p2 [.cells 0 4] = true := by
  decide +kernel

private theorem p_2_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_5 (bitsOf8 49) t8keys_p2 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_2_ok :
    PartRawOK (5, 49, 0, 18) t8keys_p2 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_5 t8_trees_ok.nerve_5
    (by decide +kernel)
    t8keys_shard6_ok.v_p2 t8keys_shard6_ok.l_p2 (by decide +kernel)
    (by decide +kernel) p_2_pb0
    (by rw [t8keys_shard6_ok.l_p2]; decide +kernel) p_2_cb0

private theorem p_28_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_14 (bitsOf8 42) (survivorCellGroups8.getD 45 []) t8keys_p28 [.cells 0 3] = true := by
  decide +kernel

private theorem p_28_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_14 (bitsOf8 42) t8keys_p28 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_28_ok :
    PartRawOK (14, 42, 0, 45) t8keys_p28 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_14 t8_trees_ok.nerve_14
    (by decide +kernel)
    t8keys_shard0_ok.v_p28 t8keys_shard0_ok.l_p28 (by decide +kernel)
    (by decide +kernel) p_28_pb0
    (by rw [t8keys_shard0_ok.l_p28]; decide +kernel) p_28_cb0

private theorem p_45_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_20 (bitsOf8 137) (survivorCellGroups8.getD 44 []) t8keys_p45 [.cells 0 4] = true := by
  decide +kernel

private theorem p_45_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_20 (bitsOf8 137) t8keys_p45 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_45_ok :
    PartRawOK (20, 137, 0, 44) t8keys_p45 5 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_20 t8_trees_ok.nerve_20
    (by decide +kernel)
    t8keys_shard5_ok.v_p45 t8keys_shard5_ok.l_p45 (by decide +kernel)
    (by decide +kernel) p_45_pb0
    (by rw [t8keys_shard5_ok.l_p45]; decide +kernel) p_45_cb0

private theorem p_58_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 37) (survivorCellGroups8.getD 55 []) t8keys_p58 [.cells 0 2] = true := by
  decide +kernel

private theorem p_58_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 37) t8keys_p58 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_58_ok :
    PartRawOK (21, 37, 0, 55) t8keys_p58 5 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p58 t8keys_shard6_ok.l_p58 (by decide +kernel)
    (by decide +kernel) p_58_pb0
    (by rw [t8keys_shard6_ok.l_p58]; decide +kernel) p_58_cb0

private theorem p_89_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_30 (bitsOf8 52) (survivorCellGroups8.getD 58 []) t8keys_p40 [.cells 0 3] = true := by
  decide +kernel

private theorem p_89_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_30 (bitsOf8 52) t8keys_p40 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_89_ok :
    PartRawOK (30, 52, 0, 58) t8keys_p40 6 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_30 t8_trees_ok.nerve_30
    (by decide +kernel)
    t8keys_shard3_ok.v_p40 t8keys_shard3_ok.l_p40 (by decide +kernel)
    (by decide +kernel) p_89_pb0
    (by rw [t8keys_shard3_ok.l_p40]; decide +kernel) p_89_cb0

private theorem p_95_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_31 (bitsOf8 37) (survivorCellGroups8.getD 89 []) t8keys_p23 [.cells 0 3] = true := by
  decide +kernel

private theorem p_95_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_31 (bitsOf8 37) t8keys_p23 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_95_ok :
    PartRawOK (31, 37, 0, 89) t8keys_p23 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_31 t8_trees_ok.nerve_31
    (by decide +kernel)
    t8keys_shard6_ok.v_p23 t8keys_shard6_ok.l_p23 (by decide +kernel)
    (by decide +kernel) p_95_pb0
    (by rw [t8keys_shard6_ok.l_p23]; decide +kernel) p_95_cb0

private theorem p_113_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_33 (bitsOf8 24) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_113_ok :
    PartRawOK (33, 24, 16, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_113_pb0
    rfl rfl

private theorem p_115_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_33 (bitsOf8 40) (survivorCellGroups8.getD 66 []) t8keys_p115 [.cells 0 8] = true := by
  decide +kernel

private theorem p_115_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_33 (bitsOf8 40) t8keys_p115 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_115_ok :
    PartRawOK (33, 40, 32, 66) t8keys_p115 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    t8keys_shard5_ok.v_p115 t8keys_shard5_ok.l_p115 (by decide +kernel)
    (by decide +kernel) p_115_pb0
    (by rw [t8keys_shard5_ok.l_p115]; decide +kernel) p_115_cb0

private theorem p_116_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_33 (bitsOf8 48) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_116_ok :
    PartRawOK (33, 48, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_33 t8_trees_ok.nerve_33
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_116_pb0
    rfl rfl

private theorem p_149_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 215) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_149_ok :
    PartRawOK (34, 215, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_149_pb0
    rfl rfl

private theorem p_154_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_34 (bitsOf8 223) (survivorCellGroups8.getD 66 []) t8keys_p126 [.cells 0 8] = true := by
  decide +kernel

private theorem p_154_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 223) t8keys_p126 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_154_ok :
    PartRawOK (34, 223, 16, 66) t8keys_p126 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard3_ok.v_p126 t8keys_shard3_ok.l_p126 (by decide +kernel)
    (by decide +kernel) p_154_pb0
    (by rw [t8keys_shard3_ok.l_p126]; decide +kernel) p_154_cb0

private theorem p_169_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_35 (bitsOf8 52) (survivorCellGroups8.getD 89 []) t8keys_p25 [.cells 0 3] = true := by
  decide +kernel

private theorem p_169_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_35 (bitsOf8 52) t8keys_p25 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_169_ok :
    PartRawOK (35, 52, 0, 89) t8keys_p25 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_35 t8_trees_ok.nerve_35
    (by decide +kernel)
    t8keys_shard1_ok.v_p25 t8keys_shard1_ok.l_p25 (by decide +kernel)
    (by decide +kernel) p_169_pb0
    (by rw [t8keys_shard1_ok.l_p25]; decide +kernel) p_169_cb0

private theorem p_183_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 8) (survivorCellGroups8.getD 22 []) t8keys_p183 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2] = true := by
  decide +kernel

private theorem p_183_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 8) t8keys_p183 [(0, 69)] = true := by
  decide +kernel

private theorem p_part_183_ok :
    PartRawOK (37, 8, 0, 22) t8keys_p183 69 16 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 2]) (cchunks := [(0, 69)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard7_ok.v_p183 t8keys_shard7_ok.l_p183 (by decide +kernel)
    (by decide +kernel) p_183_pb0
    (by rw [t8keys_shard7_ok.l_p183]; decide +kernel) p_183_cb0

private theorem p_197_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 64) t8Trees_37 (bitsOf8 72) (survivorCellGroups8.getD 82 []) t8keys_p197 [.cells 0 8] = true := by
  decide +kernel

private theorem p_197_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_37 (bitsOf8 72) t8keys_p197 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_197_ok :
    PartRawOK (37, 72, 64, 82) t8keys_p197 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    t8keys_shard3_ok.v_p197 t8keys_shard3_ok.l_p197 (by decide +kernel)
    (by decide +kernel) p_197_pb0
    (by rw [t8keys_shard3_ok.l_p197]; decide +kernel) p_197_cb0

private theorem p_207_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_38 (bitsOf8 84) (survivorCellGroups8.getD 87 []) t8keys_p207 [.cells 0 2] = true := by
  decide +kernel

private theorem p_207_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_38 (bitsOf8 84) t8keys_p207 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_207_ok :
    PartRawOK (38, 84, 0, 87) t8keys_p207 5 5 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_38 t8_trees_ok.nerve_38
    (by decide +kernel)
    t8keys_shard6_ok.v_p207 t8keys_shard6_ok.l_p207 (by decide +kernel)
    (by decide +kernel) p_207_pb0
    (by rw [t8keys_shard6_ok.l_p207]; decide +kernel) p_207_cb0

private theorem p_214_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_39 (bitsOf8 18) (survivorCellGroups8.getD 50 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_214_ok :
    PartRawOK (39, 18, 0, 50) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_214_pb0
    rfl rfl

private theorem p_235_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_39 (bitsOf8 253) (survivorCellGroups8.getD 34 []) ([] : List ℕ) [.cells 0 4] = true := by
  decide +kernel

private theorem p_part_235_ok :
    PartRawOK (39, 253, 32, 34) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_235_pb0
    rfl rfl

private theorem p_253_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_40 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p126 [.cells 0 8] = true := by
  decide +kernel

private theorem p_253_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_40 (bitsOf8 223) t8keys_p126 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_253_ok :
    PartRawOK (40, 223, 16, 74) t8keys_p126 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    t8keys_shard3_ok.v_p126 t8keys_shard3_ok.l_p126 (by decide +kernel)
    (by decide +kernel) p_253_pb0
    (by rw [t8keys_shard3_ok.l_p126]; decide +kernel) p_253_cb0

private theorem p_283_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_42 (bitsOf8 221) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_283_ok :
    PartRawOK (42, 221, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_42 t8_trees_ok.nerve_42
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_283_pb0
    rfl rfl

private theorem p_331_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 128) t8Trees_43 (bitsOf8 133) (survivorCellGroups8.getD 93 []) t8keys_p331 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_331_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 133) t8keys_p331 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_331_ok :
    PartRawOK (43, 133, 128, 93) t8keys_p331 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p331 t8keys_shard5_ok.l_p331 (by decide +kernel)
    (by decide +kernel) p_331_pb0
    (by rw [t8keys_shard5_ok.l_p331]; decide +kernel) p_331_cb0

private theorem p_332_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 137) (survivorCellGroups8.getD 86 []) t8keys_p332 [.cells 0 1] = true := by
  decide +kernel

private theorem p_332_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 137) t8keys_p332 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_332_ok :
    PartRawOK (43, 137, 0, 86) t8keys_p332 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p332 t8keys_shard2_ok.l_p332 (by decide +kernel)
    (by decide +kernel) p_332_pb0
    (by rw [t8keys_shard2_ok.l_p332]; decide +kernel) p_332_cb0

private theorem p_355_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 253) (survivorCellGroups8.getD 11 []) t8keys_p355 [.cells 0 5, .cells 5 3] = true := by
  decide +kernel

private theorem p_355_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_44 (bitsOf8 253) t8keys_p355 [(0, 24)] = true := by
  decide +kernel

private theorem p_part_355_ok :
    PartRawOK (44, 253, 0, 11) t8keys_p355 24 4 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 5, .cells 5 3]) (cchunks := [(0, 24)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    t8keys_shard3_ok.v_p355 t8keys_shard3_ok.l_p355 (by decide +kernel)
    (by decide +kernel) p_355_pb0
    (by rw [t8keys_shard3_ok.l_p355]; decide +kernel) p_355_cb0

private theorem p_359_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_45 (bitsOf8 37) (survivorCellGroups8.getD 53 []) t8keys_p359 [.cells 0 4] = true := by
  decide +kernel

private theorem p_359_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_45 (bitsOf8 37) t8keys_p359 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_359_ok :
    PartRawOK (45, 37, 0, 53) t8keys_p359 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_45 t8_trees_ok.nerve_45
    (by decide +kernel)
    t8keys_shard6_ok.v_p359 t8keys_shard6_ok.l_p359 (by decide +kernel)
    (by decide +kernel) p_359_pb0
    (by rw [t8keys_shard6_ok.l_p359]; decide +kernel) p_359_cb0

private theorem p_373_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_46 (bitsOf8 19) (survivorCellGroups8.getD 94 []) t8keys_p373 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_373_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 19) t8keys_p373 [(0, 105)] = true := by
  decide +kernel

private theorem p_part_373_ok :
    PartRawOK (46, 19, 2, 94) t8keys_p373 105 62 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 105)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p373 t8keys_shard6_ok.l_p373 (by decide +kernel)
    (by decide +kernel) p_373_pb0
    (by rw [t8keys_shard6_ok.l_p373]; decide +kernel) p_373_cb0

private theorem p_381_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 1) t8Trees_46 (bitsOf8 41) (survivorCellGroups8.getD 92 []) t8keys_p381 [.cells 0 7, .cells 7 11] = true := by
  decide +kernel

private theorem p_381_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 41) t8keys_p381 [(0, 59)] = true := by
  decide +kernel

private theorem p_part_381_ok :
    PartRawOK (46, 41, 1, 92) t8keys_p381 59 23 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 11]) (cchunks := [(0, 59)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard0_ok.v_p381 t8keys_shard0_ok.l_p381 (by decide +kernel)
    (by decide +kernel) p_381_pb0
    (by rw [t8keys_shard0_ok.l_p381]; decide +kernel) p_381_cb0

private theorem p_385_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 44) (survivorCellGroups8.getD 88 []) t8keys_p315 [.cells 0 2] = true := by
  decide +kernel

private theorem p_385_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 44) t8keys_p315 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_385_ok :
    PartRawOK (46, 44, 0, 88) t8keys_p315 1 1 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard3_ok.v_p315 t8keys_shard3_ok.l_p315 (by decide +kernel)
    (by decide +kernel) p_385_pb0
    (by rw [t8keys_shard3_ok.l_p315]; decide +kernel) p_385_cb0

private theorem p_403_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 64) t8Trees_46 (bitsOf8 104) (survivorCellGroups8.getD 95 []) t8keys_p403 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_403_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 104) t8keys_p403 [(0, 97)] = true := by
  decide +kernel

private theorem p_part_403_ok :
    PartRawOK (46, 104, 64, 95) t8keys_p403 97 55 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 97)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p403 t8keys_shard2_ok.l_p403 (by decide +kernel)
    (by decide +kernel) p_403_pb0
    (by rw [t8keys_shard2_ok.l_p403]; decide +kernel) p_403_cb0

private theorem p_404_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 112) (survivorCellGroups8.getD 85 []) t8keys_p76 [.cells 0 1] = true := by
  decide +kernel

private theorem p_404_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_46 (bitsOf8 112) t8keys_p76 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_404_ok :
    PartRawOK (46, 112, 0, 85) t8keys_p76 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard0_ok.v_p76 t8keys_shard0_ok.l_p76 (by decide +kernel)
    (by decide +kernel) p_404_pb0
    (by rw [t8keys_shard0_ok.l_p76]; decide +kernel) p_404_cb0

private theorem p_456_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_52 (bitsOf8 34) (survivorCellGroups8.getD 65 []) t8keys_p456 [.cells 0 8] = true := by
  decide +kernel

private theorem p_456_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_52 (bitsOf8 34) t8keys_p456 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_456_ok :
    PartRawOK (52, 34, 2, 65) t8keys_p456 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    t8keys_shard5_ok.v_p456 t8keys_shard5_ok.l_p456 (by decide +kernel)
    (by decide +kernel) p_456_pb0
    (by rw [t8keys_shard5_ok.l_p456]; decide +kernel) p_456_cb0

private theorem p_481_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 16) t8Trees_53 (bitsOf8 253) (survivorCellGroups8.getD 62 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_481_ok :
    PartRawOK (53, 253, 16, 62) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_53 t8_trees_ok.nerve_53
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_481_pb0
    rfl rfl

private theorem p_496_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_55 (bitsOf8 48) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_496_ok :
    PartRawOK (55, 48, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_496_pb0
    rfl rfl

private theorem p_499_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 64) t8Trees_55 (bitsOf8 80) (survivorCellGroups8.getD 83 []) ([] : List ℕ) [.cells 0 7] = true := by
  decide +kernel

private theorem p_part_499_ok :
    PartRawOK (55, 80, 64, 83) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 7]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_499_pb0
    rfl rfl

private theorem p_517_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 14 []) t8keys_p517 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] = true := by
  decide +kernel

private theorem p_517_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 247) (survivorCellGroups8.getD 14 []) t8keys_p517 [.cells 12 4] = true := by
  decide +kernel

private theorem p_517_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 247) t8keys_p517 [(0, 161)] = true := by
  decide +kernel

private theorem p_part_517_ok :
    PartRawOK (56, 247, 0, 14) t8keys_p517 161 36 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4]) (cchunks := [(0, 161)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard2_ok.v_p517 t8keys_shard2_ok.l_p517 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4, .cells 12 4] : List PlaceChunk) = [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 4] ++ [.cells 12 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_517_pb0, p_517_pb1, Bool.and_self])
    (by rw [t8keys_shard2_ok.l_p517]; decide +kernel) p_517_cb0

private theorem p_602_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 126) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_602_ok :
    PartRawOK (58, 126, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_602_pb0
    rfl rfl

private theorem p_605_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 2) t8Trees_58 (bitsOf8 127) (survivorCellGroups8.getD 84 []) t8keys_p605 [.cells 0 8] = true := by
  decide +kernel

private theorem p_605_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 127) t8keys_p605 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_605_ok :
    PartRawOK (58, 127, 2, 84) t8keys_p605 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard7_ok.v_p605 t8keys_shard7_ok.l_p605 (by decide +kernel)
    (by decide +kernel) p_605_pb0
    (by rw [t8keys_shard7_ok.l_p605]; decide +kernel) p_605_cb0

private theorem p_632_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 4) t8Trees_61 (bitsOf8 4) (survivorCellGroups8.getD 3 []) t8keys_p632 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_632_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 4) t8keys_p632 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_632_ok :
    PartRawOK (61, 4, 4, 3) t8keys_p632 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p632 t8keys_shard4_ok.l_p632 (by decide +kernel)
    (by decide +kernel) p_632_pb0
    (by rw [t8keys_shard4_ok.l_p632]; decide +kernel) p_632_cb0

private theorem p_653_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 65) (survivorCellGroups8.getD 63 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_653_ok :
    PartRawOK (61, 65, 1, 63) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_653_pb0
    rfl rfl

private theorem p_690_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_61 (bitsOf8 251) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_690_ok :
    PartRawOK (61, 251, 32, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_690_pb0
    rfl rfl

private theorem p_696_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 3 []) t8keys_p696 [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2] = true := by
  decide +kernel

private theorem p_696_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p696 [(0, 471)] = true := by
  decide +kernel

private theorem p_part_696_ok :
    PartRawOK (61, 255, 2, 3) t8keys_p696 471 173 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 9, .cells 9 4, .cells 13 14, .cells 27 12, .cells 39 2]) (cchunks := [(0, 471)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard2_ok.v_p696 t8keys_shard2_ok.l_p696 (by decide +kernel)
    (by decide +kernel) p_696_pb0
    (by rw [t8keys_shard2_ok.l_p696]; decide +kernel) p_696_cb0

private theorem p_704_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 129) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 27 []) t8keys_p704 [.cells 0 4] = true := by
  decide +kernel

private theorem p_704_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p704 [(0, 2)] = true := by
  decide +kernel

private theorem p_part_704_ok :
    PartRawOK (61, 255, 129, 27) t8keys_p704 2 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4]) (cchunks := [(0, 2)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p704 t8keys_shard7_ok.l_p704 (by decide +kernel)
    (by decide +kernel) p_704_pb0
    (by rw [t8keys_shard7_ok.l_p704]; decide +kernel) p_704_cb0

theorem t8_shard_31_ok :
    ∀ e ∈ t8ShardEntries_31, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_31, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_2_ok
  · exact p_part_28_ok
  · exact p_part_45_ok
  · exact p_part_58_ok
  · exact p_part_89_ok
  · exact p_part_95_ok
  · exact p_part_113_ok
  · exact p_part_115_ok
  · exact p_part_116_ok
  · exact p_part_149_ok
  · exact p_part_154_ok
  · exact p_part_169_ok
  · exact p_part_183_ok
  · exact p_part_197_ok
  · exact p_part_207_ok
  · exact p_part_214_ok
  · exact p_part_235_ok
  · exact p_part_253_ok
  · exact p_part_283_ok
  · exact p_part_331_ok
  · exact p_part_332_ok
  · exact p_part_355_ok
  · exact p_part_359_ok
  · exact p_part_373_ok
  · exact p_part_381_ok
  · exact p_part_385_ok
  · exact p_part_403_ok
  · exact p_part_404_ok
  · exact p_part_456_ok
  · exact p_part_481_ok
  · exact p_part_496_ok
  · exact p_part_499_ok
  · exact p_part_517_ok
  · exact p_part_602_ok
  · exact p_part_605_ok
  · exact p_part_632_ok
  · exact p_part_653_ok
  · exact p_part_690_ok
  · exact p_part_696_ok
  · exact p_part_704_ok

end Sweep
end KnotVolume
