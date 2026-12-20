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

def t8ShardMeta_22 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((11, 52, 0, 52), 7, 0),
  ((16, 49, 0, 23), 6, 0),
  ((21, 37, 4, 76), 113, 16),
  ((21, 81, 0, 48), 1, 0),
  ((21, 81, 64, 77), 101, 12),
  ((32, 26, 0, 89), 5, 5),
  ((34, 8, 0, 15), 140, 28),
  ((34, 18, 0, 38), 0, 0),
  ((34, 40, 32, 66), 3, 0),
  ((36, 42, 0, 89), 5, 5),
  ((37, 10, 0, 56), 0, 0),
  ((39, 223, 16, 78), 3, 0),
  ((40, 219, 0, 47), 0, 0),
  ((41, 175, 0, 54), 0, 0),
  ((41, 223, 16, 74), 3, 0),
  ((43, 38, 2, 93), 94, 54),
  ((43, 42, 0, 86), 1, 1),
  ((44, 40, 32, 61), 0, 0),
  ((44, 237, 0, 42), 0, 0),
  ((44, 253, 8, 61), 0, 0),
  ((47, 44, 0, 23), 6, 0),
  ((48, 8, 0, 24), 18, 0),
  ((49, 50, 0, 53), 6, 0),
  ((52, 66, 0, 49), 0, 0),
  ((55, 144, 128, 82), 1, 0),
  ((56, 127, 2, 65), 3, 0),
  ((56, 245, 0, 37), 0, 0),
  ((57, 127, 4, 72), 0, 0),
  ((57, 239, 8, 69), 13, 0),
  ((57, 247, 16, 71), 0, 0),
  ((57, 253, 128, 73), 0, 0),
  ((57, 255, 20, 28), 74, 36),
  ((57, 255, 36, 30), 15, 3),
  ((57, 255, 144, 29), 60, 25),
  ((58, 111, 0, 59), 0, 0),
  ((58, 191, 8, 84), 4, 0),
  ((61, 127, 1, 64), 0, 0),
  ((61, 247, 0, 13), 57, 12),
  ((61, 255, 8, 2), 1747, 798)
]

def t8ShardEntries_22 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((11, 52, 0, 52), t8keys_p12, 7, 0),
  ((16, 49, 0, 23), t8keys_p34, 6, 0),
  ((21, 37, 4, 76), t8keys_p59, 113, 16),
  ((21, 81, 0, 48), t8keys_p72, 1, 0),
  ((21, 81, 64, 77), t8keys_p73, 101, 12),
  ((32, 26, 0, 89), t8keys_p26, 5, 5),
  ((34, 8, 0, 15), t8keys_p106, 140, 28),
  ((34, 18, 0, 38), ([] : List ℕ), 0, 0),
  ((34, 40, 32, 66), t8keys_p115, 3, 0),
  ((36, 42, 0, 89), t8keys_p166, 5, 5),
  ((37, 10, 0, 56), ([] : List ℕ), 0, 0),
  ((39, 223, 16, 78), t8keys_p228, 3, 0),
  ((40, 219, 0, 47), ([] : List ℕ), 0, 0),
  ((41, 175, 0, 54), ([] : List ℕ), 0, 0),
  ((41, 223, 16, 74), t8keys_p228, 3, 0),
  ((43, 38, 2, 93), t8keys_p308, 94, 54),
  ((43, 42, 0, 86), t8keys_p313, 1, 1),
  ((44, 40, 32, 61), ([] : List ℕ), 0, 0),
  ((44, 237, 0, 42), ([] : List ℕ), 0, 0),
  ((44, 253, 8, 61), ([] : List ℕ), 0, 0),
  ((47, 44, 0, 23), t8keys_p417, 6, 0),
  ((48, 8, 0, 24), t8keys_p418, 18, 0),
  ((49, 50, 0, 53), t8keys_p446, 6, 0),
  ((52, 66, 0, 49), ([] : List ℕ), 0, 0),
  ((55, 144, 128, 82), t8keys_p503, 1, 0),
  ((56, 127, 2, 65), t8keys_p510, 3, 0),
  ((56, 245, 0, 37), ([] : List ℕ), 0, 0),
  ((57, 127, 4, 72), ([] : List ℕ), 0, 0),
  ((57, 239, 8, 69), t8keys_p540, 13, 0),
  ((57, 247, 16, 71), ([] : List ℕ), 0, 0),
  ((57, 253, 128, 73), ([] : List ℕ), 0, 0),
  ((57, 255, 20, 28), t8keys_p588, 74, 36),
  ((57, 255, 36, 30), t8keys_p589, 15, 3),
  ((57, 255, 144, 29), t8keys_p596, 60, 25),
  ((58, 111, 0, 59), ([] : List ℕ), 0, 0),
  ((58, 191, 8, 84), t8keys_p620, 4, 0),
  ((61, 127, 1, 64), ([] : List ℕ), 0, 0),
  ((61, 247, 0, 13), t8keys_p682, 57, 12),
  ((61, 255, 8, 2), t8keys_p698, 1747, 798)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_12_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_11 (bitsOf8 52) (survivorCellGroups8.getD 52 []) t8keys_p12 [.cells 0 4] = true := by
  decide +kernel

private theorem p_12_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_11 (bitsOf8 52) t8keys_p12 [(0, 7)] = true := by
  decide +kernel

private theorem p_part_12_ok :
    PartRawOK (11, 52, 0, 52) t8keys_p12 7 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 7)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_11 t8_trees_ok.nerve_11
    (by decide +kernel)
    t8keys_shard5_ok.v_p12 t8keys_shard5_ok.l_p12 (by decide +kernel)
    (by decide +kernel) p_12_pb0
    (by rw [t8keys_shard5_ok.l_p12]; decide +kernel) p_12_cb0

private theorem p_34_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_16 (bitsOf8 49) (survivorCellGroups8.getD 23 []) t8keys_p34 [.cells 0 3] = true := by
  decide +kernel

private theorem p_34_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_16 (bitsOf8 49) t8keys_p34 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_34_ok :
    PartRawOK (16, 49, 0, 23) t8keys_p34 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_16 t8_trees_ok.nerve_16
    (by decide +kernel)
    t8keys_shard0_ok.v_p34 t8keys_shard0_ok.l_p34 (by decide +kernel)
    (by decide +kernel) p_34_pb0
    (by rw [t8keys_shard0_ok.l_p34]; decide +kernel) p_34_cb0

private theorem p_59_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 4) t8Trees_21 (bitsOf8 37) (survivorCellGroups8.getD 76 []) t8keys_p59 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_59_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 37) t8keys_p59 [(0, 113)] = true := by
  decide +kernel

private theorem p_part_59_ok :
    PartRawOK (21, 37, 4, 76) t8keys_p59 113 16 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 113)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard2_ok.v_p59 t8keys_shard2_ok.l_p59 (by decide +kernel)
    (by decide +kernel) p_59_pb0
    (by rw [t8keys_shard2_ok.l_p59]; decide +kernel) p_59_cb0

private theorem p_72_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 81) (survivorCellGroups8.getD 48 []) t8keys_p72 [.cells 0 2] = true := by
  decide +kernel

private theorem p_72_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_21 (bitsOf8 81) t8keys_p72 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_72_ok :
    PartRawOK (21, 81, 0, 48) t8keys_p72 1 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 2]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard6_ok.v_p72 t8keys_shard6_ok.l_p72 (by decide +kernel)
    (by decide +kernel) p_72_pb0
    (by rw [t8keys_shard6_ok.l_p72]; decide +kernel) p_72_cb0

private theorem p_73_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 64) t8Trees_21 (bitsOf8 81) (survivorCellGroups8.getD 77 []) t8keys_p73 [.cells 0 7, .cells 7 6, .cells 13 9] = true := by
  decide +kernel

private theorem p_73_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 81) t8keys_p73 [(0, 101)] = true := by
  decide +kernel

private theorem p_part_73_ok :
    PartRawOK (21, 81, 64, 77) t8keys_p73 101 12 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 9]) (cchunks := [(0, 101)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard2_ok.v_p73 t8keys_shard2_ok.l_p73 (by decide +kernel)
    (by decide +kernel) p_73_pb0
    (by rw [t8keys_shard2_ok.l_p73]; decide +kernel) p_73_cb0

private theorem p_100_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_32 (bitsOf8 26) (survivorCellGroups8.getD 89 []) t8keys_p26 [.cells 0 3] = true := by
  decide +kernel

private theorem p_100_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_32 (bitsOf8 26) t8keys_p26 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_100_ok :
    PartRawOK (32, 26, 0, 89) t8keys_p26 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_32 t8_trees_ok.nerve_32
    (by decide +kernel)
    t8keys_shard3_ok.v_p26 t8keys_shard3_ok.l_p26 (by decide +kernel)
    (by decide +kernel) p_100_pb0
    (by rw [t8keys_shard3_ok.l_p26]; decide +kernel) p_100_cb0

private theorem p_134_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 8) (survivorCellGroups8.getD 15 []) t8keys_p106 [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1] = true := by
  decide +kernel

private theorem p_134_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 8) t8keys_p106 [(0, 140)] = true := by
  decide +kernel

private theorem p_part_134_ok :
    PartRawOK (34, 8, 0, 15) t8keys_p106 140 28 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3, .cells 3 3, .cells 6 2, .cells 8 5, .cells 13 1]) (cchunks := [(0, 140)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard6_ok.v_p106 t8keys_shard6_ok.l_p106 (by decide +kernel)
    (by decide +kernel) p_134_pb0
    (by rw [t8keys_shard6_ok.l_p106]; decide +kernel) p_134_cb0

private theorem p_138_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_34 (bitsOf8 18) (survivorCellGroups8.getD 38 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_138_ok :
    PartRawOK (34, 18, 0, 38) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_138_pb0
    rfl rfl

private theorem p_143_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 32) t8Trees_34 (bitsOf8 40) (survivorCellGroups8.getD 66 []) t8keys_p115 [.cells 0 8] = true := by
  decide +kernel

private theorem p_143_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_34 (bitsOf8 40) t8keys_p115 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_143_ok :
    PartRawOK (34, 40, 32, 66) t8keys_p115 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_34 t8_trees_ok.nerve_34
    (by decide +kernel)
    t8keys_shard5_ok.v_p115 t8keys_shard5_ok.l_p115 (by decide +kernel)
    (by decide +kernel) p_143_pb0
    (by rw [t8keys_shard5_ok.l_p115]; decide +kernel) p_143_cb0

private theorem p_174_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_36 (bitsOf8 42) (survivorCellGroups8.getD 89 []) t8keys_p166 [.cells 0 3] = true := by
  decide +kernel

private theorem p_174_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_36 (bitsOf8 42) t8keys_p166 [(0, 5)] = true := by
  decide +kernel

private theorem p_part_174_ok :
    PartRawOK (36, 42, 0, 89) t8keys_p166 5 5 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 3]) (cchunks := [(0, 5)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_36 t8_trees_ok.nerve_36
    (by decide +kernel)
    t8keys_shard3_ok.v_p166 t8keys_shard3_ok.l_p166 (by decide +kernel)
    (by decide +kernel) p_174_pb0
    (by rw [t8keys_shard3_ok.l_p166]; decide +kernel) p_174_cb0

private theorem p_186_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_37 (bitsOf8 10) (survivorCellGroups8.getD 56 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_186_ok :
    PartRawOK (37, 10, 0, 56) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_37 t8_trees_ok.nerve_37
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_186_pb0
    rfl rfl

private theorem p_228_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_39 (bitsOf8 223) (survivorCellGroups8.getD 78 []) t8keys_p228 [.cells 0 8] = true := by
  decide +kernel

private theorem p_228_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_39 (bitsOf8 223) t8keys_p228 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_228_ok :
    PartRawOK (39, 223, 16, 78) t8keys_p228 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_39 t8_trees_ok.nerve_39
    (by decide +kernel)
    t8keys_shard2_ok.v_p228 t8keys_shard2_ok.l_p228 (by decide +kernel)
    (by decide +kernel) p_228_pb0
    (by rw [t8keys_shard2_ok.l_p228]; decide +kernel) p_228_cb0

private theorem p_247_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_40 (bitsOf8 219) (survivorCellGroups8.getD 47 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_247_ok :
    PartRawOK (40, 219, 0, 47) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_40 t8_trees_ok.nerve_40
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_247_pb0
    rfl rfl

private theorem p_254_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_41 (bitsOf8 175) (survivorCellGroups8.getD 54 []) ([] : List ℕ) [.cells 0 2] = true := by
  decide +kernel

private theorem p_part_254_ok :
    PartRawOK (41, 175, 0, 54) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 2]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_254_pb0
    rfl rfl

private theorem p_271_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_41 (bitsOf8 223) (survivorCellGroups8.getD 74 []) t8keys_p228 [.cells 0 8] = true := by
  decide +kernel

private theorem p_271_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_41 (bitsOf8 223) t8keys_p228 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_271_ok :
    PartRawOK (41, 223, 16, 74) t8keys_p228 3 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_41 t8_trees_ok.nerve_41
    (by decide +kernel)
    t8keys_shard2_ok.v_p228 t8keys_shard2_ok.l_p228 (by decide +kernel)
    (by decide +kernel) p_271_pb0
    (by rw [t8keys_shard2_ok.l_p228]; decide +kernel) p_271_cb0

private theorem p_308_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 2) t8Trees_43 (bitsOf8 38) (survivorCellGroups8.getD 93 []) t8keys_p308 [.cells 0 7, .cells 7 6, .cells 13 8] = true := by
  decide +kernel

private theorem p_308_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 38) t8keys_p308 [(0, 94)] = true := by
  decide +kernel

private theorem p_part_308_ok :
    PartRawOK (43, 38, 2, 93) t8keys_p308 94 54 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 6, .cells 13 8]) (cchunks := [(0, 94)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p308 t8keys_shard5_ok.l_p308 (by decide +kernel)
    (by decide +kernel) p_308_pb0
    (by rw [t8keys_shard5_ok.l_p308]; decide +kernel) p_308_cb0

private theorem p_313_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 42) (survivorCellGroups8.getD 86 []) t8keys_p313 [.cells 0 1] = true := by
  decide +kernel

private theorem p_313_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 42) t8keys_p313 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_313_ok :
    PartRawOK (43, 42, 0, 86) t8keys_p313 1 1 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p313 t8keys_shard2_ok.l_p313 (by decide +kernel)
    (by decide +kernel) p_313_pb0
    (by rw [t8keys_shard2_ok.l_p313]; decide +kernel) p_313_cb0

private theorem p_345_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 32) t8Trees_44 (bitsOf8 40) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_345_ok :
    PartRawOK (44, 40, 32, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_345_pb0
    rfl rfl

private theorem p_353_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_44 (bitsOf8 237) (survivorCellGroups8.getD 42 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_353_ok :
    PartRawOK (44, 237, 0, 42) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_353_pb0
    rfl rfl

private theorem p_356_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_44 (bitsOf8 253) (survivorCellGroups8.getD 61 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_356_ok :
    PartRawOK (44, 253, 8, 61) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_44 t8_trees_ok.nerve_44
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_356_pb0
    rfl rfl

private theorem p_417_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_47 (bitsOf8 44) (survivorCellGroups8.getD 23 []) t8keys_p417 [.cells 0 3] = true := by
  decide +kernel

private theorem p_417_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_47 (bitsOf8 44) t8keys_p417 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_417_ok :
    PartRawOK (47, 44, 0, 23) t8keys_p417 6 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 3]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_47 t8_trees_ok.nerve_47
    (by decide +kernel)
    t8keys_shard1_ok.v_p417 t8keys_shard1_ok.l_p417 (by decide +kernel)
    (by decide +kernel) p_417_pb0
    (by rw [t8keys_shard1_ok.l_p417]; decide +kernel) p_417_cb0

private theorem p_418_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 0) t8Trees_48 (bitsOf8 8) (survivorCellGroups8.getD 24 []) t8keys_p418 [.cells 0 4, .cells 4 2] = true := by
  decide +kernel

private theorem p_418_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_48 (bitsOf8 8) t8keys_p418 [(0, 18)] = true := by
  decide +kernel

private theorem p_part_418_ok :
    PartRawOK (48, 8, 0, 24) t8keys_p418 18 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 4, .cells 4 2]) (cchunks := [(0, 18)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_48 t8_trees_ok.nerve_48
    (by decide +kernel)
    t8keys_shard5_ok.v_p418 t8keys_shard5_ok.l_p418 (by decide +kernel)
    (by decide +kernel) p_418_pb0
    (by rw [t8keys_shard5_ok.l_p418]; decide +kernel) p_418_cb0

private theorem p_446_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_49 (bitsOf8 50) (survivorCellGroups8.getD 53 []) t8keys_p446 [.cells 0 4] = true := by
  decide +kernel

private theorem p_446_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_49 (bitsOf8 50) t8keys_p446 [(0, 6)] = true := by
  decide +kernel

private theorem p_part_446_ok :
    PartRawOK (49, 50, 0, 53) t8keys_p446 6 0 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 4]) (cchunks := [(0, 6)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_49 t8_trees_ok.nerve_49
    (by decide +kernel)
    t8keys_shard0_ok.v_p446 t8keys_shard0_ok.l_p446 (by decide +kernel)
    (by decide +kernel) p_446_pb0
    (by rw [t8keys_shard0_ok.l_p446]; decide +kernel) p_446_cb0

private theorem p_462_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_52 (bitsOf8 66) (survivorCellGroups8.getD 49 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_462_ok :
    PartRawOK (52, 66, 0, 49) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_52 t8_trees_ok.nerve_52
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_462_pb0
    rfl rfl

private theorem p_503_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 128) t8Trees_55 (bitsOf8 144) (survivorCellGroups8.getD 82 []) t8keys_p503 [.cells 0 8] = true := by
  decide +kernel

private theorem p_503_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 17) bcbFloor8 t8Trees_55 (bitsOf8 144) t8keys_p503 [(0, 1)] = true := by
  decide +kernel

private theorem p_part_503_ok :
    PartRawOK (55, 144, 128, 82) t8keys_p503 1 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 8]) (cchunks := [(0, 1)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_55 t8_trees_ok.nerve_55
    (by decide +kernel)
    t8keys_shard5_ok.v_p503 t8keys_shard5_ok.l_p503 (by decide +kernel)
    (by decide +kernel) p_503_pb0
    (by rw [t8keys_shard5_ok.l_p503]; decide +kernel) p_503_cb0

private theorem p_510_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 2) t8Trees_56 (bitsOf8 127) (survivorCellGroups8.getD 65 []) t8keys_p510 [.cells 0 8] = true := by
  decide +kernel

private theorem p_510_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_56 (bitsOf8 127) t8keys_p510 [(0, 3)] = true := by
  decide +kernel

private theorem p_part_510_ok :
    PartRawOK (56, 127, 2, 65) t8keys_p510 3 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8]) (cchunks := [(0, 3)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    t8keys_shard5_ok.v_p510 t8keys_shard5_ok.l_p510 (by decide +kernel)
    (by decide +kernel) p_510_pb0
    (by rw [t8keys_shard5_ok.l_p510]; decide +kernel) p_510_cb0

private theorem p_515_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_56 (bitsOf8 245) (survivorCellGroups8.getD 37 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_515_ok :
    PartRawOK (56, 245, 0, 37) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_56 t8_trees_ok.nerve_56
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_515_pb0
    rfl rfl

private theorem p_527_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 4) t8Trees_57 (bitsOf8 127) (survivorCellGroups8.getD 72 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_527_ok :
    PartRawOK (57, 127, 4, 72) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_527_pb0
    rfl rfl

private theorem p_540_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 8) t8Trees_57 (bitsOf8 239) (survivorCellGroups8.getD 69 []) t8keys_p540 [.cells 0 8, .cells 8 9] = true := by
  decide +kernel

private theorem p_540_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 239) t8keys_p540 [(0, 13)] = true := by
  decide +kernel

private theorem p_part_540_ok :
    PartRawOK (57, 239, 8, 69) t8keys_p540 13 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 8, .cells 8 9]) (cchunks := [(0, 13)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p540 t8keys_shard3_ok.l_p540 (by decide +kernel)
    (by decide +kernel) p_540_pb0
    (by rw [t8keys_shard3_ok.l_p540]; decide +kernel) p_540_cb0

private theorem p_547_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 247) (survivorCellGroups8.getD 71 []) ([] : List ℕ) [.cells 0 5] = true := by
  decide +kernel

private theorem p_part_547_ok :
    PartRawOK (57, 247, 16, 71) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 5]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_547_pb0
    rfl rfl

private theorem p_560_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 128) t8Trees_57 (bitsOf8 253) (survivorCellGroups8.getD 73 []) ([] : List ℕ) [.cells 0 3] = true := by
  decide +kernel

private theorem p_part_560_ok :
    PartRawOK (57, 253, 128, 73) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 3]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_560_pb0
    rfl rfl

private theorem p_588_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 20) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 28 []) t8keys_p588 [.cells 0 17] = true := by
  decide +kernel

private theorem p_588_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p588 [(0, 74)] = true := by
  decide +kernel

private theorem p_part_588_ok :
    PartRawOK (57, 255, 20, 28) t8keys_p588 74 36 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 17]) (cchunks := [(0, 74)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p588 t8keys_shard4_ok.l_p588 (by decide +kernel)
    (by decide +kernel) p_588_pb0
    (by rw [t8keys_shard4_ok.l_p588]; decide +kernel) p_588_cb0

private theorem p_589_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 36) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 30 []) t8keys_p589 [.cells 0 12] = true := by
  decide +kernel

private theorem p_589_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p589 [(0, 15)] = true := by
  decide +kernel

private theorem p_part_589_ok :
    PartRawOK (57, 255, 36, 30) t8keys_p589 15 3 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 12]) (cchunks := [(0, 15)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard1_ok.v_p589 t8keys_shard1_ok.l_p589 (by decide +kernel)
    (by decide +kernel) p_589_pb0
    (by rw [t8keys_shard1_ok.l_p589]; decide +kernel) p_589_cb0

private theorem p_596_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 144) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 29 []) t8keys_p596 [.cells 0 19] = true := by
  decide +kernel

private theorem p_596_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p596 [(0, 60)] = true := by
  decide +kernel

private theorem p_part_596_ok :
    PartRawOK (57, 255, 144, 29) t8keys_p596 60 25 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 19]) (cchunks := [(0, 60)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard2_ok.v_p596 t8keys_shard2_ok.l_p596 (by decide +kernel)
    (by decide +kernel) p_596_pb0
    (by rw [t8keys_shard2_ok.l_p596]; decide +kernel) p_596_cb0

private theorem p_598_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 17) bcbFloor8 (bitsOf8 0) t8Trees_58 (bitsOf8 111) (survivorCellGroups8.getD 59 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_598_ok :
    PartRawOK (58, 111, 0, 59) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 17) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_598_pb0
    rfl rfl

private theorem p_620_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 18) bcbFloor8 (bitsOf8 8) t8Trees_58 (bitsOf8 191) (survivorCellGroups8.getD 84 []) t8keys_p620 [.cells 0 8] = true := by
  decide +kernel

private theorem p_620_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 18) bcbFloor8 t8Trees_58 (bitsOf8 191) t8keys_p620 [(0, 4)] = true := by
  decide +kernel

private theorem p_part_620_ok :
    PartRawOK (58, 191, 8, 84) t8keys_p620 4 0 :=
  partRawOK_of_chunks (D := 18) (pchunks := [.cells 0 8]) (cchunks := [(0, 4)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_58 t8_trees_ok.nerve_58
    (by decide +kernel)
    t8keys_shard7_ok.v_p620 t8keys_shard7_ok.l_p620 (by decide +kernel)
    (by decide +kernel) p_620_pb0
    (by rw [t8keys_shard7_ok.l_p620]; decide +kernel) p_620_cb0

private theorem p_665_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 1) t8Trees_61 (bitsOf8 127) (survivorCellGroups8.getD 64 []) ([] : List ℕ) [.cells 0 1] = true := by
  decide +kernel

private theorem p_part_665_ok :
    PartRawOK (61, 127, 1, 64) ([] : List ℕ) 0 0 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 1]) (cchunks := [])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    rfl rfl rfl
    (by decide +kernel) p_665_pb0
    rfl rfl

private theorem p_682_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 247) (survivorCellGroups8.getD 13 []) t8keys_p682 [.cells 0 3, .cells 3 4, .cells 7 3] = true := by
  decide +kernel

private theorem p_682_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 247) t8keys_p682 [(0, 57)] = true := by
  decide +kernel

private theorem p_part_682_ok :
    PartRawOK (61, 247, 0, 13) t8keys_p682 57 12 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 3, .cells 3 4, .cells 7 3]) (cchunks := [(0, 57)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard4_ok.v_p682 t8keys_shard4_ok.l_p682 (by decide +kernel)
    (by decide +kernel) p_682_pb0
    (by rw [t8keys_shard4_ok.l_p682]; decide +kernel) p_682_cb0

private theorem p_698_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p698 [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] = true := by
  decide +kernel

private theorem p_698_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 8) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 2 []) t8keys_p698 [.cells 21 14, .cells 35 7, .cells 42 13] = true := by
  decide +kernel

private theorem p_698_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p698 [(0, 616), (616, 471), (1087, 284), (1371, 277)] = true := by
  decide +kernel

private theorem p_698_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p698 [(1648, 99)] = true := by
  decide +kernel

private theorem p_part_698_ok :
    PartRawOK (61, 255, 8, 2) t8keys_p698 1747 798 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13]) (cchunks := [(0, 616), (616, 471), (1087, 284), (1371, 277), (1648, 99)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard7_ok.v_p698 t8keys_shard7_ok.l_p698 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2, .cells 21 14, .cells 35 7, .cells 42 13] : List PlaceChunk) = [.cells 0 8, .cells 8 6, .cells 14 1, .cells 15 4, .cells 19 2] ++ [.cells 21 14, .cells 35 7, .cells 42 13] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_698_pb0, p_698_pb1, Bool.and_self])
    (by rw [t8keys_shard7_ok.l_p698]; decide +kernel) (by
    have hsp : ([(0, 616), (616, 471), (1087, 284), (1371, 277), (1648, 99)] : List (ℕ × ℕ)) = [(0, 616), (616, 471), (1087, 284), (1371, 277)] ++ [(1648, 99)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_698_cb0, p_698_cb1, Bool.and_self])

theorem t8_shard_22_ok :
    ∀ e ∈ t8ShardEntries_22, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_22, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_part_12_ok
  · exact p_part_34_ok
  · exact p_part_59_ok
  · exact p_part_72_ok
  · exact p_part_73_ok
  · exact p_part_100_ok
  · exact p_part_134_ok
  · exact p_part_138_ok
  · exact p_part_143_ok
  · exact p_part_174_ok
  · exact p_part_186_ok
  · exact p_part_228_ok
  · exact p_part_247_ok
  · exact p_part_254_ok
  · exact p_part_271_ok
  · exact p_part_308_ok
  · exact p_part_313_ok
  · exact p_part_345_ok
  · exact p_part_353_ok
  · exact p_part_356_ok
  · exact p_part_417_ok
  · exact p_part_418_ok
  · exact p_part_446_ok
  · exact p_part_462_ok
  · exact p_part_503_ok
  · exact p_part_510_ok
  · exact p_part_515_ok
  · exact p_part_527_ok
  · exact p_part_540_ok
  · exact p_part_547_ok
  · exact p_part_560_ok
  · exact p_part_588_ok
  · exact p_part_589_ok
  · exact p_part_596_ok
  · exact p_part_598_ok
  · exact p_part_620_ok
  · exact p_part_665_ok
  · exact p_part_682_ok
  · exact p_part_698_ok

end Sweep
end KnotVolume
