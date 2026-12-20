/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys6

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_6 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((57, 255, 0, 1), 29476, 7350)
]

def t8ShardEntries_6 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((57, 255, 0, 1), t8keys_p568, 29476, 7350)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_568_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 0 8, .cells 8 2, .cells 10 1, .cells 11 1, .cells 12 1] = true := by
  decide +kernel

private theorem p_568_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 13 3, .cells 16 4, .cells 20 2, .rows 22 0 1000, .rows 22 1000 0, .cells 23 1] = true := by
  decide +kernel

private theorem p_568_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 24 1, .rows 25 0 1000, .rows 25 1000 0, .rows 26 0 1000, .rows 26 1000 0] = true := by
  decide +kernel

private theorem p_568_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 27 2, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0] = true := by
  decide +kernel

private theorem p_568_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 31 0 1000, .rows 31 1000 0, .cells 32 3, .cells 35 1, .cells 36 4, .cells 40 3] = true := by
  decide +kernel

private theorem p_568_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 43 1, .cells 44 2, .rows 46 0 1000, .rows 46 1000 0] = true := by
  decide +kernel

private theorem p_568_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 47 0 1000, .rows 47 1000 0, .cells 48 2, .rows 50 0 1000] = true := by
  decide +kernel

private theorem p_568_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 50 1000 0, .rows 51 0 1000, .rows 51 1000 1000, .rows 51 2000 0] = true := by
  decide +kernel

private theorem p_568_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 52 0 1000, .rows 52 1000 0, .cells 53 2, .cells 55 1] = true := by
  decide +kernel

private theorem p_568_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 56 0 1000, .rows 56 1000 0, .rows 57 0 1000, .rows 57 1000 0] = true := by
  decide +kernel

private theorem p_568_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 58 2, .cells 60 2, .cells 62 5, .cells 67 3, .cells 70 1] = true := by
  decide +kernel

private theorem p_568_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000] = true := by
  decide +kernel

private theorem p_568_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 1, .cells 78 1, .rows 79 0 1000] = true := by
  decide +kernel

private theorem p_568_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 1 []) t8keys_p568 [.rows 79 1000 0, .cells 80 12, .cells 92 2] = true := by
  decide +kernel

private theorem p_568_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(0, 1459), (1459, 791), (2250, 1038), (3288, 490)] = true := by
  decide +kernel

private theorem p_568_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(3778, 468), (4246, 468), (4714, 385), (5099, 399)] = true := by
  decide +kernel

private theorem p_568_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(5498, 1028), (6526, 879), (7405, 1002), (8407, 509)] = true := by
  decide +kernel

private theorem p_568_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(8916, 1026), (9942, 978), (10920, 532), (11452, 469)] = true := by
  decide +kernel

private theorem p_568_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(11921, 488), (12409, 512), (12921, 359), (13280, 476)] = true := by
  decide +kernel

private theorem p_568_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(13756, 462), (14218, 1215), (15433, 868), (16301, 1063)] = true := by
  decide +kernel

private theorem p_568_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(17364, 604), (17968, 1014), (18982, 939), (19921, 536)] = true := by
  decide +kernel

private theorem p_568_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(20457, 498), (20955, 547), (21502, 418), (21920, 540)] = true := by
  decide +kernel

private theorem p_568_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(22460, 472), (22932, 453), (23385, 457), (23842, 500)] = true := by
  decide +kernel

private theorem p_568_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(24342, 440), (24782, 483), (25265, 533), (25798, 454)] = true := by
  decide +kernel

private theorem p_568_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(26252, 344), (26596, 357), (26953, 365), (27318, 317)] = true := by
  decide +kernel

private theorem p_568_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(27635, 356), (27991, 482), (28473, 476), (28949, 367)] = true := by
  decide +kernel

private theorem p_568_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p568 [(29316, 160)] = true := by
  decide +kernel

private theorem p_part_568_ok :
    PartRawOK (57, 255, 0, 1) t8keys_p568 29476 7350 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 8, .cells 8 2, .cells 10 1, .cells 11 1, .cells 12 1, .cells 13 3, .cells 16 4, .cells 20 2, .rows 22 0 1000, .rows 22 1000 0, .cells 23 1, .cells 24 1, .rows 25 0 1000, .rows 25 1000 0, .rows 26 0 1000, .rows 26 1000 0, .cells 27 2, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0, .rows 31 0 1000, .rows 31 1000 0, .cells 32 3, .cells 35 1, .cells 36 4, .cells 40 3, .cells 43 1, .cells 44 2, .rows 46 0 1000, .rows 46 1000 0, .rows 47 0 1000, .rows 47 1000 0, .cells 48 2, .rows 50 0 1000, .rows 50 1000 0, .rows 51 0 1000, .rows 51 1000 1000, .rows 51 2000 0, .rows 52 0 1000, .rows 52 1000 0, .cells 53 2, .cells 55 1, .rows 56 0 1000, .rows 56 1000 0, .rows 57 0 1000, .rows 57 1000 0, .cells 58 2, .cells 60 2, .cells 62 5, .cells 67 3, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 1, .cells 78 1, .rows 79 0 1000, .rows 79 1000 0, .cells 80 12, .cells 92 2]) (cchunks := [(0, 1459), (1459, 791), (2250, 1038), (3288, 490), (3778, 468), (4246, 468), (4714, 385), (5099, 399), (5498, 1028), (6526, 879), (7405, 1002), (8407, 509), (8916, 1026), (9942, 978), (10920, 532), (11452, 469), (11921, 488), (12409, 512), (12921, 359), (13280, 476), (13756, 462), (14218, 1215), (15433, 868), (16301, 1063), (17364, 604), (17968, 1014), (18982, 939), (19921, 536), (20457, 498), (20955, 547), (21502, 418), (21920, 540), (22460, 472), (22932, 453), (23385, 457), (23842, 500), (24342, 440), (24782, 483), (25265, 533), (25798, 454), (26252, 344), (26596, 357), (26953, 365), (27318, 317), (27635, 356), (27991, 482), (28473, 476), (28949, 367), (29316, 160)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard6_ok.v_p568 t8keys_shard6_ok.l_p568 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 8, .cells 8 2, .cells 10 1, .cells 11 1, .cells 12 1, .cells 13 3, .cells 16 4, .cells 20 2, .rows 22 0 1000, .rows 22 1000 0, .cells 23 1, .cells 24 1, .rows 25 0 1000, .rows 25 1000 0, .rows 26 0 1000, .rows 26 1000 0, .cells 27 2, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0, .rows 31 0 1000, .rows 31 1000 0, .cells 32 3, .cells 35 1, .cells 36 4, .cells 40 3, .cells 43 1, .cells 44 2, .rows 46 0 1000, .rows 46 1000 0, .rows 47 0 1000, .rows 47 1000 0, .cells 48 2, .rows 50 0 1000, .rows 50 1000 0, .rows 51 0 1000, .rows 51 1000 1000, .rows 51 2000 0, .rows 52 0 1000, .rows 52 1000 0, .cells 53 2, .cells 55 1, .rows 56 0 1000, .rows 56 1000 0, .rows 57 0 1000, .rows 57 1000 0, .cells 58 2, .cells 60 2, .cells 62 5, .cells 67 3, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 1, .cells 78 1, .rows 79 0 1000, .rows 79 1000 0, .cells 80 12, .cells 92 2] : List PlaceChunk) = [.cells 0 8, .cells 8 2, .cells 10 1, .cells 11 1, .cells 12 1] ++ [.cells 13 3, .cells 16 4, .cells 20 2, .rows 22 0 1000, .rows 22 1000 0, .cells 23 1] ++ [.cells 24 1, .rows 25 0 1000, .rows 25 1000 0, .rows 26 0 1000, .rows 26 1000 0] ++ [.cells 27 2, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0] ++ [.rows 31 0 1000, .rows 31 1000 0, .cells 32 3, .cells 35 1, .cells 36 4, .cells 40 3] ++ [.cells 43 1, .cells 44 2, .rows 46 0 1000, .rows 46 1000 0] ++ [.rows 47 0 1000, .rows 47 1000 0, .cells 48 2, .rows 50 0 1000] ++ [.rows 50 1000 0, .rows 51 0 1000, .rows 51 1000 1000, .rows 51 2000 0] ++ [.rows 52 0 1000, .rows 52 1000 0, .cells 53 2, .cells 55 1] ++ [.rows 56 0 1000, .rows 56 1000 0, .rows 57 0 1000, .rows 57 1000 0] ++ [.cells 58 2, .cells 60 2, .cells 62 5, .cells 67 3, .cells 70 1] ++ [.cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000] ++ [.rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 1, .cells 78 1, .rows 79 0 1000] ++ [.rows 79 1000 0, .cells 80 12, .cells 92 2] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_568_pb0, p_568_pb1, p_568_pb2, p_568_pb3, p_568_pb4, p_568_pb5, p_568_pb6, p_568_pb7, p_568_pb8, p_568_pb9, p_568_pb10, p_568_pb11, p_568_pb12, p_568_pb13, Bool.and_self])
    (by rw [t8keys_shard6_ok.l_p568]; decide +kernel) (by
    have hsp : ([(0, 1459), (1459, 791), (2250, 1038), (3288, 490), (3778, 468), (4246, 468), (4714, 385), (5099, 399), (5498, 1028), (6526, 879), (7405, 1002), (8407, 509), (8916, 1026), (9942, 978), (10920, 532), (11452, 469), (11921, 488), (12409, 512), (12921, 359), (13280, 476), (13756, 462), (14218, 1215), (15433, 868), (16301, 1063), (17364, 604), (17968, 1014), (18982, 939), (19921, 536), (20457, 498), (20955, 547), (21502, 418), (21920, 540), (22460, 472), (22932, 453), (23385, 457), (23842, 500), (24342, 440), (24782, 483), (25265, 533), (25798, 454), (26252, 344), (26596, 357), (26953, 365), (27318, 317), (27635, 356), (27991, 482), (28473, 476), (28949, 367), (29316, 160)] : List (ℕ × ℕ)) = [(0, 1459), (1459, 791), (2250, 1038), (3288, 490)] ++ [(3778, 468), (4246, 468), (4714, 385), (5099, 399)] ++ [(5498, 1028), (6526, 879), (7405, 1002), (8407, 509)] ++ [(8916, 1026), (9942, 978), (10920, 532), (11452, 469)] ++ [(11921, 488), (12409, 512), (12921, 359), (13280, 476)] ++ [(13756, 462), (14218, 1215), (15433, 868), (16301, 1063)] ++ [(17364, 604), (17968, 1014), (18982, 939), (19921, 536)] ++ [(20457, 498), (20955, 547), (21502, 418), (21920, 540)] ++ [(22460, 472), (22932, 453), (23385, 457), (23842, 500)] ++ [(24342, 440), (24782, 483), (25265, 533), (25798, 454)] ++ [(26252, 344), (26596, 357), (26953, 365), (27318, 317)] ++ [(27635, 356), (27991, 482), (28473, 476), (28949, 367)] ++ [(29316, 160)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_568_cb0, p_568_cb1, p_568_cb2, p_568_cb3, p_568_cb4, p_568_cb5, p_568_cb6, p_568_cb7, p_568_cb8, p_568_cb9, p_568_cb10, p_568_cb11, p_568_cb12, Bool.and_self])

theorem t8_shard_6_ok :
    ∀ e ∈ t8ShardEntries_6, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_6, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_568_ok

end Sweep
end KnotVolume
