/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys7

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_7 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((46, 9, 0, 51), 17093, 8436)
]

def t8ShardEntries_7 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((46, 9, 0, 51), t8keys_p366, 17093, 8436)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_366_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_366_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_366_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_366_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_366_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_366_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_366_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_366_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_366_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_366_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_366_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] = true := by
  decide +kernel

private theorem p_366_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] = true := by
  decide +kernel

private theorem p_366_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] = true := by
  decide +kernel

private theorem p_366_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] = true := by
  decide +kernel

private theorem p_366_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 9) (survivorCellGroups8.getD 51 []) t8keys_p366 [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] = true := by
  decide +kernel

private theorem p_366_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(0, 885), (885, 339), (1224, 468), (1692, 735)] = true := by
  decide +kernel

private theorem p_366_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(2427, 879), (3306, 405), (3711, 414), (4125, 321)] = true := by
  decide +kernel

private theorem p_366_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(4446, 328), (4774, 326), (5100, 652), (5752, 886)] = true := by
  decide +kernel

private theorem p_366_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(6638, 403), (7041, 970), (8011, 471), (8482, 425)] = true := by
  decide +kernel

private theorem p_366_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(8907, 435), (9342, 333), (9675, 346), (10021, 371)] = true := by
  decide +kernel

private theorem p_366_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(10392, 371), (10763, 318), (11081, 389), (11470, 337)] = true := by
  decide +kernel

private theorem p_366_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(11807, 319), (12126, 408), (12534, 390), (12924, 310)] = true := by
  decide +kernel

private theorem p_366_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(13234, 302), (13536, 308), (13844, 249), (14093, 269)] = true := by
  decide +kernel

private theorem p_366_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(14362, 278), (14640, 298), (14938, 341), (15279, 395)] = true := by
  decide +kernel

private theorem p_366_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(15674, 308), (15982, 275), (16257, 313), (16570, 316)] = true := by
  decide +kernel

private theorem p_366_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 9) t8keys_p366 [(16886, 207)] = true := by
  decide +kernel

private theorem p_part_366_ok :
    PartRawOK (46, 9, 0, 51) t8keys_p366 17093 8436 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3]) (cchunks := [(0, 885), (885, 339), (1224, 468), (1692, 735), (2427, 879), (3306, 405), (3711, 414), (4125, 321), (4446, 328), (4774, 326), (5100, 652), (5752, 886), (6638, 403), (7041, 970), (8011, 471), (8482, 425), (8907, 435), (9342, 333), (9675, 346), (10021, 371), (10392, 371), (10763, 318), (11081, 389), (11470, 337), (11807, 319), (12126, 408), (12534, 390), (12924, 310), (13234, 302), (13536, 308), (13844, 249), (14093, 269), (14362, 278), (14640, 298), (14938, 341), (15279, 395), (15674, 308), (15982, 275), (16257, 313), (16570, 316), (16886, 207)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p366 t8keys_shard7_ok.l_p366 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] ++ [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] ++ [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] ++ [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] ++ [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_366_pb0, p_366_pb1, p_366_pb2, p_366_pb3, p_366_pb4, p_366_pb5, p_366_pb6, p_366_pb7, p_366_pb8, p_366_pb9, p_366_pb10, p_366_pb11, p_366_pb12, p_366_pb13, p_366_pb14, Bool.and_self])
    (by rw [t8keys_shard7_ok.l_p366]; decide +kernel) (by
    have hsp : ([(0, 885), (885, 339), (1224, 468), (1692, 735), (2427, 879), (3306, 405), (3711, 414), (4125, 321), (4446, 328), (4774, 326), (5100, 652), (5752, 886), (6638, 403), (7041, 970), (8011, 471), (8482, 425), (8907, 435), (9342, 333), (9675, 346), (10021, 371), (10392, 371), (10763, 318), (11081, 389), (11470, 337), (11807, 319), (12126, 408), (12534, 390), (12924, 310), (13234, 302), (13536, 308), (13844, 249), (14093, 269), (14362, 278), (14640, 298), (14938, 341), (15279, 395), (15674, 308), (15982, 275), (16257, 313), (16570, 316), (16886, 207)] : List (ℕ × ℕ)) = [(0, 885), (885, 339), (1224, 468), (1692, 735)] ++ [(2427, 879), (3306, 405), (3711, 414), (4125, 321)] ++ [(4446, 328), (4774, 326), (5100, 652), (5752, 886)] ++ [(6638, 403), (7041, 970), (8011, 471), (8482, 425)] ++ [(8907, 435), (9342, 333), (9675, 346), (10021, 371)] ++ [(10392, 371), (10763, 318), (11081, 389), (11470, 337)] ++ [(11807, 319), (12126, 408), (12534, 390), (12924, 310)] ++ [(13234, 302), (13536, 308), (13844, 249), (14093, 269)] ++ [(14362, 278), (14640, 298), (14938, 341), (15279, 395)] ++ [(15674, 308), (15982, 275), (16257, 313), (16570, 316)] ++ [(16886, 207)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_366_cb0, p_366_cb1, p_366_cb2, p_366_cb3, p_366_cb4, p_366_cb5, p_366_cb6, p_366_cb7, p_366_cb8, p_366_cb9, p_366_cb10, Bool.and_self])

theorem t8_shard_7_ok :
    ∀ e ∈ t8ShardEntries_7, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_7, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_366_ok

end Sweep
end KnotVolume
