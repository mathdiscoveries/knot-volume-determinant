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

def t8ShardMeta_10 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((46, 40, 0, 51), 17093, 8436)
]

def t8ShardEntries_10 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((46, 40, 0, 51), t8keys_p379, 17093, 8436)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_379_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_379_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_379_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_379_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_379_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_379_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_379_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_379_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_379_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_379_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_379_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] = true := by
  decide +kernel

private theorem p_379_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] = true := by
  decide +kernel

private theorem p_379_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] = true := by
  decide +kernel

private theorem p_379_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] = true := by
  decide +kernel

private theorem p_379_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 40) (survivorCellGroups8.getD 51 []) t8keys_p379 [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] = true := by
  decide +kernel

private theorem p_379_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(0, 843), (843, 361), (1204, 419), (1623, 713)] = true := by
  decide +kernel

private theorem p_379_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(2336, 752), (3088, 543), (3631, 459), (4090, 310)] = true := by
  decide +kernel

private theorem p_379_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(4400, 366), (4766, 331), (5097, 599), (5696, 718)] = true := by
  decide +kernel

private theorem p_379_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(6414, 549), (6963, 825), (7788, 429), (8217, 687)] = true := by
  decide +kernel

private theorem p_379_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(8904, 402), (9306, 314), (9620, 391), (10011, 365)] = true := by
  decide +kernel

private theorem p_379_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(10376, 385), (10761, 306), (11067, 373), (11440, 324)] = true := by
  decide +kernel

private theorem p_379_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(11764, 350), (12114, 402), (12516, 342), (12858, 366)] = true := by
  decide +kernel

private theorem p_379_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(13224, 296), (13520, 292), (13812, 242), (14054, 306)] = true := by
  decide +kernel

private theorem p_379_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(14360, 279), (14639, 293), (14932, 334), (15266, 383)] = true := by
  decide +kernel

private theorem p_379_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(15649, 329), (15978, 276), (16254, 310), (16564, 317)] = true := by
  decide +kernel

private theorem p_379_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 40) t8keys_p379 [(16881, 212)] = true := by
  decide +kernel

private theorem p_part_379_ok :
    PartRawOK (46, 40, 0, 51) t8keys_p379 17093 8436 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3]) (cchunks := [(0, 843), (843, 361), (1204, 419), (1623, 713), (2336, 752), (3088, 543), (3631, 459), (4090, 310), (4400, 366), (4766, 331), (5097, 599), (5696, 718), (6414, 549), (6963, 825), (7788, 429), (8217, 687), (8904, 402), (9306, 314), (9620, 391), (10011, 365), (10376, 385), (10761, 306), (11067, 373), (11440, 324), (11764, 350), (12114, 402), (12516, 342), (12858, 366), (13224, 296), (13520, 292), (13812, 242), (14054, 306), (14360, 279), (14639, 293), (14932, 334), (15266, 383), (15649, 329), (15978, 276), (16254, 310), (16564, 317), (16881, 212)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard6_ok.v_p379 t8keys_shard6_ok.l_p379 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] ++ [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] ++ [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] ++ [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] ++ [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_379_pb0, p_379_pb1, p_379_pb2, p_379_pb3, p_379_pb4, p_379_pb5, p_379_pb6, p_379_pb7, p_379_pb8, p_379_pb9, p_379_pb10, p_379_pb11, p_379_pb12, p_379_pb13, p_379_pb14, Bool.and_self])
    (by rw [t8keys_shard6_ok.l_p379]; decide +kernel) (by
    have hsp : ([(0, 843), (843, 361), (1204, 419), (1623, 713), (2336, 752), (3088, 543), (3631, 459), (4090, 310), (4400, 366), (4766, 331), (5097, 599), (5696, 718), (6414, 549), (6963, 825), (7788, 429), (8217, 687), (8904, 402), (9306, 314), (9620, 391), (10011, 365), (10376, 385), (10761, 306), (11067, 373), (11440, 324), (11764, 350), (12114, 402), (12516, 342), (12858, 366), (13224, 296), (13520, 292), (13812, 242), (14054, 306), (14360, 279), (14639, 293), (14932, 334), (15266, 383), (15649, 329), (15978, 276), (16254, 310), (16564, 317), (16881, 212)] : List (ℕ × ℕ)) = [(0, 843), (843, 361), (1204, 419), (1623, 713)] ++ [(2336, 752), (3088, 543), (3631, 459), (4090, 310)] ++ [(4400, 366), (4766, 331), (5097, 599), (5696, 718)] ++ [(6414, 549), (6963, 825), (7788, 429), (8217, 687)] ++ [(8904, 402), (9306, 314), (9620, 391), (10011, 365)] ++ [(10376, 385), (10761, 306), (11067, 373), (11440, 324)] ++ [(11764, 350), (12114, 402), (12516, 342), (12858, 366)] ++ [(13224, 296), (13520, 292), (13812, 242), (14054, 306)] ++ [(14360, 279), (14639, 293), (14932, 334), (15266, 383)] ++ [(15649, 329), (15978, 276), (16254, 310), (16564, 317)] ++ [(16881, 212)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_379_cb0, p_379_cb1, p_379_cb2, p_379_cb3, p_379_cb4, p_379_cb5, p_379_cb6, p_379_cb7, p_379_cb8, p_379_cb9, p_379_cb10, Bool.and_self])

theorem t8_shard_10_ok :
    ∀ e ∈ t8ShardEntries_10, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_10, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_379_ok

end Sweep
end KnotVolume
