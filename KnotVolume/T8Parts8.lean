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

def t8ShardMeta_8 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((46, 17, 0, 51), 17093, 8436)
]

def t8ShardEntries_8 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((46, 17, 0, 51), t8keys_p371, 17093, 8436)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_371_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_371_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_371_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_371_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_371_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_371_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_371_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_371_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_371_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_371_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_371_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] = true := by
  decide +kernel

private theorem p_371_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] = true := by
  decide +kernel

private theorem p_371_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] = true := by
  decide +kernel

private theorem p_371_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] = true := by
  decide +kernel

private theorem p_371_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 17) (survivorCellGroups8.getD 51 []) t8keys_p371 [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] = true := by
  decide +kernel

private theorem p_371_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(0, 884), (884, 334), (1218, 472), (1690, 735)] = true := by
  decide +kernel

private theorem p_371_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(2425, 880), (3305, 405), (3710, 399), (4109, 327)] = true := by
  decide +kernel

private theorem p_371_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(4436, 336), (4772, 327), (5099, 651), (5750, 885)] = true := by
  decide +kernel

private theorem p_371_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(6635, 405), (7040, 884), (7924, 558), (8482, 427)] = true := by
  decide +kernel

private theorem p_371_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(8909, 416), (9325, 346), (9671, 348), (10019, 374)] = true := by
  decide +kernel

private theorem p_371_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(10393, 372), (10765, 315), (11080, 387), (11467, 331)] = true := by
  decide +kernel

private theorem p_371_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(11798, 323), (12121, 417), (12538, 376), (12914, 319)] = true := by
  decide +kernel

private theorem p_371_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(13233, 295), (13528, 316), (13844, 249), (14093, 270)] = true := by
  decide +kernel

private theorem p_371_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(14363, 278), (14641, 298), (14939, 341), (15280, 394)] = true := by
  decide +kernel

private theorem p_371_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(15674, 310), (15984, 274), (16258, 312), (16570, 317)] = true := by
  decide +kernel

private theorem p_371_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 17) t8keys_p371 [(16887, 206)] = true := by
  decide +kernel

private theorem p_part_371_ok :
    PartRawOK (46, 17, 0, 51) t8keys_p371 17093 8436 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3]) (cchunks := [(0, 884), (884, 334), (1218, 472), (1690, 735), (2425, 880), (3305, 405), (3710, 399), (4109, 327), (4436, 336), (4772, 327), (5099, 651), (5750, 885), (6635, 405), (7040, 884), (7924, 558), (8482, 427), (8909, 416), (9325, 346), (9671, 348), (10019, 374), (10393, 372), (10765, 315), (11080, 387), (11467, 331), (11798, 323), (12121, 417), (12538, 376), (12914, 319), (13233, 295), (13528, 316), (13844, 249), (14093, 270), (14363, 278), (14641, 298), (14939, 341), (15280, 394), (15674, 310), (15984, 274), (16258, 312), (16570, 317), (16887, 206)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard7_ok.v_p371 t8keys_shard7_ok.l_p371 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] ++ [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] ++ [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] ++ [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] ++ [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_371_pb0, p_371_pb1, p_371_pb2, p_371_pb3, p_371_pb4, p_371_pb5, p_371_pb6, p_371_pb7, p_371_pb8, p_371_pb9, p_371_pb10, p_371_pb11, p_371_pb12, p_371_pb13, p_371_pb14, Bool.and_self])
    (by rw [t8keys_shard7_ok.l_p371]; decide +kernel) (by
    have hsp : ([(0, 884), (884, 334), (1218, 472), (1690, 735), (2425, 880), (3305, 405), (3710, 399), (4109, 327), (4436, 336), (4772, 327), (5099, 651), (5750, 885), (6635, 405), (7040, 884), (7924, 558), (8482, 427), (8909, 416), (9325, 346), (9671, 348), (10019, 374), (10393, 372), (10765, 315), (11080, 387), (11467, 331), (11798, 323), (12121, 417), (12538, 376), (12914, 319), (13233, 295), (13528, 316), (13844, 249), (14093, 270), (14363, 278), (14641, 298), (14939, 341), (15280, 394), (15674, 310), (15984, 274), (16258, 312), (16570, 317), (16887, 206)] : List (ℕ × ℕ)) = [(0, 884), (884, 334), (1218, 472), (1690, 735)] ++ [(2425, 880), (3305, 405), (3710, 399), (4109, 327)] ++ [(4436, 336), (4772, 327), (5099, 651), (5750, 885)] ++ [(6635, 405), (7040, 884), (7924, 558), (8482, 427)] ++ [(8909, 416), (9325, 346), (9671, 348), (10019, 374)] ++ [(10393, 372), (10765, 315), (11080, 387), (11467, 331)] ++ [(11798, 323), (12121, 417), (12538, 376), (12914, 319)] ++ [(13233, 295), (13528, 316), (13844, 249), (14093, 270)] ++ [(14363, 278), (14641, 298), (14939, 341), (15280, 394)] ++ [(15674, 310), (15984, 274), (16258, 312), (16570, 317)] ++ [(16887, 206)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_371_cb0, p_371_cb1, p_371_cb2, p_371_cb3, p_371_cb4, p_371_cb5, p_371_cb6, p_371_cb7, p_371_cb8, p_371_cb9, p_371_cb10, Bool.and_self])

theorem t8_shard_8_ok :
    ∀ e ∈ t8ShardEntries_8, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_8, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_371_ok

end Sweep
end KnotVolume
