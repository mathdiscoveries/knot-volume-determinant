/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys3

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_15 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((57, 254, 0, 16), 5191, 2264)
]

def t8ShardEntries_15 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((57, 254, 0, 16), t8keys_p561, 5191, 2264)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_561_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 0 4, .cells 4 1, .cells 5 1, .cells 6 3, .cells 9 4] = true := by
  decide +kernel

private theorem p_561_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 13 2, .cells 15 1, .cells 16 1, .rows 17 0 1000, .rows 17 1000 0] = true := by
  decide +kernel

private theorem p_561_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 18 0 1000, .rows 18 1000 0, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0] = true := by
  decide +kernel

private theorem p_561_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 22 0 1000, .rows 22 1000 0, .rows 23 0 1000, .rows 23 1000 0, .cells 24 3, .cells 27 1] = true := by
  decide +kernel

private theorem p_561_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 28 4, .cells 32 2, .cells 34 1, .cells 35 2] = true := by
  decide +kernel

private theorem p_561_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 37 0 1000, .rows 37 1000 0, .rows 38 0 1000, .rows 38 1000 0] = true := by
  decide +kernel

private theorem p_561_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 39 2, .rows 41 0 1000, .rows 41 1000 0, .rows 42 0 1000] = true := by
  decide +kernel

private theorem p_561_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 42 1000 1000, .rows 42 2000 0, .rows 43 0 1000, .rows 43 1000 0, .cells 44 2] = true := by
  decide +kernel

private theorem p_561_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 46 1, .rows 47 0 1000, .rows 47 1000 0, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_561_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 48 1000 0, .cells 49 1, .cells 50 4, .cells 54 2] = true := by
  decide +kernel

private theorem p_561_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 56 6, .cells 62 1, .cells 63 1, .cells 64 2] = true := by
  decide +kernel

private theorem p_561_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 66 0 1000, .rows 66 1000 0, .rows 67 0 1000, .rows 67 1000 0, .rows 68 0 1000, .rows 68 1000 0] = true := by
  decide +kernel

private theorem p_561_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.cells 69 2, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .rows 73 0 1000] = true := by
  decide +kernel

private theorem p_561_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_57 (bitsOf8 254) (survivorCellGroups8.getD 16 []) t8keys_p561 [.rows 73 1000 0, .cells 74 6] = true := by
  decide +kernel

private theorem p_561_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p561 [(0, 1178), (1178, 377), (1555, 990), (2545, 682)] = true := by
  decide +kernel

private theorem p_561_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p561 [(3227, 396), (3623, 351), (3974, 395), (4369, 309)] = true := by
  decide +kernel

private theorem p_561_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_57 (bitsOf8 254) t8keys_p561 [(4678, 313), (4991, 200)] = true := by
  decide +kernel

private theorem p_part_561_ok :
    PartRawOK (57, 254, 0, 16) t8keys_p561 5191 2264 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 4, .cells 4 1, .cells 5 1, .cells 6 3, .cells 9 4, .cells 13 2, .cells 15 1, .cells 16 1, .rows 17 0 1000, .rows 17 1000 0, .rows 18 0 1000, .rows 18 1000 0, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .rows 22 0 1000, .rows 22 1000 0, .rows 23 0 1000, .rows 23 1000 0, .cells 24 3, .cells 27 1, .cells 28 4, .cells 32 2, .cells 34 1, .cells 35 2, .rows 37 0 1000, .rows 37 1000 0, .rows 38 0 1000, .rows 38 1000 0, .cells 39 2, .rows 41 0 1000, .rows 41 1000 0, .rows 42 0 1000, .rows 42 1000 1000, .rows 42 2000 0, .rows 43 0 1000, .rows 43 1000 0, .cells 44 2, .cells 46 1, .rows 47 0 1000, .rows 47 1000 0, .rows 48 0 1000, .rows 48 1000 0, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 6, .cells 62 1, .cells 63 1, .cells 64 2, .rows 66 0 1000, .rows 66 1000 0, .rows 67 0 1000, .rows 67 1000 0, .rows 68 0 1000, .rows 68 1000 0, .cells 69 2, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .rows 73 0 1000, .rows 73 1000 0, .cells 74 6]) (cchunks := [(0, 1178), (1178, 377), (1555, 990), (2545, 682), (3227, 396), (3623, 351), (3974, 395), (4369, 309), (4678, 313), (4991, 200)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p561 t8keys_shard3_ok.l_p561 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 4, .cells 4 1, .cells 5 1, .cells 6 3, .cells 9 4, .cells 13 2, .cells 15 1, .cells 16 1, .rows 17 0 1000, .rows 17 1000 0, .rows 18 0 1000, .rows 18 1000 0, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .rows 22 0 1000, .rows 22 1000 0, .rows 23 0 1000, .rows 23 1000 0, .cells 24 3, .cells 27 1, .cells 28 4, .cells 32 2, .cells 34 1, .cells 35 2, .rows 37 0 1000, .rows 37 1000 0, .rows 38 0 1000, .rows 38 1000 0, .cells 39 2, .rows 41 0 1000, .rows 41 1000 0, .rows 42 0 1000, .rows 42 1000 1000, .rows 42 2000 0, .rows 43 0 1000, .rows 43 1000 0, .cells 44 2, .cells 46 1, .rows 47 0 1000, .rows 47 1000 0, .rows 48 0 1000, .rows 48 1000 0, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 6, .cells 62 1, .cells 63 1, .cells 64 2, .rows 66 0 1000, .rows 66 1000 0, .rows 67 0 1000, .rows 67 1000 0, .rows 68 0 1000, .rows 68 1000 0, .cells 69 2, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .rows 73 0 1000, .rows 73 1000 0, .cells 74 6] : List PlaceChunk) = [.cells 0 4, .cells 4 1, .cells 5 1, .cells 6 3, .cells 9 4] ++ [.cells 13 2, .cells 15 1, .cells 16 1, .rows 17 0 1000, .rows 17 1000 0] ++ [.rows 18 0 1000, .rows 18 1000 0, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0] ++ [.rows 22 0 1000, .rows 22 1000 0, .rows 23 0 1000, .rows 23 1000 0, .cells 24 3, .cells 27 1] ++ [.cells 28 4, .cells 32 2, .cells 34 1, .cells 35 2] ++ [.rows 37 0 1000, .rows 37 1000 0, .rows 38 0 1000, .rows 38 1000 0] ++ [.cells 39 2, .rows 41 0 1000, .rows 41 1000 0, .rows 42 0 1000] ++ [.rows 42 1000 1000, .rows 42 2000 0, .rows 43 0 1000, .rows 43 1000 0, .cells 44 2] ++ [.cells 46 1, .rows 47 0 1000, .rows 47 1000 0, .rows 48 0 1000] ++ [.rows 48 1000 0, .cells 49 1, .cells 50 4, .cells 54 2] ++ [.cells 56 6, .cells 62 1, .cells 63 1, .cells 64 2] ++ [.rows 66 0 1000, .rows 66 1000 0, .rows 67 0 1000, .rows 67 1000 0, .rows 68 0 1000, .rows 68 1000 0] ++ [.cells 69 2, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .rows 73 0 1000] ++ [.rows 73 1000 0, .cells 74 6] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_561_pb0, p_561_pb1, p_561_pb2, p_561_pb3, p_561_pb4, p_561_pb5, p_561_pb6, p_561_pb7, p_561_pb8, p_561_pb9, p_561_pb10, p_561_pb11, p_561_pb12, p_561_pb13, Bool.and_self])
    (by rw [t8keys_shard3_ok.l_p561]; decide +kernel) (by
    have hsp : ([(0, 1178), (1178, 377), (1555, 990), (2545, 682), (3227, 396), (3623, 351), (3974, 395), (4369, 309), (4678, 313), (4991, 200)] : List (ℕ × ℕ)) = [(0, 1178), (1178, 377), (1555, 990), (2545, 682)] ++ [(3227, 396), (3623, 351), (3974, 395), (4369, 309)] ++ [(4678, 313), (4991, 200)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_561_cb0, p_561_cb1, p_561_cb2, Bool.and_self])

theorem t8_shard_15_ok :
    ∀ e ∈ t8ShardEntries_15, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_15, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_561_ok

end Sweep
end KnotVolume
