/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys5

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_12 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((21, 48, 0, 20), 8637, 888)
]

def t8ShardEntries_12 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((21, 48, 0, 20), t8keys_p62, 8637, 888)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_62_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 1] = true := by
  decide +kernel

private theorem p_62_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 12 3, .cells 15 4, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .cells 22 1] = true := by
  decide +kernel

private theorem p_62_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 23 1, .rows 24 0 1000, .rows 24 1000 0, .rows 25 0 1000, .rows 25 1000 0] = true := by
  decide +kernel

private theorem p_62_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 26 2, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0] = true := by
  decide +kernel

private theorem p_62_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 30 0 1000, .rows 30 1000 0, .cells 31 3, .cells 34 1, .cells 35 4, .cells 39 3] = true := by
  decide +kernel

private theorem p_62_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 42 1, .cells 43 2, .rows 45 0 1000, .rows 45 1000 0] = true := by
  decide +kernel

private theorem p_62_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 46 0 1000, .rows 46 1000 0, .cells 47 2, .rows 49 0 1000] = true := by
  decide +kernel

private theorem p_62_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 49 1000 0, .rows 50 0 1000, .rows 50 1000 1000, .rows 50 2000 0] = true := by
  decide +kernel

private theorem p_62_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 51 0 1000, .rows 51 1000 0, .cells 52 2, .cells 54 1] = true := by
  decide +kernel

private theorem p_62_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 55 0 1000, .rows 55 1000 0, .rows 56 0 1000, .rows 56 1000 0] = true := by
  decide +kernel

private theorem p_62_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 57 2, .cells 59 5, .cells 64 3, .cells 67 1] = true := by
  decide +kernel

private theorem p_62_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.cells 68 1, .cells 69 2, .rows 71 0 1000, .rows 71 1000 0, .rows 72 0 1000] = true := by
  decide +kernel

private theorem p_62_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 0) t8Trees_21 (bitsOf8 48) (survivorCellGroups8.getD 20 []) t8keys_p62 [.rows 72 1000 0, .cells 73 4] = true := by
  decide +kernel

private theorem p_62_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 48) t8keys_p62 [(0, 866), (866, 602), (1468, 778), (2246, 686)] = true := by
  decide +kernel

private theorem p_62_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 48) t8keys_p62 [(2932, 389), (3321, 804), (4125, 869), (4994, 737)] = true := by
  decide +kernel

private theorem p_62_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 48) t8keys_p62 [(5731, 419), (6150, 386), (6536, 394), (6930, 400)] = true := by
  decide +kernel

private theorem p_62_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_21 (bitsOf8 48) t8keys_p62 [(7330, 354), (7684, 339), (8023, 386), (8409, 228)] = true := by
  decide +kernel

private theorem p_part_62_ok :
    PartRawOK (21, 48, 0, 20) t8keys_p62 8637 888 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 1, .cells 12 3, .cells 15 4, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .cells 22 1, .cells 23 1, .rows 24 0 1000, .rows 24 1000 0, .rows 25 0 1000, .rows 25 1000 0, .cells 26 2, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0, .cells 31 3, .cells 34 1, .cells 35 4, .cells 39 3, .cells 42 1, .cells 43 2, .rows 45 0 1000, .rows 45 1000 0, .rows 46 0 1000, .rows 46 1000 0, .cells 47 2, .rows 49 0 1000, .rows 49 1000 0, .rows 50 0 1000, .rows 50 1000 1000, .rows 50 2000 0, .rows 51 0 1000, .rows 51 1000 0, .cells 52 2, .cells 54 1, .rows 55 0 1000, .rows 55 1000 0, .rows 56 0 1000, .rows 56 1000 0, .cells 57 2, .cells 59 5, .cells 64 3, .cells 67 1, .cells 68 1, .cells 69 2, .rows 71 0 1000, .rows 71 1000 0, .rows 72 0 1000, .rows 72 1000 0, .cells 73 4]) (cchunks := [(0, 866), (866, 602), (1468, 778), (2246, 686), (2932, 389), (3321, 804), (4125, 869), (4994, 737), (5731, 419), (6150, 386), (6536, 394), (6930, 400), (7330, 354), (7684, 339), (8023, 386), (8409, 228)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_21 t8_trees_ok.nerve_21
    (by decide +kernel)
    t8keys_shard5_ok.v_p62 t8keys_shard5_ok.l_p62 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 1, .cells 12 3, .cells 15 4, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .cells 22 1, .cells 23 1, .rows 24 0 1000, .rows 24 1000 0, .rows 25 0 1000, .rows 25 1000 0, .cells 26 2, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .rows 30 0 1000, .rows 30 1000 0, .cells 31 3, .cells 34 1, .cells 35 4, .cells 39 3, .cells 42 1, .cells 43 2, .rows 45 0 1000, .rows 45 1000 0, .rows 46 0 1000, .rows 46 1000 0, .cells 47 2, .rows 49 0 1000, .rows 49 1000 0, .rows 50 0 1000, .rows 50 1000 1000, .rows 50 2000 0, .rows 51 0 1000, .rows 51 1000 0, .cells 52 2, .cells 54 1, .rows 55 0 1000, .rows 55 1000 0, .rows 56 0 1000, .rows 56 1000 0, .cells 57 2, .cells 59 5, .cells 64 3, .cells 67 1, .cells 68 1, .cells 69 2, .rows 71 0 1000, .rows 71 1000 0, .rows 72 0 1000, .rows 72 1000 0, .cells 73 4] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 1] ++ [.cells 12 3, .cells 15 4, .cells 19 2, .rows 21 0 1000, .rows 21 1000 0, .cells 22 1] ++ [.cells 23 1, .rows 24 0 1000, .rows 24 1000 0, .rows 25 0 1000, .rows 25 1000 0] ++ [.cells 26 2, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0] ++ [.rows 30 0 1000, .rows 30 1000 0, .cells 31 3, .cells 34 1, .cells 35 4, .cells 39 3] ++ [.cells 42 1, .cells 43 2, .rows 45 0 1000, .rows 45 1000 0] ++ [.rows 46 0 1000, .rows 46 1000 0, .cells 47 2, .rows 49 0 1000] ++ [.rows 49 1000 0, .rows 50 0 1000, .rows 50 1000 1000, .rows 50 2000 0] ++ [.rows 51 0 1000, .rows 51 1000 0, .cells 52 2, .cells 54 1] ++ [.rows 55 0 1000, .rows 55 1000 0, .rows 56 0 1000, .rows 56 1000 0] ++ [.cells 57 2, .cells 59 5, .cells 64 3, .cells 67 1] ++ [.cells 68 1, .cells 69 2, .rows 71 0 1000, .rows 71 1000 0, .rows 72 0 1000] ++ [.rows 72 1000 0, .cells 73 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_62_pb0, p_62_pb1, p_62_pb2, p_62_pb3, p_62_pb4, p_62_pb5, p_62_pb6, p_62_pb7, p_62_pb8, p_62_pb9, p_62_pb10, p_62_pb11, p_62_pb12, Bool.and_self])
    (by rw [t8keys_shard5_ok.l_p62]; decide +kernel) (by
    have hsp : ([(0, 866), (866, 602), (1468, 778), (2246, 686), (2932, 389), (3321, 804), (4125, 869), (4994, 737), (5731, 419), (6150, 386), (6536, 394), (6930, 400), (7330, 354), (7684, 339), (8023, 386), (8409, 228)] : List (ℕ × ℕ)) = [(0, 866), (866, 602), (1468, 778), (2246, 686)] ++ [(2932, 389), (3321, 804), (4125, 869), (4994, 737)] ++ [(5731, 419), (6150, 386), (6536, 394), (6930, 400)] ++ [(7330, 354), (7684, 339), (8023, 386), (8409, 228)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_62_cb0, p_62_cb1, p_62_cb2, p_62_cb3, Bool.and_self])

theorem t8_shard_12_ok :
    ∀ e ∈ t8ShardEntries_12, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_12, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_62_ok

end Sweep
end KnotVolume
