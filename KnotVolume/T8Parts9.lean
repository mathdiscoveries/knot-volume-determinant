/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys2

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_9 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((46, 48, 0, 51), 17093, 8436)
]

def t8ShardEntries_9 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((46, 48, 0, 51), t8keys_p387, 17093, 8436)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_387_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_387_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_387_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_387_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_387_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_387_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_387_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_387_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_387_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_387_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_387_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] = true := by
  decide +kernel

private theorem p_387_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] = true := by
  decide +kernel

private theorem p_387_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] = true := by
  decide +kernel

private theorem p_387_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] = true := by
  decide +kernel

private theorem p_387_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 15) bcbFloor8 (bitsOf8 0) t8Trees_46 (bitsOf8 48) (survivorCellGroups8.getD 51 []) t8keys_p387 [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] = true := by
  decide +kernel

private theorem p_387_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(0, 817), (817, 379), (1196, 382), (1578, 737)] = true := by
  decide +kernel

private theorem p_387_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(2315, 619), (2934, 641), (3575, 496), (4071, 303)] = true := by
  decide +kernel

private theorem p_387_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(4374, 391), (4765, 331), (5096, 579), (5675, 590)] = true := by
  decide +kernel

private theorem p_387_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(6265, 679), (6944, 671), (7615, 525), (8140, 760)] = true := by
  decide +kernel

private theorem p_387_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(8900, 358), (9258, 337), (9595, 416), (10011, 368)] = true := by
  decide +kernel

private theorem p_387_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(10379, 388), (10767, 302), (11069, 364), (11433, 290)] = true := by
  decide +kernel

private theorem p_387_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(11723, 392), (12115, 382), (12497, 309), (12806, 419)] = true := by
  decide +kernel

private theorem p_387_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(13225, 295), (13520, 256), (13776, 275), (14051, 308)] = true := by
  decide +kernel

private theorem p_387_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(14359, 280), (14639, 291), (14930, 338), (15268, 368)] = true := by
  decide +kernel

private theorem p_387_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(15636, 344), (15980, 276), (16256, 311), (16567, 317)] = true := by
  decide +kernel

private theorem p_387_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 15) bcbFloor8 t8Trees_46 (bitsOf8 48) t8keys_p387 [(16884, 209)] = true := by
  decide +kernel

private theorem p_part_387_ok :
    PartRawOK (46, 48, 0, 51) t8keys_p387 17093 8436 :=
  partRawOK_of_chunks (D := 15) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3]) (cchunks := [(0, 817), (817, 379), (1196, 382), (1578, 737), (2315, 619), (2934, 641), (3575, 496), (4071, 303), (4374, 391), (4765, 331), (5096, 579), (5675, 590), (6265, 679), (6944, 671), (7615, 525), (8140, 760), (8900, 358), (9258, 337), (9595, 416), (10011, 368), (10379, 388), (10767, 302), (11069, 364), (11433, 290), (11723, 392), (12115, 382), (12497, 309), (12806, 419), (13225, 295), (13520, 256), (13776, 275), (14051, 308), (14359, 280), (14639, 291), (14930, 338), (15268, 368), (15636, 344), (15980, 276), (16256, 311), (16567, 317), (16884, 209)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_46 t8_trees_ok.nerve_46
    (by decide +kernel)
    t8keys_shard2_ok.v_p387 t8keys_shard2_ok.l_p387 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1, .cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2, .cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000, .rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 6, .cells 69 1] ++ [.cells 70 1, .cells 71 1, .cells 72 2, .rows 74 0 1000, .rows 74 1000 0] ++ [.rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .cells 77 2] ++ [.cells 79 1, .rows 80 0 1000, .rows 80 1000 0, .rows 81 0 1000] ++ [.rows 81 1000 0, .cells 82 2, .cells 84 5, .cells 89 3] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_387_pb0, p_387_pb1, p_387_pb2, p_387_pb3, p_387_pb4, p_387_pb5, p_387_pb6, p_387_pb7, p_387_pb8, p_387_pb9, p_387_pb10, p_387_pb11, p_387_pb12, p_387_pb13, p_387_pb14, Bool.and_self])
    (by rw [t8keys_shard2_ok.l_p387]; decide +kernel) (by
    have hsp : ([(0, 817), (817, 379), (1196, 382), (1578, 737), (2315, 619), (2934, 641), (3575, 496), (4071, 303), (4374, 391), (4765, 331), (5096, 579), (5675, 590), (6265, 679), (6944, 671), (7615, 525), (8140, 760), (8900, 358), (9258, 337), (9595, 416), (10011, 368), (10379, 388), (10767, 302), (11069, 364), (11433, 290), (11723, 392), (12115, 382), (12497, 309), (12806, 419), (13225, 295), (13520, 256), (13776, 275), (14051, 308), (14359, 280), (14639, 291), (14930, 338), (15268, 368), (15636, 344), (15980, 276), (16256, 311), (16567, 317), (16884, 209)] : List (ℕ × ℕ)) = [(0, 817), (817, 379), (1196, 382), (1578, 737)] ++ [(2315, 619), (2934, 641), (3575, 496), (4071, 303)] ++ [(4374, 391), (4765, 331), (5096, 579), (5675, 590)] ++ [(6265, 679), (6944, 671), (7615, 525), (8140, 760)] ++ [(8900, 358), (9258, 337), (9595, 416), (10011, 368)] ++ [(10379, 388), (10767, 302), (11069, 364), (11433, 290)] ++ [(11723, 392), (12115, 382), (12497, 309), (12806, 419)] ++ [(13225, 295), (13520, 256), (13776, 275), (14051, 308)] ++ [(14359, 280), (14639, 291), (14930, 338), (15268, 368)] ++ [(15636, 344), (15980, 276), (16256, 311), (16567, 317)] ++ [(16884, 209)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_387_cb0, p_387_cb1, p_387_cb2, p_387_cb3, p_387_cb4, p_387_cb5, p_387_cb6, p_387_cb7, p_387_cb8, p_387_cb9, p_387_cb10, Bool.and_self])

theorem t8_shard_9_ok :
    ∀ e ∈ t8ShardEntries_9, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_9, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_387_ok

end Sweep
end KnotVolume
