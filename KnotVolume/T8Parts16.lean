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

def t8ShardMeta_16 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((57, 255, 1, 4), 14223, 6508)
]

def t8ShardEntries_16 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((57, 255, 1, 4), t8keys_p569, 14223, 6508)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_569_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p569 [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3] = true := by
  decide +kernel

private theorem p_569_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p569 [.cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5] = true := by
  decide +kernel

private theorem p_569_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p569 [.cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4] = true := by
  decide +kernel

private theorem p_569_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 1) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p569 [.cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] = true := by
  decide +kernel

private theorem p_569_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(0, 694), (694, 295), (989, 677), (1666, 689)] = true := by
  decide +kernel

private theorem p_569_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(2355, 395), (2750, 390), (3140, 306), (3446, 339)] = true := by
  decide +kernel

private theorem p_569_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(3785, 496), (4281, 686), (4967, 469), (5436, 725)] = true := by
  decide +kernel

private theorem p_569_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(6161, 438), (6599, 395), (6994, 414), (7408, 308)] = true := by
  decide +kernel

private theorem p_569_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(7716, 391), (8107, 344), (8451, 332), (8783, 371)] = true := by
  decide +kernel

private theorem p_569_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(9154, 321), (9475, 350), (9825, 430), (10255, 309)] = true := by
  decide +kernel

private theorem p_569_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(10564, 304), (10868, 298), (11166, 277), (11443, 254)] = true := by
  decide +kernel

private theorem p_569_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(11697, 300), (11997, 272), (12269, 318), (12587, 383)] = true := by
  decide +kernel

private theorem p_569_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(12970, 301), (13271, 275), (13546, 314), (13860, 311)] = true := by
  decide +kernel

private theorem p_569_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p569 [(14171, 52)] = true := by
  decide +kernel

private theorem p_part_569_ok :
    PartRawOK (57, 255, 1, 4) t8keys_p569 14223 6508 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3, .cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5, .cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9]) (cchunks := [(0, 694), (694, 295), (989, 677), (1666, 689), (2355, 395), (2750, 390), (3140, 306), (3446, 339), (3785, 496), (4281, 686), (4967, 469), (5436, 725), (6161, 438), (6599, 395), (6994, 414), (7408, 308), (7716, 391), (8107, 344), (8451, 332), (8783, 371), (9154, 321), (9475, 350), (9825, 430), (10255, 309), (10564, 304), (10868, 298), (11166, 277), (11443, 254), (11697, 300), (11997, 272), (12269, 318), (12587, 383), (12970, 301), (13271, 275), (13546, 314), (13860, 311), (14171, 52)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard3_ok.v_p569 t8keys_shard3_ok.l_p569 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3, .cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5, .cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] : List PlaceChunk) = [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3] ++ [.cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5] ++ [.cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4] ++ [.cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_569_pb0, p_569_pb1, p_569_pb2, p_569_pb3, Bool.and_self])
    (by rw [t8keys_shard3_ok.l_p569]; decide +kernel) (by
    have hsp : ([(0, 694), (694, 295), (989, 677), (1666, 689), (2355, 395), (2750, 390), (3140, 306), (3446, 339), (3785, 496), (4281, 686), (4967, 469), (5436, 725), (6161, 438), (6599, 395), (6994, 414), (7408, 308), (7716, 391), (8107, 344), (8451, 332), (8783, 371), (9154, 321), (9475, 350), (9825, 430), (10255, 309), (10564, 304), (10868, 298), (11166, 277), (11443, 254), (11697, 300), (11997, 272), (12269, 318), (12587, 383), (12970, 301), (13271, 275), (13546, 314), (13860, 311), (14171, 52)] : List (ℕ × ℕ)) = [(0, 694), (694, 295), (989, 677), (1666, 689)] ++ [(2355, 395), (2750, 390), (3140, 306), (3446, 339)] ++ [(3785, 496), (4281, 686), (4967, 469), (5436, 725)] ++ [(6161, 438), (6599, 395), (6994, 414), (7408, 308)] ++ [(7716, 391), (8107, 344), (8451, 332), (8783, 371)] ++ [(9154, 321), (9475, 350), (9825, 430), (10255, 309)] ++ [(10564, 304), (10868, 298), (11166, 277), (11443, 254)] ++ [(11697, 300), (11997, 272), (12269, 318), (12587, 383)] ++ [(12970, 301), (13271, 275), (13546, 314), (13860, 311)] ++ [(14171, 52)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_569_cb0, p_569_cb1, p_569_cb2, p_569_cb3, p_569_cb4, p_569_cb5, p_569_cb6, p_569_cb7, p_569_cb8, p_569_cb9, Bool.and_self])

theorem t8_shard_16_ok :
    ∀ e ∈ t8ShardEntries_16, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_16, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_569_ok

end Sweep
end KnotVolume
