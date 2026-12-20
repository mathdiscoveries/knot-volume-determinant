/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys4

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_17 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((57, 255, 16, 4), 14223, 6508)
]

def t8ShardEntries_17 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((57, 255, 16, 4), t8keys_p573, 14223, 6508)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_573_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p573 [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3] = true := by
  decide +kernel

private theorem p_573_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p573 [.cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5] = true := by
  decide +kernel

private theorem p_573_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p573 [.cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4] = true := by
  decide +kernel

private theorem p_573_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 16) bcbFloor8 (bitsOf8 16) t8Trees_57 (bitsOf8 255) (survivorCellGroups8.getD 4 []) t8keys_p573 [.cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] = true := by
  decide +kernel

private theorem p_573_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(0, 704), (704, 284), (988, 680), (1668, 709)] = true := by
  decide +kernel

private theorem p_573_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(2377, 371), (2748, 394), (3142, 303), (3445, 340)] = true := by
  decide +kernel

private theorem p_573_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(3785, 495), (4280, 687), (4967, 468), (5435, 725)] = true := by
  decide +kernel

private theorem p_573_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(6160, 436), (6596, 410), (7006, 405), (7411, 313)] = true := by
  decide +kernel

private theorem p_573_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(7724, 382), (8106, 345), (8451, 333), (8784, 388)] = true := by
  decide +kernel

private theorem p_573_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(9172, 303), (9475, 377), (9852, 402), (10254, 318)] = true := by
  decide +kernel

private theorem p_573_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(10572, 299), (10871, 301), (11172, 282), (11454, 241)] = true := by
  decide +kernel

private theorem p_573_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(11695, 300), (11995, 273), (12268, 324), (12592, 378)] = true := by
  decide +kernel

private theorem p_573_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(12970, 304), (13274, 273), (13547, 315), (13862, 308)] = true := by
  decide +kernel

private theorem p_573_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 16) bcbFloor8 t8Trees_57 (bitsOf8 255) t8keys_p573 [(14170, 53)] = true := by
  decide +kernel

private theorem p_part_573_ok :
    PartRawOK (57, 255, 16, 4) t8keys_p573 14223 6508 :=
  partRawOK_of_chunks (D := 16) (pchunks := [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3, .cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5, .cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9]) (cchunks := [(0, 704), (704, 284), (988, 680), (1668, 709), (2377, 371), (2748, 394), (3142, 303), (3445, 340), (3785, 495), (4280, 687), (4967, 468), (5435, 725), (6160, 436), (6596, 410), (7006, 405), (7411, 313), (7724, 382), (8106, 345), (8451, 333), (8784, 388), (9172, 303), (9475, 377), (9852, 402), (10254, 318), (10572, 299), (10871, 301), (11172, 282), (11454, 241), (11695, 300), (11995, 273), (12268, 324), (12592, 378), (12970, 304), (13274, 273), (13547, 315), (13862, 308), (14170, 53)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_57 t8_trees_ok.nerve_57
    (by decide +kernel)
    t8keys_shard4_ok.v_p573 t8keys_shard4_ok.l_p573 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3, .cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5, .cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4, .cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] : List PlaceChunk) = [.cells 0 9, .cells 9 3, .cells 12 8, .cells 20 3] ++ [.cells 23 1, .cells 24 3, .cells 27 1, .cells 28 1, .cells 29 5] ++ [.cells 34 10, .cells 44 3, .cells 47 2, .cells 49 1, .cells 50 4] ++ [.cells 54 2, .cells 56 16, .cells 72 9, .cells 81 9] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_573_pb0, p_573_pb1, p_573_pb2, p_573_pb3, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p573]; decide +kernel) (by
    have hsp : ([(0, 704), (704, 284), (988, 680), (1668, 709), (2377, 371), (2748, 394), (3142, 303), (3445, 340), (3785, 495), (4280, 687), (4967, 468), (5435, 725), (6160, 436), (6596, 410), (7006, 405), (7411, 313), (7724, 382), (8106, 345), (8451, 333), (8784, 388), (9172, 303), (9475, 377), (9852, 402), (10254, 318), (10572, 299), (10871, 301), (11172, 282), (11454, 241), (11695, 300), (11995, 273), (12268, 324), (12592, 378), (12970, 304), (13274, 273), (13547, 315), (13862, 308), (14170, 53)] : List (ℕ × ℕ)) = [(0, 704), (704, 284), (988, 680), (1668, 709)] ++ [(2377, 371), (2748, 394), (3142, 303), (3445, 340)] ++ [(3785, 495), (4280, 687), (4967, 468), (5435, 725)] ++ [(6160, 436), (6596, 410), (7006, 405), (7411, 313)] ++ [(7724, 382), (8106, 345), (8451, 333), (8784, 388)] ++ [(9172, 303), (9475, 377), (9852, 402), (10254, 318)] ++ [(10572, 299), (10871, 301), (11172, 282), (11454, 241)] ++ [(11695, 300), (11995, 273), (12268, 324), (12592, 378)] ++ [(12970, 304), (13274, 273), (13547, 315), (13862, 308)] ++ [(14170, 53)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_573_cb0, p_573_cb1, p_573_cb2, p_573_cb3, p_573_cb4, p_573_cb5, p_573_cb6, p_573_cb7, p_573_cb8, p_573_cb9, Bool.and_self])

theorem t8_shard_17_ok :
    ∀ e ∈ t8ShardEntries_17, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_17, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_573_ok

end Sweep
end KnotVolume
