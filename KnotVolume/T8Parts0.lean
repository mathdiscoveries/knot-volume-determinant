/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys0

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_0 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((61, 0, 0, 0), 48809, 19193)
]

def t8ShardEntries_0 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((61, 0, 0, 0), t8keys_p623, 48809, 19193)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_623_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1] = true := by
  decide +kernel

private theorem p_623_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0] = true := by
  decide +kernel

private theorem p_623_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1] = true := by
  decide +kernel

private theorem p_623_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_623_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000] = true := by
  decide +kernel

private theorem p_623_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0] = true := by
  decide +kernel

private theorem p_623_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1] = true := by
  decide +kernel

private theorem p_623_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0] = true := by
  decide +kernel

private theorem p_623_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1] = true := by
  decide +kernel

private theorem p_623_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0] = true := by
  decide +kernel

private theorem p_623_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2] = true := by
  decide +kernel

private theorem p_623_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000] = true := by
  decide +kernel

private theorem p_623_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000] = true := by
  decide +kernel

private theorem p_623_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4] = true := by
  decide +kernel

private theorem p_623_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 0) (survivorCellGroups8.getD 0 []) t8keys_p623 [.cells 94 1, .cells 95 3, .cells 98 4] = true := by
  decide +kernel

private theorem p_623_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(0, 733), (733, 571), (1304, 353), (1657, 648)] = true := by
  decide +kernel

private theorem p_623_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(2305, 654), (2959, 418), (3377, 364), (3741, 348)] = true := by
  decide +kernel

private theorem p_623_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(4089, 359), (4448, 328), (4776, 287), (5063, 425)] = true := by
  decide +kernel

private theorem p_623_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(5488, 677), (6165, 447), (6612, 328), (6940, 560)] = true := by
  decide +kernel

private theorem p_623_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(7500, 619), (8119, 633), (8752, 507), (9259, 403)] = true := by
  decide +kernel

private theorem p_623_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(9662, 359), (10021, 595), (10616, 572), (11188, 583)] = true := by
  decide +kernel

private theorem p_623_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(11771, 633), (12404, 613), (13017, 436), (13453, 394)] = true := by
  decide +kernel

private theorem p_623_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(13847, 399), (14246, 326), (14572, 410), (14982, 335)] = true := by
  decide +kernel

private theorem p_623_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(15317, 444), (15761, 348), (16109, 327), (16436, 297)] = true := by
  decide +kernel

private theorem p_623_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(16733, 410), (17143, 517), (17660, 618), (18278, 548)] = true := by
  decide +kernel

private theorem p_623_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(18826, 561), (19387, 388), (19775, 356), (20131, 625)] = true := by
  decide +kernel

private theorem p_623_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(20756, 459), (21215, 692), (21907, 461), (22368, 773)] = true := by
  decide +kernel

private theorem p_623_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(23141, 495), (23636, 406), (24042, 408), (24450, 456)] = true := by
  decide +kernel

private theorem p_623_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(24906, 669), (25575, 571), (26146, 689), (26835, 617)] = true := by
  decide +kernel

private theorem p_623_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(27452, 748), (28200, 477), (28677, 422), (29099, 432)] = true := by
  decide +kernel

private theorem p_623_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(29531, 367), (29898, 390), (30288, 412), (30700, 378)] = true := by
  decide +kernel

private theorem p_623_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(31078, 461), (31539, 346), (31885, 331), (32216, 412)] = true := by
  decide +kernel

private theorem p_623_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(32628, 419), (33047, 296), (33343, 360), (33703, 304)] = true := by
  decide +kernel

private theorem p_623_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(34007, 353), (34360, 371), (34731, 296), (35027, 302)] = true := by
  decide +kernel

private theorem p_623_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(35329, 268), (35597, 365), (35962, 297), (36259, 363)] = true := by
  decide +kernel

private theorem p_623_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(36622, 398), (37020, 321), (37341, 402), (37743, 414)] = true := by
  decide +kernel

private theorem p_623_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(38157, 324), (38481, 324), (38805, 292), (39097, 373)] = true := by
  decide +kernel

private theorem p_623_cb22 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(39470, 364), (39834, 341), (40175, 451), (40626, 346)] = true := by
  decide +kernel

private theorem p_623_cb23 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(40972, 435), (41407, 429), (41836, 330), (42166, 335)] = true := by
  decide +kernel

private theorem p_623_cb24 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(42501, 309), (42810, 256), (43066, 301), (43367, 310)] = true := by
  decide +kernel

private theorem p_623_cb25 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(43677, 308), (43985, 322), (44307, 262), (44569, 307)] = true := by
  decide +kernel

private theorem p_623_cb26 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(44876, 319), (45195, 367), (45562, 321), (45883, 369)] = true := by
  decide +kernel

private theorem p_623_cb27 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(46252, 404), (46656, 357), (47013, 401), (47414, 436)] = true := by
  decide +kernel

private theorem p_623_cb28 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 0) t8keys_p623 [(47850, 316), (48166, 355), (48521, 288)] = true := by
  decide +kernel

private theorem p_part_623_ok :
    PartRawOK (61, 0, 0, 0) t8keys_p623 48809 19193 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1, .rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0, .rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1, .cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000, .rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0, .rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1, .rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0, .cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1, .cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0, .rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2, .cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000, .rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4, .cells 94 1, .cells 95 3, .cells 98 4]) (cchunks := [(0, 733), (733, 571), (1304, 353), (1657, 648), (2305, 654), (2959, 418), (3377, 364), (3741, 348), (4089, 359), (4448, 328), (4776, 287), (5063, 425), (5488, 677), (6165, 447), (6612, 328), (6940, 560), (7500, 619), (8119, 633), (8752, 507), (9259, 403), (9662, 359), (10021, 595), (10616, 572), (11188, 583), (11771, 633), (12404, 613), (13017, 436), (13453, 394), (13847, 399), (14246, 326), (14572, 410), (14982, 335), (15317, 444), (15761, 348), (16109, 327), (16436, 297), (16733, 410), (17143, 517), (17660, 618), (18278, 548), (18826, 561), (19387, 388), (19775, 356), (20131, 625), (20756, 459), (21215, 692), (21907, 461), (22368, 773), (23141, 495), (23636, 406), (24042, 408), (24450, 456), (24906, 669), (25575, 571), (26146, 689), (26835, 617), (27452, 748), (28200, 477), (28677, 422), (29099, 432), (29531, 367), (29898, 390), (30288, 412), (30700, 378), (31078, 461), (31539, 346), (31885, 331), (32216, 412), (32628, 419), (33047, 296), (33343, 360), (33703, 304), (34007, 353), (34360, 371), (34731, 296), (35027, 302), (35329, 268), (35597, 365), (35962, 297), (36259, 363), (36622, 398), (37020, 321), (37341, 402), (37743, 414), (38157, 324), (38481, 324), (38805, 292), (39097, 373), (39470, 364), (39834, 341), (40175, 451), (40626, 346), (40972, 435), (41407, 429), (41836, 330), (42166, 335), (42501, 309), (42810, 256), (43066, 301), (43367, 310), (43677, 308), (43985, 322), (44307, 262), (44569, 307), (44876, 319), (45195, 367), (45562, 321), (45883, 369), (46252, 404), (46656, 357), (47013, 401), (47414, 436), (47850, 316), (48166, 355), (48521, 288)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard0_ok.v_p623 t8keys_shard0_ok.l_p623 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1, .rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0, .rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1, .cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000, .rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0, .rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1, .rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0, .cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1, .cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0, .rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2, .cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000, .rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4, .cells 94 1, .cells 95 3, .cells 98 4] : List PlaceChunk) = [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1] ++ [.rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0] ++ [.rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1] ++ [.cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000] ++ [.rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0] ++ [.rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1] ++ [.rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0] ++ [.cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1] ++ [.cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0] ++ [.rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2] ++ [.cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000] ++ [.rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000] ++ [.rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4] ++ [.cells 94 1, .cells 95 3, .cells 98 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_623_pb0, p_623_pb1, p_623_pb2, p_623_pb3, p_623_pb4, p_623_pb5, p_623_pb6, p_623_pb7, p_623_pb8, p_623_pb9, p_623_pb10, p_623_pb11, p_623_pb12, p_623_pb13, p_623_pb14, Bool.and_self])
    (by rw [t8keys_shard0_ok.l_p623]; decide +kernel) (by
    have hsp : ([(0, 733), (733, 571), (1304, 353), (1657, 648), (2305, 654), (2959, 418), (3377, 364), (3741, 348), (4089, 359), (4448, 328), (4776, 287), (5063, 425), (5488, 677), (6165, 447), (6612, 328), (6940, 560), (7500, 619), (8119, 633), (8752, 507), (9259, 403), (9662, 359), (10021, 595), (10616, 572), (11188, 583), (11771, 633), (12404, 613), (13017, 436), (13453, 394), (13847, 399), (14246, 326), (14572, 410), (14982, 335), (15317, 444), (15761, 348), (16109, 327), (16436, 297), (16733, 410), (17143, 517), (17660, 618), (18278, 548), (18826, 561), (19387, 388), (19775, 356), (20131, 625), (20756, 459), (21215, 692), (21907, 461), (22368, 773), (23141, 495), (23636, 406), (24042, 408), (24450, 456), (24906, 669), (25575, 571), (26146, 689), (26835, 617), (27452, 748), (28200, 477), (28677, 422), (29099, 432), (29531, 367), (29898, 390), (30288, 412), (30700, 378), (31078, 461), (31539, 346), (31885, 331), (32216, 412), (32628, 419), (33047, 296), (33343, 360), (33703, 304), (34007, 353), (34360, 371), (34731, 296), (35027, 302), (35329, 268), (35597, 365), (35962, 297), (36259, 363), (36622, 398), (37020, 321), (37341, 402), (37743, 414), (38157, 324), (38481, 324), (38805, 292), (39097, 373), (39470, 364), (39834, 341), (40175, 451), (40626, 346), (40972, 435), (41407, 429), (41836, 330), (42166, 335), (42501, 309), (42810, 256), (43066, 301), (43367, 310), (43677, 308), (43985, 322), (44307, 262), (44569, 307), (44876, 319), (45195, 367), (45562, 321), (45883, 369), (46252, 404), (46656, 357), (47013, 401), (47414, 436), (47850, 316), (48166, 355), (48521, 288)] : List (ℕ × ℕ)) = [(0, 733), (733, 571), (1304, 353), (1657, 648)] ++ [(2305, 654), (2959, 418), (3377, 364), (3741, 348)] ++ [(4089, 359), (4448, 328), (4776, 287), (5063, 425)] ++ [(5488, 677), (6165, 447), (6612, 328), (6940, 560)] ++ [(7500, 619), (8119, 633), (8752, 507), (9259, 403)] ++ [(9662, 359), (10021, 595), (10616, 572), (11188, 583)] ++ [(11771, 633), (12404, 613), (13017, 436), (13453, 394)] ++ [(13847, 399), (14246, 326), (14572, 410), (14982, 335)] ++ [(15317, 444), (15761, 348), (16109, 327), (16436, 297)] ++ [(16733, 410), (17143, 517), (17660, 618), (18278, 548)] ++ [(18826, 561), (19387, 388), (19775, 356), (20131, 625)] ++ [(20756, 459), (21215, 692), (21907, 461), (22368, 773)] ++ [(23141, 495), (23636, 406), (24042, 408), (24450, 456)] ++ [(24906, 669), (25575, 571), (26146, 689), (26835, 617)] ++ [(27452, 748), (28200, 477), (28677, 422), (29099, 432)] ++ [(29531, 367), (29898, 390), (30288, 412), (30700, 378)] ++ [(31078, 461), (31539, 346), (31885, 331), (32216, 412)] ++ [(32628, 419), (33047, 296), (33343, 360), (33703, 304)] ++ [(34007, 353), (34360, 371), (34731, 296), (35027, 302)] ++ [(35329, 268), (35597, 365), (35962, 297), (36259, 363)] ++ [(36622, 398), (37020, 321), (37341, 402), (37743, 414)] ++ [(38157, 324), (38481, 324), (38805, 292), (39097, 373)] ++ [(39470, 364), (39834, 341), (40175, 451), (40626, 346)] ++ [(40972, 435), (41407, 429), (41836, 330), (42166, 335)] ++ [(42501, 309), (42810, 256), (43066, 301), (43367, 310)] ++ [(43677, 308), (43985, 322), (44307, 262), (44569, 307)] ++ [(44876, 319), (45195, 367), (45562, 321), (45883, 369)] ++ [(46252, 404), (46656, 357), (47013, 401), (47414, 436)] ++ [(47850, 316), (48166, 355), (48521, 288)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_623_cb0, p_623_cb1, p_623_cb2, p_623_cb3, p_623_cb4, p_623_cb5, p_623_cb6, p_623_cb7, p_623_cb8, p_623_cb9, p_623_cb10, p_623_cb11, p_623_cb12, p_623_cb13, p_623_cb14, p_623_cb15, p_623_cb16, p_623_cb17, p_623_cb18, p_623_cb19, p_623_cb20, p_623_cb21, p_623_cb22, p_623_cb23, p_623_cb24, p_623_cb25, p_623_cb26, p_623_cb27, p_623_cb28, Bool.and_self])

theorem t8_shard_0_ok :
    ∀ e ∈ t8ShardEntries_0, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_0, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_623_ok

end Sweep
end KnotVolume
