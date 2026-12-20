/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.T8Core
public import KnotVolume.T8Trees
public import KnotVolume.T8Keys1

@[expose] public section

namespace KnotVolume
namespace Sweep

def t8ShardMeta_1 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((61, 255, 0, 0), 48809, 19193)
]

def t8ShardEntries_1 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((61, 255, 0, 0), t8keys_p694, 48809, 19193)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_694_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1] = true := by
  decide +kernel

private theorem p_694_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0] = true := by
  decide +kernel

private theorem p_694_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1] = true := by
  decide +kernel

private theorem p_694_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_694_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000] = true := by
  decide +kernel

private theorem p_694_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0] = true := by
  decide +kernel

private theorem p_694_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1] = true := by
  decide +kernel

private theorem p_694_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0] = true := by
  decide +kernel

private theorem p_694_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1] = true := by
  decide +kernel

private theorem p_694_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0] = true := by
  decide +kernel

private theorem p_694_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2] = true := by
  decide +kernel

private theorem p_694_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000] = true := by
  decide +kernel

private theorem p_694_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000] = true := by
  decide +kernel

private theorem p_694_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4] = true := by
  decide +kernel

private theorem p_694_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_61 (bitsOf8 255) (survivorCellGroups8.getD 0 []) t8keys_p694 [.cells 94 1, .cells 95 3, .cells 98 4] = true := by
  decide +kernel

private theorem p_694_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(0, 752), (752, 630), (1382, 361), (1743, 330)] = true := by
  decide +kernel

private theorem p_694_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(2073, 733), (2806, 675), (3481, 482), (3963, 371)] = true := by
  decide +kernel

private theorem p_694_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(4334, 370), (4704, 363), (5067, 350), (5417, 329)] = true := by
  decide +kernel

private theorem p_694_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(5746, 376), (6122, 366), (6488, 283), (6771, 297)] = true := by
  decide +kernel

private theorem p_694_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(7068, 273), (7341, 284), (7625, 338), (7963, 332)] = true := by
  decide +kernel

private theorem p_694_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(8295, 511), (8806, 589), (9395, 345), (9740, 636)] = true := by
  decide +kernel

private theorem p_694_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(10376, 592), (10968, 679), (11647, 406), (12053, 411)] = true := by
  decide +kernel

private theorem p_694_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(12464, 339), (12803, 589), (13392, 596), (13988, 582)] = true := by
  decide +kernel

private theorem p_694_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(14570, 670), (15240, 643), (15883, 408), (16291, 432)] = true := by
  decide +kernel

private theorem p_694_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(16723, 379), (17102, 420), (17522, 369), (17891, 362)] = true := by
  decide +kernel

private theorem p_694_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(18253, 389), (18642, 357), (18999, 409), (19408, 405)] = true := by
  decide +kernel

private theorem p_694_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(19813, 310), (20123, 307), (20430, 309), (20739, 311)] = true := by
  decide +kernel

private theorem p_694_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(21050, 373), (21423, 414), (21837, 327), (22164, 589)] = true := by
  decide +kernel

private theorem p_694_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(22753, 658), (23411, 480), (23891, 378), (24269, 580)] = true := by
  decide +kernel

private theorem p_694_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(24849, 717), (25566, 548), (26114, 723), (26837, 434)] = true := by
  decide +kernel

private theorem p_694_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(27271, 439), (27710, 365), (28075, 683), (28758, 578)] = true := by
  decide +kernel

private theorem p_694_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(29336, 705), (30041, 677), (30718, 716), (31434, 443)] = true := by
  decide +kernel

private theorem p_694_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(31877, 453), (32330, 462), (32792, 388), (33180, 360)] = true := by
  decide +kernel

private theorem p_694_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(33540, 446), (33986, 363), (34349, 444), (34793, 416)] = true := by
  decide +kernel

private theorem p_694_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(35209, 320), (35529, 323), (35852, 361), (36213, 430)] = true := by
  decide +kernel

private theorem p_694_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(36643, 417), (37060, 361), (37421, 355), (37776, 354)] = true := by
  decide +kernel

private theorem p_694_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(38130, 295), (38425, 320), (38745, 353), (39098, 380)] = true := by
  decide +kernel

private theorem p_694_cb22 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(39478, 383), (39861, 418), (40279, 308), (40587, 324)] = true := by
  decide +kernel

private theorem p_694_cb23 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(40911, 316), (41227, 381), (41608, 398), (42006, 403)] = true := by
  decide +kernel

private theorem p_694_cb24 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(42409, 406), (42815, 453), (43268, 326), (43594, 328)] = true := by
  decide +kernel

private theorem p_694_cb25 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(43922, 324), (44246, 282), (44528, 306), (44834, 303)] = true := by
  decide +kernel

private theorem p_694_cb26 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(45137, 329), (45466, 309), (45775, 259), (46034, 275)] = true := by
  decide +kernel

private theorem p_694_cb27 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(46309, 346), (46655, 332), (46987, 416), (47403, 376)] = true := by
  decide +kernel

private theorem p_694_cb28 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_61 (bitsOf8 255) t8keys_p694 [(47779, 438), (48217, 337), (48554, 255)] = true := by
  decide +kernel

private theorem p_part_694_ok :
    PartRawOK (61, 255, 0, 0) t8keys_p694 48809 19193 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1, .rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0, .rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1, .cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000, .rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0, .rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1, .rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0, .cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1, .cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0, .rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2, .cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000, .rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4, .cells 94 1, .cells 95 3, .cells 98 4]) (cchunks := [(0, 752), (752, 630), (1382, 361), (1743, 330), (2073, 733), (2806, 675), (3481, 482), (3963, 371), (4334, 370), (4704, 363), (5067, 350), (5417, 329), (5746, 376), (6122, 366), (6488, 283), (6771, 297), (7068, 273), (7341, 284), (7625, 338), (7963, 332), (8295, 511), (8806, 589), (9395, 345), (9740, 636), (10376, 592), (10968, 679), (11647, 406), (12053, 411), (12464, 339), (12803, 589), (13392, 596), (13988, 582), (14570, 670), (15240, 643), (15883, 408), (16291, 432), (16723, 379), (17102, 420), (17522, 369), (17891, 362), (18253, 389), (18642, 357), (18999, 409), (19408, 405), (19813, 310), (20123, 307), (20430, 309), (20739, 311), (21050, 373), (21423, 414), (21837, 327), (22164, 589), (22753, 658), (23411, 480), (23891, 378), (24269, 580), (24849, 717), (25566, 548), (26114, 723), (26837, 434), (27271, 439), (27710, 365), (28075, 683), (28758, 578), (29336, 705), (30041, 677), (30718, 716), (31434, 443), (31877, 453), (32330, 462), (32792, 388), (33180, 360), (33540, 446), (33986, 363), (34349, 444), (34793, 416), (35209, 320), (35529, 323), (35852, 361), (36213, 430), (36643, 417), (37060, 361), (37421, 355), (37776, 354), (38130, 295), (38425, 320), (38745, 353), (39098, 380), (39478, 383), (39861, 418), (40279, 308), (40587, 324), (40911, 316), (41227, 381), (41608, 398), (42006, 403), (42409, 406), (42815, 453), (43268, 326), (43594, 328), (43922, 324), (44246, 282), (44528, 306), (44834, 303), (45137, 329), (45466, 309), (45775, 259), (46034, 275), (46309, 346), (46655, 332), (46987, 416), (47403, 376), (47779, 438), (48217, 337), (48554, 255)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_61 t8_trees_ok.nerve_61
    (by decide +kernel)
    t8keys_shard1_ok.v_p694 t8keys_shard1_ok.l_p694 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1, .rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0, .rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1, .cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000, .rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0, .rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1, .rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0, .cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1, .cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0, .rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2, .cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000, .rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000, .rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4, .cells 94 1, .cells 95 3, .cells 98 4] : List PlaceChunk) = [.cells 0 4, .cells 4 4, .cells 8 2, .cells 10 1] ++ [.rows 11 0 1000, .rows 11 1000 0, .cells 12 2, .rows 14 0 1000, .rows 14 1000 0] ++ [.rows 15 0 1000, .rows 15 1000 0, .rows 16 0 1000, .rows 16 1000 0, .cells 17 3, .cells 20 1] ++ [.cells 21 4, .cells 25 2, .cells 27 1, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 2, .rows 32 0 1000] ++ [.rows 32 1000 0, .rows 33 0 1000, .rows 33 1000 1000, .rows 33 2000 0] ++ [.rows 34 0 1000, .rows 34 1000 0, .cells 35 2, .cells 37 1] ++ [.rows 38 0 1000, .rows 38 1000 0, .rows 39 0 1000, .rows 39 1000 0] ++ [.cells 40 1, .cells 41 4, .cells 45 2, .cells 47 7, .cells 54 1] ++ [.cells 55 1, .cells 56 1, .cells 57 2, .rows 59 0 1000, .rows 59 1000 0] ++ [.rows 60 0 1000, .rows 60 1000 0, .rows 61 0 1000, .rows 61 1000 0, .cells 62 2] ++ [.cells 64 1, .rows 65 0 1000, .rows 65 1000 0, .rows 66 0 1000] ++ [.rows 66 1000 0, .cells 67 1, .cells 68 3, .cells 71 1, .rows 72 0 1000] ++ [.rows 72 1000 0, .cells 73 3, .cells 76 10, .cells 86 4, .cells 90 4] ++ [.cells 94 1, .cells 95 3, .cells 98 4] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_694_pb0, p_694_pb1, p_694_pb2, p_694_pb3, p_694_pb4, p_694_pb5, p_694_pb6, p_694_pb7, p_694_pb8, p_694_pb9, p_694_pb10, p_694_pb11, p_694_pb12, p_694_pb13, p_694_pb14, Bool.and_self])
    (by rw [t8keys_shard1_ok.l_p694]; decide +kernel) (by
    have hsp : ([(0, 752), (752, 630), (1382, 361), (1743, 330), (2073, 733), (2806, 675), (3481, 482), (3963, 371), (4334, 370), (4704, 363), (5067, 350), (5417, 329), (5746, 376), (6122, 366), (6488, 283), (6771, 297), (7068, 273), (7341, 284), (7625, 338), (7963, 332), (8295, 511), (8806, 589), (9395, 345), (9740, 636), (10376, 592), (10968, 679), (11647, 406), (12053, 411), (12464, 339), (12803, 589), (13392, 596), (13988, 582), (14570, 670), (15240, 643), (15883, 408), (16291, 432), (16723, 379), (17102, 420), (17522, 369), (17891, 362), (18253, 389), (18642, 357), (18999, 409), (19408, 405), (19813, 310), (20123, 307), (20430, 309), (20739, 311), (21050, 373), (21423, 414), (21837, 327), (22164, 589), (22753, 658), (23411, 480), (23891, 378), (24269, 580), (24849, 717), (25566, 548), (26114, 723), (26837, 434), (27271, 439), (27710, 365), (28075, 683), (28758, 578), (29336, 705), (30041, 677), (30718, 716), (31434, 443), (31877, 453), (32330, 462), (32792, 388), (33180, 360), (33540, 446), (33986, 363), (34349, 444), (34793, 416), (35209, 320), (35529, 323), (35852, 361), (36213, 430), (36643, 417), (37060, 361), (37421, 355), (37776, 354), (38130, 295), (38425, 320), (38745, 353), (39098, 380), (39478, 383), (39861, 418), (40279, 308), (40587, 324), (40911, 316), (41227, 381), (41608, 398), (42006, 403), (42409, 406), (42815, 453), (43268, 326), (43594, 328), (43922, 324), (44246, 282), (44528, 306), (44834, 303), (45137, 329), (45466, 309), (45775, 259), (46034, 275), (46309, 346), (46655, 332), (46987, 416), (47403, 376), (47779, 438), (48217, 337), (48554, 255)] : List (ℕ × ℕ)) = [(0, 752), (752, 630), (1382, 361), (1743, 330)] ++ [(2073, 733), (2806, 675), (3481, 482), (3963, 371)] ++ [(4334, 370), (4704, 363), (5067, 350), (5417, 329)] ++ [(5746, 376), (6122, 366), (6488, 283), (6771, 297)] ++ [(7068, 273), (7341, 284), (7625, 338), (7963, 332)] ++ [(8295, 511), (8806, 589), (9395, 345), (9740, 636)] ++ [(10376, 592), (10968, 679), (11647, 406), (12053, 411)] ++ [(12464, 339), (12803, 589), (13392, 596), (13988, 582)] ++ [(14570, 670), (15240, 643), (15883, 408), (16291, 432)] ++ [(16723, 379), (17102, 420), (17522, 369), (17891, 362)] ++ [(18253, 389), (18642, 357), (18999, 409), (19408, 405)] ++ [(19813, 310), (20123, 307), (20430, 309), (20739, 311)] ++ [(21050, 373), (21423, 414), (21837, 327), (22164, 589)] ++ [(22753, 658), (23411, 480), (23891, 378), (24269, 580)] ++ [(24849, 717), (25566, 548), (26114, 723), (26837, 434)] ++ [(27271, 439), (27710, 365), (28075, 683), (28758, 578)] ++ [(29336, 705), (30041, 677), (30718, 716), (31434, 443)] ++ [(31877, 453), (32330, 462), (32792, 388), (33180, 360)] ++ [(33540, 446), (33986, 363), (34349, 444), (34793, 416)] ++ [(35209, 320), (35529, 323), (35852, 361), (36213, 430)] ++ [(36643, 417), (37060, 361), (37421, 355), (37776, 354)] ++ [(38130, 295), (38425, 320), (38745, 353), (39098, 380)] ++ [(39478, 383), (39861, 418), (40279, 308), (40587, 324)] ++ [(40911, 316), (41227, 381), (41608, 398), (42006, 403)] ++ [(42409, 406), (42815, 453), (43268, 326), (43594, 328)] ++ [(43922, 324), (44246, 282), (44528, 306), (44834, 303)] ++ [(45137, 329), (45466, 309), (45775, 259), (46034, 275)] ++ [(46309, 346), (46655, 332), (46987, 416), (47403, 376)] ++ [(47779, 438), (48217, 337), (48554, 255)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_694_cb0, p_694_cb1, p_694_cb2, p_694_cb3, p_694_cb4, p_694_cb5, p_694_cb6, p_694_cb7, p_694_cb8, p_694_cb9, p_694_cb10, p_694_cb11, p_694_cb12, p_694_cb13, p_694_cb14, p_694_cb15, p_694_cb16, p_694_cb17, p_694_cb18, p_694_cb19, p_694_cb20, p_694_cb21, p_694_cb22, p_694_cb23, p_694_cb24, p_694_cb25, p_694_cb26, p_694_cb27, p_694_cb28, Bool.and_self])

theorem t8_shard_1_ok :
    ∀ e ∈ t8ShardEntries_1, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_1, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_694_ok

end Sweep
end KnotVolume
