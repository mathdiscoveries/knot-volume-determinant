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

def t8ShardMeta_5 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((43, 40, 0, 41), 30176, 15092)
]

def t8ShardEntries_5 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((43, 40, 0, 41), t8keys_p309, 30176, 15092)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_309_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_309_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_309_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_309_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_309_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_309_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_309_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_309_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_309_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_309_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_309_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] = true := by
  decide +kernel

private theorem p_309_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] = true := by
  decide +kernel

private theorem p_309_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] = true := by
  decide +kernel

private theorem p_309_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] = true := by
  decide +kernel

private theorem p_309_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] = true := by
  decide +kernel

private theorem p_309_pb15 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 40) (survivorCellGroups8.getD 41 []) t8keys_p309 [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] = true := by
  decide +kernel

private theorem p_309_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(0, 830), (830, 395), (1225, 297), (1522, 668)] = true := by
  decide +kernel

private theorem p_309_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(2190, 550), (2740, 676), (3416, 363), (3779, 548)] = true := by
  decide +kernel

private theorem p_309_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(4327, 475), (4802, 354), (5156, 255), (5411, 273)] = true := by
  decide +kernel

private theorem p_309_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(5684, 320), (6004, 351), (6355, 285), (6640, 311)] = true := by
  decide +kernel

private theorem p_309_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(6951, 265), (7216, 732), (7948, 619), (8567, 352)] = true := by
  decide +kernel

private theorem p_309_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(8919, 654), (9573, 661), (10234, 512), (10746, 377)] = true := by
  decide +kernel

private theorem p_309_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(11123, 361), (11484, 729), (12213, 431), (12644, 370)] = true := by
  decide +kernel

private theorem p_309_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(13014, 354), (13368, 271), (13639, 298), (13937, 321)] = true := by
  decide +kernel

private theorem p_309_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(14258, 379), (14637, 369), (15006, 307), (15313, 318)] = true := by
  decide +kernel

private theorem p_309_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(15631, 354), (15985, 312), (16297, 330), (16627, 283)] = true := by
  decide +kernel

private theorem p_309_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(16910, 347), (17257, 348), (17605, 254), (17859, 268)] = true := by
  decide +kernel

private theorem p_309_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(18127, 326), (18453, 373), (18826, 368), (19194, 354)] = true := by
  decide +kernel

private theorem p_309_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(19548, 270), (19818, 293), (20111, 308), (20419, 371)] = true := by
  decide +kernel

private theorem p_309_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(20790, 321), (21111, 260), (21371, 282), (21653, 273)] = true := by
  decide +kernel

private theorem p_309_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(21926, 214), (22140, 232), (22372, 228), (22600, 289)] = true := by
  decide +kernel

private theorem p_309_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(22889, 272), (23161, 274), (23435, 246), (23681, 226)] = true := by
  decide +kernel

private theorem p_309_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(23907, 266), (24173, 245), (24418, 251), (24669, 283)] = true := by
  decide +kernel

private theorem p_309_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(24952, 308), (25260, 293), (25553, 357), (25910, 311)] = true := by
  decide +kernel

private theorem p_309_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(26221, 322), (26543, 279), (26822, 267), (27089, 221)] = true := by
  decide +kernel

private theorem p_309_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(27310, 262), (27572, 248), (27820, 249), (28069, 278)] = true := by
  decide +kernel

private theorem p_309_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(28347, 327), (28674, 290), (28964, 237), (29201, 259)] = true := by
  decide +kernel

private theorem p_309_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 40) t8keys_p309 [(29460, 293), (29753, 260), (30013, 163)] = true := by
  decide +kernel

private theorem p_part_309_ok :
    PartRawOK (43, 40, 0, 41) t8keys_p309 30176 15092 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1]) (cchunks := [(0, 830), (830, 395), (1225, 297), (1522, 668), (2190, 550), (2740, 676), (3416, 363), (3779, 548), (4327, 475), (4802, 354), (5156, 255), (5411, 273), (5684, 320), (6004, 351), (6355, 285), (6640, 311), (6951, 265), (7216, 732), (7948, 619), (8567, 352), (8919, 654), (9573, 661), (10234, 512), (10746, 377), (11123, 361), (11484, 729), (12213, 431), (12644, 370), (13014, 354), (13368, 271), (13639, 298), (13937, 321), (14258, 379), (14637, 369), (15006, 307), (15313, 318), (15631, 354), (15985, 312), (16297, 330), (16627, 283), (16910, 347), (17257, 348), (17605, 254), (17859, 268), (18127, 326), (18453, 373), (18826, 368), (19194, 354), (19548, 270), (19818, 293), (20111, 308), (20419, 371), (20790, 321), (21111, 260), (21371, 282), (21653, 273), (21926, 214), (22140, 232), (22372, 228), (22600, 289), (22889, 272), (23161, 274), (23435, 246), (23681, 226), (23907, 266), (24173, 245), (24418, 251), (24669, 283), (24952, 308), (25260, 293), (25553, 357), (25910, 311), (26221, 322), (26543, 279), (26822, 267), (27089, 221), (27310, 262), (27572, 248), (27820, 249), (28069, 278), (28347, 327), (28674, 290), (28964, 237), (29201, 259), (29460, 293), (29753, 260), (30013, 163)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard5_ok.v_p309 t8keys_shard5_ok.l_p309 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] ++ [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] ++ [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] ++ [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] ++ [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] ++ [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_309_pb0, p_309_pb1, p_309_pb2, p_309_pb3, p_309_pb4, p_309_pb5, p_309_pb6, p_309_pb7, p_309_pb8, p_309_pb9, p_309_pb10, p_309_pb11, p_309_pb12, p_309_pb13, p_309_pb14, p_309_pb15, Bool.and_self])
    (by rw [t8keys_shard5_ok.l_p309]; decide +kernel) (by
    have hsp : ([(0, 830), (830, 395), (1225, 297), (1522, 668), (2190, 550), (2740, 676), (3416, 363), (3779, 548), (4327, 475), (4802, 354), (5156, 255), (5411, 273), (5684, 320), (6004, 351), (6355, 285), (6640, 311), (6951, 265), (7216, 732), (7948, 619), (8567, 352), (8919, 654), (9573, 661), (10234, 512), (10746, 377), (11123, 361), (11484, 729), (12213, 431), (12644, 370), (13014, 354), (13368, 271), (13639, 298), (13937, 321), (14258, 379), (14637, 369), (15006, 307), (15313, 318), (15631, 354), (15985, 312), (16297, 330), (16627, 283), (16910, 347), (17257, 348), (17605, 254), (17859, 268), (18127, 326), (18453, 373), (18826, 368), (19194, 354), (19548, 270), (19818, 293), (20111, 308), (20419, 371), (20790, 321), (21111, 260), (21371, 282), (21653, 273), (21926, 214), (22140, 232), (22372, 228), (22600, 289), (22889, 272), (23161, 274), (23435, 246), (23681, 226), (23907, 266), (24173, 245), (24418, 251), (24669, 283), (24952, 308), (25260, 293), (25553, 357), (25910, 311), (26221, 322), (26543, 279), (26822, 267), (27089, 221), (27310, 262), (27572, 248), (27820, 249), (28069, 278), (28347, 327), (28674, 290), (28964, 237), (29201, 259), (29460, 293), (29753, 260), (30013, 163)] : List (ℕ × ℕ)) = [(0, 830), (830, 395), (1225, 297), (1522, 668)] ++ [(2190, 550), (2740, 676), (3416, 363), (3779, 548)] ++ [(4327, 475), (4802, 354), (5156, 255), (5411, 273)] ++ [(5684, 320), (6004, 351), (6355, 285), (6640, 311)] ++ [(6951, 265), (7216, 732), (7948, 619), (8567, 352)] ++ [(8919, 654), (9573, 661), (10234, 512), (10746, 377)] ++ [(11123, 361), (11484, 729), (12213, 431), (12644, 370)] ++ [(13014, 354), (13368, 271), (13639, 298), (13937, 321)] ++ [(14258, 379), (14637, 369), (15006, 307), (15313, 318)] ++ [(15631, 354), (15985, 312), (16297, 330), (16627, 283)] ++ [(16910, 347), (17257, 348), (17605, 254), (17859, 268)] ++ [(18127, 326), (18453, 373), (18826, 368), (19194, 354)] ++ [(19548, 270), (19818, 293), (20111, 308), (20419, 371)] ++ [(20790, 321), (21111, 260), (21371, 282), (21653, 273)] ++ [(21926, 214), (22140, 232), (22372, 228), (22600, 289)] ++ [(22889, 272), (23161, 274), (23435, 246), (23681, 226)] ++ [(23907, 266), (24173, 245), (24418, 251), (24669, 283)] ++ [(24952, 308), (25260, 293), (25553, 357), (25910, 311)] ++ [(26221, 322), (26543, 279), (26822, 267), (27089, 221)] ++ [(27310, 262), (27572, 248), (27820, 249), (28069, 278)] ++ [(28347, 327), (28674, 290), (28964, 237), (29201, 259)] ++ [(29460, 293), (29753, 260), (30013, 163)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_309_cb0, p_309_cb1, p_309_cb2, p_309_cb3, p_309_cb4, p_309_cb5, p_309_cb6, p_309_cb7, p_309_cb8, p_309_cb9, p_309_cb10, p_309_cb11, p_309_cb12, p_309_cb13, p_309_cb14, p_309_cb15, p_309_cb16, p_309_cb17, p_309_cb18, p_309_cb19, p_309_cb20, p_309_cb21, Bool.and_self])

theorem t8_shard_5_ok :
    ∀ e ∈ t8ShardEntries_5, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_5, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_309_ok

end Sweep
end KnotVolume
