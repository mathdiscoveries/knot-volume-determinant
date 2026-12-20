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

def t8ShardMeta_4 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((43, 9, 0, 41), 30176, 15092)
]

def t8ShardEntries_4 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((43, 9, 0, 41), t8keys_p293, 30176, 15092)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_293_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_293_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_293_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_293_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_293_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_293_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_293_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_293_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_293_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_293_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_293_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] = true := by
  decide +kernel

private theorem p_293_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] = true := by
  decide +kernel

private theorem p_293_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] = true := by
  decide +kernel

private theorem p_293_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] = true := by
  decide +kernel

private theorem p_293_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] = true := by
  decide +kernel

private theorem p_293_pb15 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 9) (survivorCellGroups8.getD 41 []) t8keys_p293 [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] = true := by
  decide +kernel

private theorem p_293_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(0, 895), (895, 360), (1255, 268), (1523, 853)] = true := by
  decide +kernel

private theorem p_293_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(2376, 371), (2747, 906), (3653, 438), (4091, 350)] = true := by
  decide +kernel

private theorem p_293_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(4441, 364), (4805, 388), (5193, 324), (5517, 261)] = true := by
  decide +kernel

private theorem p_293_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(5778, 274), (6052, 319), (6371, 298), (6669, 281)] = true := by
  decide +kernel

private theorem p_293_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(6950, 264), (7214, 756), (7970, 842), (8812, 409)] = true := by
  decide +kernel

private theorem p_293_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(9221, 359), (9580, 770), (10350, 731), (11081, 462)] = true := by
  decide +kernel

private theorem p_293_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(11543, 363), (11906, 375), (12281, 392), (12673, 358)] = true := by
  decide +kernel

private theorem p_293_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(13031, 418), (13449, 329), (13778, 298), (14076, 295)] = true := by
  decide +kernel

private theorem p_293_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(14371, 281), (14652, 366), (15018, 353), (15371, 283)] = true := by
  decide +kernel

private theorem p_293_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(15654, 340), (15994, 305), (16299, 338), (16637, 279)] = true := by
  decide +kernel

private theorem p_293_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(16916, 336), (17252, 388), (17640, 320), (17960, 261)] = true := by
  decide +kernel

private theorem p_293_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(18221, 275), (18496, 325), (18821, 372), (19193, 433)] = true := by
  decide +kernel

private theorem p_293_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(19626, 330), (19956, 305), (20261, 289), (20550, 284)] = true := by
  decide +kernel

private theorem p_293_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(20834, 280), (21114, 302), (21416, 262), (21678, 305)] = true := by
  decide +kernel

private theorem p_293_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(21983, 257), (22240, 239), (22479, 217), (22696, 230)] = true := by
  decide +kernel

private theorem p_293_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(22926, 231), (23157, 279), (23436, 268), (23704, 230)] = true := by
  decide +kernel

private theorem p_293_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(23934, 232), (24166, 253), (24419, 243), (24662, 287)] = true := by
  decide +kernel

private theorem p_293_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(24949, 344), (25293, 255), (25548, 396), (25944, 324)] = true := by
  decide +kernel

private theorem p_293_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(26268, 280), (26548, 269), (26817, 286), (27103, 229)] = true := by
  decide +kernel

private theorem p_293_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(27332, 232), (27564, 257), (27821, 241), (28062, 283)] = true := by
  decide +kernel

private theorem p_293_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(28345, 335), (28680, 273), (28953, 246), (29199, 253)] = true := by
  decide +kernel

private theorem p_293_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 9) t8keys_p293 [(29452, 290), (29742, 262), (30004, 172)] = true := by
  decide +kernel

private theorem p_part_293_ok :
    PartRawOK (43, 9, 0, 41) t8keys_p293 30176 15092 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1]) (cchunks := [(0, 895), (895, 360), (1255, 268), (1523, 853), (2376, 371), (2747, 906), (3653, 438), (4091, 350), (4441, 364), (4805, 388), (5193, 324), (5517, 261), (5778, 274), (6052, 319), (6371, 298), (6669, 281), (6950, 264), (7214, 756), (7970, 842), (8812, 409), (9221, 359), (9580, 770), (10350, 731), (11081, 462), (11543, 363), (11906, 375), (12281, 392), (12673, 358), (13031, 418), (13449, 329), (13778, 298), (14076, 295), (14371, 281), (14652, 366), (15018, 353), (15371, 283), (15654, 340), (15994, 305), (16299, 338), (16637, 279), (16916, 336), (17252, 388), (17640, 320), (17960, 261), (18221, 275), (18496, 325), (18821, 372), (19193, 433), (19626, 330), (19956, 305), (20261, 289), (20550, 284), (20834, 280), (21114, 302), (21416, 262), (21678, 305), (21983, 257), (22240, 239), (22479, 217), (22696, 230), (22926, 231), (23157, 279), (23436, 268), (23704, 230), (23934, 232), (24166, 253), (24419, 243), (24662, 287), (24949, 344), (25293, 255), (25548, 396), (25944, 324), (26268, 280), (26548, 269), (26817, 286), (27103, 229), (27332, 232), (27564, 257), (27821, 241), (28062, 283), (28345, 335), (28680, 273), (28953, 246), (29199, 253), (29452, 290), (29742, 262), (30004, 172)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard3_ok.v_p293 t8keys_shard3_ok.l_p293 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] ++ [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] ++ [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] ++ [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] ++ [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] ++ [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_293_pb0, p_293_pb1, p_293_pb2, p_293_pb3, p_293_pb4, p_293_pb5, p_293_pb6, p_293_pb7, p_293_pb8, p_293_pb9, p_293_pb10, p_293_pb11, p_293_pb12, p_293_pb13, p_293_pb14, p_293_pb15, Bool.and_self])
    (by rw [t8keys_shard3_ok.l_p293]; decide +kernel) (by
    have hsp : ([(0, 895), (895, 360), (1255, 268), (1523, 853), (2376, 371), (2747, 906), (3653, 438), (4091, 350), (4441, 364), (4805, 388), (5193, 324), (5517, 261), (5778, 274), (6052, 319), (6371, 298), (6669, 281), (6950, 264), (7214, 756), (7970, 842), (8812, 409), (9221, 359), (9580, 770), (10350, 731), (11081, 462), (11543, 363), (11906, 375), (12281, 392), (12673, 358), (13031, 418), (13449, 329), (13778, 298), (14076, 295), (14371, 281), (14652, 366), (15018, 353), (15371, 283), (15654, 340), (15994, 305), (16299, 338), (16637, 279), (16916, 336), (17252, 388), (17640, 320), (17960, 261), (18221, 275), (18496, 325), (18821, 372), (19193, 433), (19626, 330), (19956, 305), (20261, 289), (20550, 284), (20834, 280), (21114, 302), (21416, 262), (21678, 305), (21983, 257), (22240, 239), (22479, 217), (22696, 230), (22926, 231), (23157, 279), (23436, 268), (23704, 230), (23934, 232), (24166, 253), (24419, 243), (24662, 287), (24949, 344), (25293, 255), (25548, 396), (25944, 324), (26268, 280), (26548, 269), (26817, 286), (27103, 229), (27332, 232), (27564, 257), (27821, 241), (28062, 283), (28345, 335), (28680, 273), (28953, 246), (29199, 253), (29452, 290), (29742, 262), (30004, 172)] : List (ℕ × ℕ)) = [(0, 895), (895, 360), (1255, 268), (1523, 853)] ++ [(2376, 371), (2747, 906), (3653, 438), (4091, 350)] ++ [(4441, 364), (4805, 388), (5193, 324), (5517, 261)] ++ [(5778, 274), (6052, 319), (6371, 298), (6669, 281)] ++ [(6950, 264), (7214, 756), (7970, 842), (8812, 409)] ++ [(9221, 359), (9580, 770), (10350, 731), (11081, 462)] ++ [(11543, 363), (11906, 375), (12281, 392), (12673, 358)] ++ [(13031, 418), (13449, 329), (13778, 298), (14076, 295)] ++ [(14371, 281), (14652, 366), (15018, 353), (15371, 283)] ++ [(15654, 340), (15994, 305), (16299, 338), (16637, 279)] ++ [(16916, 336), (17252, 388), (17640, 320), (17960, 261)] ++ [(18221, 275), (18496, 325), (18821, 372), (19193, 433)] ++ [(19626, 330), (19956, 305), (20261, 289), (20550, 284)] ++ [(20834, 280), (21114, 302), (21416, 262), (21678, 305)] ++ [(21983, 257), (22240, 239), (22479, 217), (22696, 230)] ++ [(22926, 231), (23157, 279), (23436, 268), (23704, 230)] ++ [(23934, 232), (24166, 253), (24419, 243), (24662, 287)] ++ [(24949, 344), (25293, 255), (25548, 396), (25944, 324)] ++ [(26268, 280), (26548, 269), (26817, 286), (27103, 229)] ++ [(27332, 232), (27564, 257), (27821, 241), (28062, 283)] ++ [(28345, 335), (28680, 273), (28953, 246), (29199, 253)] ++ [(29452, 290), (29742, 262), (30004, 172)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_293_cb0, p_293_cb1, p_293_cb2, p_293_cb3, p_293_cb4, p_293_cb5, p_293_cb6, p_293_cb7, p_293_cb8, p_293_cb9, p_293_cb10, p_293_cb11, p_293_cb12, p_293_cb13, p_293_cb14, p_293_cb15, p_293_cb16, p_293_cb17, p_293_cb18, p_293_cb19, p_293_cb20, p_293_cb21, Bool.and_self])

theorem t8_shard_4_ok :
    ∀ e ∈ t8ShardEntries_4, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_4, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_293_ok

end Sweep
end KnotVolume
