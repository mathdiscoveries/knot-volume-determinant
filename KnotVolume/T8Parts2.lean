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

def t8ShardMeta_2 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((43, 5, 0, 41), 30176, 15092)
]

def t8ShardEntries_2 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((43, 5, 0, 41), t8keys_p290, 30176, 15092)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_290_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_290_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_290_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_290_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_290_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_290_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_290_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_290_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_290_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_290_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_290_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] = true := by
  decide +kernel

private theorem p_290_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] = true := by
  decide +kernel

private theorem p_290_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] = true := by
  decide +kernel

private theorem p_290_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] = true := by
  decide +kernel

private theorem p_290_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] = true := by
  decide +kernel

private theorem p_290_pb15 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 5) (survivorCellGroups8.getD 41 []) t8keys_p290 [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] = true := by
  decide +kernel

private theorem p_290_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(0, 896), (896, 362), (1258, 265), (1523, 853)] = true := by
  decide +kernel

private theorem p_290_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(2376, 371), (2747, 915), (3662, 436), (4098, 344)] = true := by
  decide +kernel

private theorem p_290_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(4442, 365), (4807, 394), (5201, 325), (5526, 254)] = true := by
  decide +kernel

private theorem p_290_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(5780, 273), (6053, 320), (6373, 297), (6670, 281)] = true := by
  decide +kernel

private theorem p_290_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(6951, 264), (7215, 757), (7972, 845), (8817, 408)] = true := by
  decide +kernel

private theorem p_290_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(9225, 357), (9582, 774), (10356, 730), (11086, 459)] = true := by
  decide +kernel

private theorem p_290_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(11545, 365), (11910, 375), (12285, 401), (12686, 349)] = true := by
  decide +kernel

private theorem p_290_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(13035, 417), (13452, 329), (13781, 296), (14077, 295)] = true := by
  decide +kernel

private theorem p_290_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(14372, 281), (14653, 366), (15019, 357), (15376, 279)] = true := by
  decide +kernel

private theorem p_290_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(15655, 340), (15995, 306), (16301, 340), (16641, 277)] = true := by
  decide +kernel

private theorem p_290_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(16918, 336), (17254, 390), (17644, 325), (17969, 254)] = true := by
  decide +kernel

private theorem p_290_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(18223, 276), (18499, 329), (18828, 368), (19196, 436)] = true := by
  decide +kernel

private theorem p_290_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(19632, 326), (19958, 311), (20269, 288), (20557, 279)] = true := by
  decide +kernel

private theorem p_290_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(20836, 279), (21115, 303), (21418, 260), (21678, 311)] = true := by
  decide +kernel

private theorem p_290_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(21989, 251), (22240, 242), (22482, 217), (22699, 228)] = true := by
  decide +kernel

private theorem p_290_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(22927, 232), (23159, 279), (23438, 269), (23707, 228)] = true := by
  decide +kernel

private theorem p_290_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(23935, 232), (24167, 253), (24420, 243), (24663, 288)] = true := by
  decide +kernel

private theorem p_290_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(24951, 346), (25297, 252), (25549, 397), (25946, 324)] = true := by
  decide +kernel

private theorem p_290_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(26270, 280), (26550, 269), (26819, 286), (27105, 229)] = true := by
  decide +kernel

private theorem p_290_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(27334, 232), (27566, 256), (27822, 241), (28063, 283)] = true := by
  decide +kernel

private theorem p_290_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(28346, 338), (28684, 272), (28956, 245), (29201, 254)] = true := by
  decide +kernel

private theorem p_290_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 5) t8keys_p290 [(29455, 290), (29745, 262), (30007, 169)] = true := by
  decide +kernel

private theorem p_part_290_ok :
    PartRawOK (43, 5, 0, 41) t8keys_p290 30176 15092 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1]) (cchunks := [(0, 896), (896, 362), (1258, 265), (1523, 853), (2376, 371), (2747, 915), (3662, 436), (4098, 344), (4442, 365), (4807, 394), (5201, 325), (5526, 254), (5780, 273), (6053, 320), (6373, 297), (6670, 281), (6951, 264), (7215, 757), (7972, 845), (8817, 408), (9225, 357), (9582, 774), (10356, 730), (11086, 459), (11545, 365), (11910, 375), (12285, 401), (12686, 349), (13035, 417), (13452, 329), (13781, 296), (14077, 295), (14372, 281), (14653, 366), (15019, 357), (15376, 279), (15655, 340), (15995, 306), (16301, 340), (16641, 277), (16918, 336), (17254, 390), (17644, 325), (17969, 254), (18223, 276), (18499, 329), (18828, 368), (19196, 436), (19632, 326), (19958, 311), (20269, 288), (20557, 279), (20836, 279), (21115, 303), (21418, 260), (21678, 311), (21989, 251), (22240, 242), (22482, 217), (22699, 228), (22927, 232), (23159, 279), (23438, 269), (23707, 228), (23935, 232), (24167, 253), (24420, 243), (24663, 288), (24951, 346), (25297, 252), (25549, 397), (25946, 324), (26270, 280), (26550, 269), (26819, 286), (27105, 229), (27334, 232), (27566, 256), (27822, 241), (28063, 283), (28346, 338), (28684, 272), (28956, 245), (29201, 254), (29455, 290), (29745, 262), (30007, 169)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard2_ok.v_p290 t8keys_shard2_ok.l_p290 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] ++ [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] ++ [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] ++ [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] ++ [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] ++ [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_290_pb0, p_290_pb1, p_290_pb2, p_290_pb3, p_290_pb4, p_290_pb5, p_290_pb6, p_290_pb7, p_290_pb8, p_290_pb9, p_290_pb10, p_290_pb11, p_290_pb12, p_290_pb13, p_290_pb14, p_290_pb15, Bool.and_self])
    (by rw [t8keys_shard2_ok.l_p290]; decide +kernel) (by
    have hsp : ([(0, 896), (896, 362), (1258, 265), (1523, 853), (2376, 371), (2747, 915), (3662, 436), (4098, 344), (4442, 365), (4807, 394), (5201, 325), (5526, 254), (5780, 273), (6053, 320), (6373, 297), (6670, 281), (6951, 264), (7215, 757), (7972, 845), (8817, 408), (9225, 357), (9582, 774), (10356, 730), (11086, 459), (11545, 365), (11910, 375), (12285, 401), (12686, 349), (13035, 417), (13452, 329), (13781, 296), (14077, 295), (14372, 281), (14653, 366), (15019, 357), (15376, 279), (15655, 340), (15995, 306), (16301, 340), (16641, 277), (16918, 336), (17254, 390), (17644, 325), (17969, 254), (18223, 276), (18499, 329), (18828, 368), (19196, 436), (19632, 326), (19958, 311), (20269, 288), (20557, 279), (20836, 279), (21115, 303), (21418, 260), (21678, 311), (21989, 251), (22240, 242), (22482, 217), (22699, 228), (22927, 232), (23159, 279), (23438, 269), (23707, 228), (23935, 232), (24167, 253), (24420, 243), (24663, 288), (24951, 346), (25297, 252), (25549, 397), (25946, 324), (26270, 280), (26550, 269), (26819, 286), (27105, 229), (27334, 232), (27566, 256), (27822, 241), (28063, 283), (28346, 338), (28684, 272), (28956, 245), (29201, 254), (29455, 290), (29745, 262), (30007, 169)] : List (ℕ × ℕ)) = [(0, 896), (896, 362), (1258, 265), (1523, 853)] ++ [(2376, 371), (2747, 915), (3662, 436), (4098, 344)] ++ [(4442, 365), (4807, 394), (5201, 325), (5526, 254)] ++ [(5780, 273), (6053, 320), (6373, 297), (6670, 281)] ++ [(6951, 264), (7215, 757), (7972, 845), (8817, 408)] ++ [(9225, 357), (9582, 774), (10356, 730), (11086, 459)] ++ [(11545, 365), (11910, 375), (12285, 401), (12686, 349)] ++ [(13035, 417), (13452, 329), (13781, 296), (14077, 295)] ++ [(14372, 281), (14653, 366), (15019, 357), (15376, 279)] ++ [(15655, 340), (15995, 306), (16301, 340), (16641, 277)] ++ [(16918, 336), (17254, 390), (17644, 325), (17969, 254)] ++ [(18223, 276), (18499, 329), (18828, 368), (19196, 436)] ++ [(19632, 326), (19958, 311), (20269, 288), (20557, 279)] ++ [(20836, 279), (21115, 303), (21418, 260), (21678, 311)] ++ [(21989, 251), (22240, 242), (22482, 217), (22699, 228)] ++ [(22927, 232), (23159, 279), (23438, 269), (23707, 228)] ++ [(23935, 232), (24167, 253), (24420, 243), (24663, 288)] ++ [(24951, 346), (25297, 252), (25549, 397), (25946, 324)] ++ [(26270, 280), (26550, 269), (26819, 286), (27105, 229)] ++ [(27334, 232), (27566, 256), (27822, 241), (28063, 283)] ++ [(28346, 338), (28684, 272), (28956, 245), (29201, 254)] ++ [(29455, 290), (29745, 262), (30007, 169)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_290_cb0, p_290_cb1, p_290_cb2, p_290_cb3, p_290_cb4, p_290_cb5, p_290_cb6, p_290_cb7, p_290_cb8, p_290_cb9, p_290_cb10, p_290_cb11, p_290_cb12, p_290_cb13, p_290_cb14, p_290_cb15, p_290_cb16, p_290_cb17, p_290_cb18, p_290_cb19, p_290_cb20, p_290_cb21, Bool.and_self])

theorem t8_shard_2_ok :
    ∀ e ∈ t8ShardEntries_2, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_2, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_290_ok

end Sweep
end KnotVolume
