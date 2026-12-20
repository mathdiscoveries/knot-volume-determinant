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

def t8ShardMeta_3 : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := [
  ((43, 36, 0, 41), 30176, 15092)
]

def t8ShardEntries_3 : List ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ) := [
  ((43, 36, 0, 41), t8keys_p303, 30176, 15092)
]

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem p_303_pb0 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] = true := by
  decide +kernel

private theorem p_303_pb1 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] = true := by
  decide +kernel

private theorem p_303_pb2 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] = true := by
  decide +kernel

private theorem p_303_pb3 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] = true := by
  decide +kernel

private theorem p_303_pb4 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] = true := by
  decide +kernel

private theorem p_303_pb5 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] = true := by
  decide +kernel

private theorem p_303_pb6 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] = true := by
  decide +kernel

private theorem p_303_pb7 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] = true := by
  decide +kernel

private theorem p_303_pb8 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] = true := by
  decide +kernel

private theorem p_303_pb9 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] = true := by
  decide +kernel

private theorem p_303_pb10 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] = true := by
  decide +kernel

private theorem p_303_pb11 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] = true := by
  decide +kernel

private theorem p_303_pb12 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] = true := by
  decide +kernel

private theorem p_303_pb13 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] = true := by
  decide +kernel

private theorem p_303_pb14 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] = true := by
  decide +kernel

private theorem p_303_pb15 :
    runPlaceChunks (nerveCutoff nerveTable8 14) bcbFloor8 (bitsOf8 0) t8Trees_43 (bitsOf8 36) (survivorCellGroups8.getD 41 []) t8keys_p303 [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] = true := by
  decide +kernel

private theorem p_303_cb0 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(0, 849), (849, 383), (1232, 290), (1522, 683)] = true := by
  decide +kernel

private theorem p_303_cb1 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(2205, 535), (2740, 675), (3415, 374), (3789, 539)] = true := by
  decide +kernel

private theorem p_303_cb2 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(4328, 472), (4800, 354), (5154, 268), (5422, 263)] = true := by
  decide +kernel

private theorem p_303_cb3 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(5685, 321), (6006, 357), (6363, 278), (6641, 309)] = true := by
  decide +kernel

private theorem p_303_cb4 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(6950, 265), (7215, 723), (7938, 631), (8569, 351)] = true := by
  decide +kernel

private theorem p_303_cb5 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(8920, 649), (9569, 696), (10265, 494), (10759, 365)] = true := by
  decide +kernel

private theorem p_303_cb6 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(11124, 358), (11482, 719), (12201, 466), (12667, 384)] = true := by
  decide +kernel

private theorem p_303_cb7 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(13051, 317), (13368, 279), (13647, 289), (13936, 319)] = true := by
  decide +kernel

private theorem p_303_cb8 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(14255, 379), (14634, 386), (15020, 303), (15323, 307)] = true := by
  decide +kernel

private theorem p_303_cb9 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(15630, 354), (15984, 312), (16296, 331), (16627, 280)] = true := by
  decide +kernel

private theorem p_303_cb10 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(16907, 344), (17251, 349), (17600, 265), (17865, 263)] = true := by
  decide +kernel

private theorem p_303_cb11 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(18128, 323), (18451, 377), (18828, 375), (19203, 343)] = true := by
  decide +kernel

private theorem p_303_cb12 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(19546, 291), (19837, 280), (20117, 298), (20415, 373)] = true := by
  decide +kernel

private theorem p_303_cb13 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(20788, 320), (21108, 276), (21384, 294), (21678, 249)] = true := by
  decide +kernel

private theorem p_303_cb14 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(21927, 225), (22152, 225), (22377, 222), (22599, 288)] = true := by
  decide +kernel

private theorem p_303_cb15 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(22887, 272), (23159, 276), (23435, 251), (23686, 218)] = true := by
  decide +kernel

private theorem p_303_cb16 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(23904, 264), (24168, 247), (24415, 249), (24664, 286)] = true := by
  decide +kernel

private theorem p_303_cb17 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(24950, 318), (25268, 280), (25548, 376), (25924, 292)] = true := by
  decide +kernel

private theorem p_303_cb18 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(26216, 322), (26538, 281), (26819, 267), (27086, 223)] = true := by
  decide +kernel

private theorem p_303_cb19 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(27309, 260), (27569, 249), (27818, 248), (28066, 277)] = true := by
  decide +kernel

private theorem p_303_cb20 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(28343, 331), (28674, 285), (28959, 237), (29196, 260)] = true := by
  decide +kernel

private theorem p_303_cb21 :
    runCloseChunks (nerveCutoff nerveTable8 14) bcbFloor8 t8Trees_43 (bitsOf8 36) t8keys_p303 [(29456, 292), (29748, 261), (30009, 167)] = true := by
  decide +kernel

private theorem p_part_303_ok :
    PartRawOK (43, 36, 0, 41) t8keys_p303 30176 15092 :=
  partRawOK_of_chunks (D := 14) (pchunks := [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1]) (cchunks := [(0, 849), (849, 383), (1232, 290), (1522, 683), (2205, 535), (2740, 675), (3415, 374), (3789, 539), (4328, 472), (4800, 354), (5154, 268), (5422, 263), (5685, 321), (6006, 357), (6363, 278), (6641, 309), (6950, 265), (7215, 723), (7938, 631), (8569, 351), (8920, 649), (9569, 696), (10265, 494), (10759, 365), (11124, 358), (11482, 719), (12201, 466), (12667, 384), (13051, 317), (13368, 279), (13647, 289), (13936, 319), (14255, 379), (14634, 386), (15020, 303), (15323, 307), (15630, 354), (15984, 312), (16296, 331), (16627, 280), (16907, 344), (17251, 349), (17600, 265), (17865, 263), (18128, 323), (18451, 377), (18828, 375), (19203, 343), (19546, 291), (19837, 280), (20117, 298), (20415, 373), (20788, 320), (21108, 276), (21384, 294), (21678, 249), (21927, 225), (22152, 225), (22377, 222), (22599, 288), (22887, 272), (23159, 276), (23435, 251), (23686, 218), (23904, 264), (24168, 247), (24415, 249), (24664, 286), (24950, 318), (25268, 280), (25548, 376), (25924, 292), (26216, 322), (26538, 281), (26819, 267), (27086, 223), (27309, 260), (27569, 249), (27818, 248), (28066, 277), (28343, 331), (28674, 285), (28959, 237), (29196, 260), (29456, 292), (29748, 261), (30009, 167)])
    (by decide) (by decide) (by decide)
    t8_trees_ok.trees_43 t8_trees_ok.nerve_43
    (by decide +kernel)
    t8keys_shard4_ok.v_p303 t8keys_shard4_ok.l_p303 (by decide +kernel)
    (by decide +kernel) (by
    have hsp : ([.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3, .cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1, .rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0, .cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0, .rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3, .cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0, .rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000, .rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0, .rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1, .rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0, .cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1, .cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0, .rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2, .cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000, .rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000, .rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] : List PlaceChunk) = [.cells 0 7, .cells 7 2, .cells 9 1, .cells 10 1, .cells 11 3] ++ [.cells 14 4, .cells 18 2, .rows 20 0 1000, .rows 20 1000 0, .cells 21 1, .cells 22 1] ++ [.rows 23 0 1000, .rows 23 1000 0, .rows 24 0 1000, .rows 24 1000 0] ++ [.cells 25 2, .rows 27 0 1000, .rows 27 1000 0, .rows 28 0 1000, .rows 28 1000 0] ++ [.rows 29 0 1000, .rows 29 1000 0, .cells 30 3, .cells 33 1, .cells 34 4, .cells 38 3] ++ [.cells 41 1, .cells 42 2, .rows 44 0 1000, .rows 44 1000 0] ++ [.rows 45 0 1000, .rows 45 1000 0, .cells 46 2, .rows 48 0 1000] ++ [.rows 48 1000 0, .rows 49 0 1000, .rows 49 1000 1000, .rows 49 2000 0] ++ [.rows 50 0 1000, .rows 50 1000 0, .cells 51 2, .cells 53 1] ++ [.rows 54 0 1000, .rows 54 1000 0, .rows 55 0 1000, .rows 55 1000 0] ++ [.cells 56 1, .cells 57 4, .cells 61 2, .cells 63 7, .cells 70 1] ++ [.cells 71 1, .cells 72 1, .cells 73 2, .rows 75 0 1000, .rows 75 1000 0] ++ [.rows 76 0 1000, .rows 76 1000 0, .rows 77 0 1000, .rows 77 1000 0, .cells 78 2] ++ [.cells 80 1, .rows 81 0 1000, .rows 81 1000 0, .rows 82 0 1000] ++ [.rows 82 1000 0, .cells 83 1, .cells 84 3, .cells 87 1, .rows 88 0 1000] ++ [.rows 88 1000 0, .cells 89 3, .cells 92 9, .cells 101 3, .cells 104 3, .cells 107 1] := rfl
    rw [hsp]
    simp only [runPlaceChunks_append, p_303_pb0, p_303_pb1, p_303_pb2, p_303_pb3, p_303_pb4, p_303_pb5, p_303_pb6, p_303_pb7, p_303_pb8, p_303_pb9, p_303_pb10, p_303_pb11, p_303_pb12, p_303_pb13, p_303_pb14, p_303_pb15, Bool.and_self])
    (by rw [t8keys_shard4_ok.l_p303]; decide +kernel) (by
    have hsp : ([(0, 849), (849, 383), (1232, 290), (1522, 683), (2205, 535), (2740, 675), (3415, 374), (3789, 539), (4328, 472), (4800, 354), (5154, 268), (5422, 263), (5685, 321), (6006, 357), (6363, 278), (6641, 309), (6950, 265), (7215, 723), (7938, 631), (8569, 351), (8920, 649), (9569, 696), (10265, 494), (10759, 365), (11124, 358), (11482, 719), (12201, 466), (12667, 384), (13051, 317), (13368, 279), (13647, 289), (13936, 319), (14255, 379), (14634, 386), (15020, 303), (15323, 307), (15630, 354), (15984, 312), (16296, 331), (16627, 280), (16907, 344), (17251, 349), (17600, 265), (17865, 263), (18128, 323), (18451, 377), (18828, 375), (19203, 343), (19546, 291), (19837, 280), (20117, 298), (20415, 373), (20788, 320), (21108, 276), (21384, 294), (21678, 249), (21927, 225), (22152, 225), (22377, 222), (22599, 288), (22887, 272), (23159, 276), (23435, 251), (23686, 218), (23904, 264), (24168, 247), (24415, 249), (24664, 286), (24950, 318), (25268, 280), (25548, 376), (25924, 292), (26216, 322), (26538, 281), (26819, 267), (27086, 223), (27309, 260), (27569, 249), (27818, 248), (28066, 277), (28343, 331), (28674, 285), (28959, 237), (29196, 260), (29456, 292), (29748, 261), (30009, 167)] : List (ℕ × ℕ)) = [(0, 849), (849, 383), (1232, 290), (1522, 683)] ++ [(2205, 535), (2740, 675), (3415, 374), (3789, 539)] ++ [(4328, 472), (4800, 354), (5154, 268), (5422, 263)] ++ [(5685, 321), (6006, 357), (6363, 278), (6641, 309)] ++ [(6950, 265), (7215, 723), (7938, 631), (8569, 351)] ++ [(8920, 649), (9569, 696), (10265, 494), (10759, 365)] ++ [(11124, 358), (11482, 719), (12201, 466), (12667, 384)] ++ [(13051, 317), (13368, 279), (13647, 289), (13936, 319)] ++ [(14255, 379), (14634, 386), (15020, 303), (15323, 307)] ++ [(15630, 354), (15984, 312), (16296, 331), (16627, 280)] ++ [(16907, 344), (17251, 349), (17600, 265), (17865, 263)] ++ [(18128, 323), (18451, 377), (18828, 375), (19203, 343)] ++ [(19546, 291), (19837, 280), (20117, 298), (20415, 373)] ++ [(20788, 320), (21108, 276), (21384, 294), (21678, 249)] ++ [(21927, 225), (22152, 225), (22377, 222), (22599, 288)] ++ [(22887, 272), (23159, 276), (23435, 251), (23686, 218)] ++ [(23904, 264), (24168, 247), (24415, 249), (24664, 286)] ++ [(24950, 318), (25268, 280), (25548, 376), (25924, 292)] ++ [(26216, 322), (26538, 281), (26819, 267), (27086, 223)] ++ [(27309, 260), (27569, 249), (27818, 248), (28066, 277)] ++ [(28343, 331), (28674, 285), (28959, 237), (29196, 260)] ++ [(29456, 292), (29748, 261), (30009, 167)] := rfl
    rw [hsp]
    simp only [runCloseChunks_append, p_303_cb0, p_303_cb1, p_303_cb2, p_303_cb3, p_303_cb4, p_303_cb5, p_303_cb6, p_303_cb7, p_303_cb8, p_303_cb9, p_303_cb10, p_303_cb11, p_303_cb12, p_303_cb13, p_303_cb14, p_303_cb15, p_303_cb16, p_303_cb17, p_303_cb18, p_303_cb19, p_303_cb20, p_303_cb21, Bool.and_self])

theorem t8_shard_3_ok :
    ∀ e ∈ t8ShardEntries_3, PartRawOK e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  simp only [t8ShardEntries_3, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact p_part_303_ok

end Sweep
end KnotVolume
