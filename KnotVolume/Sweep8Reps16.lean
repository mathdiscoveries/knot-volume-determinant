/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.Sweep8Tree

@[expose] public section

namespace KnotVolume
namespace Sweep


-- Class map 40 (E8.53, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep40_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 40 []) (rep8 40) false false = true := by
  decide +kernel

theorem checks8_rep40_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 40 []) (rep8 40) false true = true := by
  decide +kernel

theorem checks8_rep40_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 40 []) (rep8 40) true false = true := by
  decide +kernel

theorem checks8_rep40_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 40 []) (rep8 40) true true = true := by
  decide +kernel

theorem checks8_rep40 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 40 []) (rep8 40) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep40_00 checks8_rep40_01 checks8_rep40_10 checks8_rep40_11

-- Class map 60 (E8.122, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep60_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 60 []) (rep8 60) false false = true := by
  decide +kernel

theorem checks8_rep60_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 60 []) (rep8 60) false true = true := by
  decide +kernel

theorem checks8_rep60_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 60 []) (rep8 60) true false = true := by
  decide +kernel

theorem checks8_rep60_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 60 []) (rep8 60) true true = true := by
  decide +kernel

theorem checks8_rep60 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 60 []) (rep8 60) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep60_00 checks8_rep60_01 checks8_rep60_10 checks8_rep60_11

-- Class map 50 (E8.81, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep50_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 50 []) (rep8 50) false false = true := by
  decide +kernel

theorem checks8_rep50_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 50 []) (rep8 50) false true = true := by
  decide +kernel

theorem checks8_rep50_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 50 []) (rep8 50) true false = true := by
  decide +kernel

theorem checks8_rep50_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 50 []) (rep8 50) true true = true := by
  decide +kernel

theorem checks8_rep50 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 50 []) (rep8 50) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep50_00 checks8_rep50_01 checks8_rep50_10 checks8_rep50_11

-- Class map 24 (E8.32, 245 twist-reduced parts, mode=fast)

theorem checks8_rep24 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 24 []) (rep8 24) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel

-- Class map 1 (E8.02, 65 twist-reduced parts, mode=fast)

theorem checks8_rep1 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 1 []) (rep8 1) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
