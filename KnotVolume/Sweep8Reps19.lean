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


-- Class map 36 (E8.49, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep36_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 36 []) (rep8 36) false false = true := by
  decide +kernel

theorem checks8_rep36_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 36 []) (rep8 36) false true = true := by
  decide +kernel

theorem checks8_rep36_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 36 []) (rep8 36) true false = true := by
  decide +kernel

theorem checks8_rep36_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 36 []) (rep8 36) true true = true := by
  decide +kernel

theorem checks8_rep36 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 36 []) (rep8 36) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep36_00 checks8_rep36_01 checks8_rep36_10 checks8_rep36_11

-- Class map 54 (E8.93, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep54_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 54 []) (rep8 54) false false = true := by
  decide +kernel

theorem checks8_rep54_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 54 []) (rep8 54) false true = true := by
  decide +kernel

theorem checks8_rep54_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 54 []) (rep8 54) true false = true := by
  decide +kernel

theorem checks8_rep54_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 54 []) (rep8 54) true true = true := by
  decide +kernel

theorem checks8_rep54 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 54 []) (rep8 54) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep54_00 checks8_rep54_01 checks8_rep54_10 checks8_rep54_11

-- Class map 45 (E8.74, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep45_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 45 []) (rep8 45) false false = true := by
  decide +kernel

theorem checks8_rep45_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 45 []) (rep8 45) false true = true := by
  decide +kernel

theorem checks8_rep45_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 45 []) (rep8 45) true false = true := by
  decide +kernel

theorem checks8_rep45_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 45 []) (rep8 45) true true = true := by
  decide +kernel

theorem checks8_rep45 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 45 []) (rep8 45) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep45_00 checks8_rep45_01 checks8_rep45_10 checks8_rep45_11

-- Class map 18 (E8.25, 245 twist-reduced parts, mode=fast)

theorem checks8_rep18 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 18 []) (rep8 18) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
