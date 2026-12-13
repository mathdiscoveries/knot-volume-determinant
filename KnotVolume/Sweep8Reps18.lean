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


-- Class map 37 (E8.50, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep37_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 37 []) (rep8 37) false false = true := by
  decide +kernel

theorem checks8_rep37_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 37 []) (rep8 37) false true = true := by
  decide +kernel

theorem checks8_rep37_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 37 []) (rep8 37) true false = true := by
  decide +kernel

theorem checks8_rep37_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 37 []) (rep8 37) true true = true := by
  decide +kernel

theorem checks8_rep37 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 37 []) (rep8 37) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep37_00 checks8_rep37_01 checks8_rep37_10 checks8_rep37_11

-- Class map 58 (E8.107, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep58_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 58 []) (rep8 58) false false = true := by
  decide +kernel

theorem checks8_rep58_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 58 []) (rep8 58) false true = true := by
  decide +kernel

theorem checks8_rep58_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 58 []) (rep8 58) true false = true := by
  decide +kernel

theorem checks8_rep58_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 58 []) (rep8 58) true true = true := by
  decide +kernel

theorem checks8_rep58 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 58 []) (rep8 58) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep58_00 checks8_rep58_01 checks8_rep58_10 checks8_rep58_11

-- Class map 48 (E8.78, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep48_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 48 []) (rep8 48) false false = true := by
  decide +kernel

theorem checks8_rep48_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 48 []) (rep8 48) false true = true := by
  decide +kernel

theorem checks8_rep48_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 48 []) (rep8 48) true false = true := by
  decide +kernel

theorem checks8_rep48_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 48 []) (rep8 48) true true = true := by
  decide +kernel

theorem checks8_rep48 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 48 []) (rep8 48) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep48_00 checks8_rep48_01 checks8_rep48_10 checks8_rep48_11

-- Class map 19 (E8.26, 245 twist-reduced parts, mode=fast)

theorem checks8_rep19 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 19 []) (rep8 19) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
