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


-- Class map 55 (E8.95, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep55_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 55 []) (rep8 55) false false = true := by
  decide +kernel

theorem checks8_rep55_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 55 []) (rep8 55) false true = true := by
  decide +kernel

theorem checks8_rep55_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 55 []) (rep8 55) true false = true := by
  decide +kernel

theorem checks8_rep55_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 55 []) (rep8 55) true true = true := by
  decide +kernel

theorem checks8_rep55 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 55 []) (rep8 55) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep55_00 checks8_rep55_01 checks8_rep55_10 checks8_rep55_11

-- Class map 32 (E8.44, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep32_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 32 []) (rep8 32) false false = true := by
  decide +kernel

theorem checks8_rep32_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 32 []) (rep8 32) false true = true := by
  decide +kernel

theorem checks8_rep32_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 32 []) (rep8 32) true false = true := by
  decide +kernel

theorem checks8_rep32_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 32 []) (rep8 32) true true = true := by
  decide +kernel

theorem checks8_rep32 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 32 []) (rep8 32) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep32_00 checks8_rep32_01 checks8_rep32_10 checks8_rep32_11

-- Class map 15 (E8.17, 441 twist-reduced parts, mode=bits2)

theorem checks8_rep15_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 15 []) (rep8 15) false false = true := by
  decide +kernel

theorem checks8_rep15_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 15 []) (rep8 15) false true = true := by
  decide +kernel

theorem checks8_rep15_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 15 []) (rep8 15) true false = true := by
  decide +kernel

theorem checks8_rep15_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 15 []) (rep8 15) true true = true := by
  decide +kernel

theorem checks8_rep15 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 15 []) (rep8 15) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep15_00 checks8_rep15_01 checks8_rep15_10 checks8_rep15_11


end Sweep
end KnotVolume
