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


-- Class map 56 (E8.97, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep56_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 56 []) (rep8 56) false false = true := by
  decide +kernel

theorem checks8_rep56_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 56 []) (rep8 56) false true = true := by
  decide +kernel

theorem checks8_rep56_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 56 []) (rep8 56) true false = true := by
  decide +kernel

theorem checks8_rep56_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 56 []) (rep8 56) true true = true := by
  decide +kernel

theorem checks8_rep56 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 56 []) (rep8 56) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep56_00 checks8_rep56_01 checks8_rep56_10 checks8_rep56_11

-- Class map 35 (E8.48, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep35_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 35 []) (rep8 35) false false = true := by
  decide +kernel

theorem checks8_rep35_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 35 []) (rep8 35) false true = true := by
  decide +kernel

theorem checks8_rep35_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 35 []) (rep8 35) true false = true := by
  decide +kernel

theorem checks8_rep35_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 35 []) (rep8 35) true true = true := by
  decide +kernel

theorem checks8_rep35 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 35 []) (rep8 35) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep35_00 checks8_rep35_01 checks8_rep35_10 checks8_rep35_11

-- Class map 11 (E8.13, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep11_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 11 []) (rep8 11) false false = true := by
  decide +kernel

theorem checks8_rep11_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 11 []) (rep8 11) false true = true := by
  decide +kernel

theorem checks8_rep11_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 11 []) (rep8 11) true false = true := by
  decide +kernel

theorem checks8_rep11_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 11 []) (rep8 11) true true = true := by
  decide +kernel

theorem checks8_rep11 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 11 []) (rep8 11) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep11_00 checks8_rep11_01 checks8_rep11_10 checks8_rep11_11


end Sweep
end KnotVolume
