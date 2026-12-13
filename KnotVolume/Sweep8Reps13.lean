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


-- Class map 52 (E8.85, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep52_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 52 []) (rep8 52) false false = true := by
  decide +kernel

theorem checks8_rep52_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 52 []) (rep8 52) false true = true := by
  decide +kernel

theorem checks8_rep52_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 52 []) (rep8 52) true false = true := by
  decide +kernel

theorem checks8_rep52_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 52 []) (rep8 52) true true = true := by
  decide +kernel

theorem checks8_rep52 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 52 []) (rep8 52) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep52_00 checks8_rep52_01 checks8_rep52_10 checks8_rep52_11

-- Class map 31 (E8.43, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep31_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 31 []) (rep8 31) false false = true := by
  decide +kernel

theorem checks8_rep31_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 31 []) (rep8 31) false true = true := by
  decide +kernel

theorem checks8_rep31_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 31 []) (rep8 31) true false = true := by
  decide +kernel

theorem checks8_rep31_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 31 []) (rep8 31) true true = true := by
  decide +kernel

theorem checks8_rep31 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 31 []) (rep8 31) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep31_00 checks8_rep31_01 checks8_rep31_10 checks8_rep31_11

-- Class map 5 (E8.06, 405 twist-reduced parts, mode=bits2)

theorem checks8_rep5_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 5 []) (rep8 5) false false = true := by
  decide +kernel

theorem checks8_rep5_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 5 []) (rep8 5) false true = true := by
  decide +kernel

theorem checks8_rep5_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 5 []) (rep8 5) true false = true := by
  decide +kernel

theorem checks8_rep5_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 5 []) (rep8 5) true true = true := by
  decide +kernel

theorem checks8_rep5 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 5 []) (rep8 5) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep5_00 checks8_rep5_01 checks8_rep5_10 checks8_rep5_11


end Sweep
end KnotVolume
