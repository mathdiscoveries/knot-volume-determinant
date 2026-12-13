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


-- Class map 42 (E8.57, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep42_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 42 []) (rep8 42) false false = true := by
  decide +kernel

theorem checks8_rep42_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 42 []) (rep8 42) false true = true := by
  decide +kernel

theorem checks8_rep42_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 42 []) (rep8 42) true false = true := by
  decide +kernel

theorem checks8_rep42_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 42 []) (rep8 42) true true = true := by
  decide +kernel

theorem checks8_rep42 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 42 []) (rep8 42) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep42_00 checks8_rep42_01 checks8_rep42_10 checks8_rep42_11

-- Class map 14 (E8.16, 945 twist-reduced parts, mode=bits2)

theorem checks8_rep14_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 14 []) (rep8 14) false false = true := by
  decide +kernel

theorem checks8_rep14_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 14 []) (rep8 14) false true = true := by
  decide +kernel

theorem checks8_rep14_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 14 []) (rep8 14) true false = true := by
  decide +kernel

theorem checks8_rep14_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 14 []) (rep8 14) true true = true := by
  decide +kernel

theorem checks8_rep14 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 14 []) (rep8 14) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep14_00 checks8_rep14_01 checks8_rep14_10 checks8_rep14_11

-- Class map 17 (E8.23, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep17_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 17 []) (rep8 17) false false = true := by
  decide +kernel

theorem checks8_rep17_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 17 []) (rep8 17) false true = true := by
  decide +kernel

theorem checks8_rep17_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 17 []) (rep8 17) true false = true := by
  decide +kernel

theorem checks8_rep17_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 17 []) (rep8 17) true true = true := by
  decide +kernel

theorem checks8_rep17 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 17 []) (rep8 17) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep17_00 checks8_rep17_01 checks8_rep17_10 checks8_rep17_11

-- Class map 10 (E8.12, 81 twist-reduced parts, mode=fast)

theorem checks8_rep10 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 10 []) (rep8 10) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
