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


-- Class map 41 (E8.54, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep41_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 41 []) (rep8 41) false false = true := by
  decide +kernel

theorem checks8_rep41_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 41 []) (rep8 41) false true = true := by
  decide +kernel

theorem checks8_rep41_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 41 []) (rep8 41) true false = true := by
  decide +kernel

theorem checks8_rep41_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 41 []) (rep8 41) true true = true := by
  decide +kernel

theorem checks8_rep41 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 41 []) (rep8 41) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep41_00 checks8_rep41_01 checks8_rep41_10 checks8_rep41_11

-- Class map 13 (E8.15, 945 twist-reduced parts, mode=bits2)

theorem checks8_rep13_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 13 []) (rep8 13) false false = true := by
  decide +kernel

theorem checks8_rep13_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 13 []) (rep8 13) false true = true := by
  decide +kernel

theorem checks8_rep13_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 13 []) (rep8 13) true false = true := by
  decide +kernel

theorem checks8_rep13_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 13 []) (rep8 13) true true = true := by
  decide +kernel

theorem checks8_rep13 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 13 []) (rep8 13) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep13_00 checks8_rep13_01 checks8_rep13_10 checks8_rep13_11

-- Class map 12 (E8.14, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep12_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 12 []) (rep8 12) false false = true := by
  decide +kernel

theorem checks8_rep12_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 12 []) (rep8 12) false true = true := by
  decide +kernel

theorem checks8_rep12_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 12 []) (rep8 12) true false = true := by
  decide +kernel

theorem checks8_rep12_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 12 []) (rep8 12) true true = true := by
  decide +kernel

theorem checks8_rep12 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 12 []) (rep8 12) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep12_00 checks8_rep12_01 checks8_rep12_10 checks8_rep12_11

-- Class map 3 (E8.04, 77 twist-reduced parts, mode=fast)

theorem checks8_rep3 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 3 []) (rep8 3) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
