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


-- Class map 21 (E8.29, 1701 twist-reduced parts, mode=bits3)

theorem checks8_rep21_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) false false false = true := by
  decide +kernel

theorem checks8_rep21_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) false false true = true := by
  decide +kernel

theorem checks8_rep21_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) false true false = true := by
  decide +kernel

theorem checks8_rep21_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) false true true = true := by
  decide +kernel

theorem checks8_rep21_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) true false false = true := by
  decide +kernel

theorem checks8_rep21_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) true false true = true := by
  decide +kernel

theorem checks8_rep21_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) true true false = true := by
  decide +kernel

theorem checks8_rep21_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) true true true = true := by
  decide +kernel

theorem checks8_rep21 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 21 []) (rep8 21) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep21_000 checks8_rep21_001 checks8_rep21_010 checks8_rep21_011 checks8_rep21_100 checks8_rep21_101 checks8_rep21_110 checks8_rep21_111

-- Class map 51 (E8.82, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep51_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 51 []) (rep8 51) false false = true := by
  decide +kernel

theorem checks8_rep51_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 51 []) (rep8 51) false true = true := by
  decide +kernel

theorem checks8_rep51_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 51 []) (rep8 51) true false = true := by
  decide +kernel

theorem checks8_rep51_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 51 []) (rep8 51) true true = true := by
  decide +kernel

theorem checks8_rep51 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 51 []) (rep8 51) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep51_00 checks8_rep51_01 checks8_rep51_10 checks8_rep51_11

-- Class map 28 (E8.37, 245 twist-reduced parts, mode=fast)

theorem checks8_rep28 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 28 []) (rep8 28) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel

-- Class map 2 (E8.03, 165 twist-reduced parts, mode=fast)

theorem checks8_rep2 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 2 []) (rep8 2) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
