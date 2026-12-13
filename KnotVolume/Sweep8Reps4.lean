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


-- Class map 46 (E8.76, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep46_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) false false false = true := by
  decide +kernel

theorem checks8_rep46_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) false false true = true := by
  decide +kernel

theorem checks8_rep46_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) false true false = true := by
  decide +kernel

theorem checks8_rep46_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) false true true = true := by
  decide +kernel

theorem checks8_rep46_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) true false false = true := by
  decide +kernel

theorem checks8_rep46_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) true false true = true := by
  decide +kernel

theorem checks8_rep46_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) true true false = true := by
  decide +kernel

theorem checks8_rep46_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) true true true = true := by
  decide +kernel

theorem checks8_rep46 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 46 []) (rep8 46) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep46_000 checks8_rep46_001 checks8_rep46_010 checks8_rep46_011 checks8_rep46_100 checks8_rep46_101 checks8_rep46_110 checks8_rep46_111

-- Class map 29 (E8.40, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep29_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 29 []) (rep8 29) false false = true := by
  decide +kernel

theorem checks8_rep29_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 29 []) (rep8 29) false true = true := by
  decide +kernel

theorem checks8_rep29_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 29 []) (rep8 29) true false = true := by
  decide +kernel

theorem checks8_rep29_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 29 []) (rep8 29) true true = true := by
  decide +kernel

theorem checks8_rep29 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 29 []) (rep8 29) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep29_00 checks8_rep29_01 checks8_rep29_10 checks8_rep29_11

-- Class map 16 (E8.22, 225 twist-reduced parts, mode=fast)

theorem checks8_rep16 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 16 []) (rep8 16) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
