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


-- Class map 53 (E8.86, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep53_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) false false false = true := by
  decide +kernel

theorem checks8_rep53_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) false false true = true := by
  decide +kernel

theorem checks8_rep53_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) false true false = true := by
  decide +kernel

theorem checks8_rep53_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) false true true = true := by
  decide +kernel

theorem checks8_rep53_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) true false false = true := by
  decide +kernel

theorem checks8_rep53_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) true false true = true := by
  decide +kernel

theorem checks8_rep53_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) true true false = true := by
  decide +kernel

theorem checks8_rep53_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) true true true = true := by
  decide +kernel

theorem checks8_rep53 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 53 []) (rep8 53) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep53_000 checks8_rep53_001 checks8_rep53_010 checks8_rep53_011 checks8_rep53_100 checks8_rep53_101 checks8_rep53_110 checks8_rep53_111

-- Class map 30 (E8.41, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep30_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 30 []) (rep8 30) false false = true := by
  decide +kernel

theorem checks8_rep30_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 30 []) (rep8 30) false true = true := by
  decide +kernel

theorem checks8_rep30_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 30 []) (rep8 30) true false = true := by
  decide +kernel

theorem checks8_rep30_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 30 []) (rep8 30) true true = true := by
  decide +kernel

theorem checks8_rep30 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 30 []) (rep8 30) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep30_00 checks8_rep30_01 checks8_rep30_10 checks8_rep30_11

-- Class map 47 (E8.77, 225 twist-reduced parts, mode=fast)

theorem checks8_rep47 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 47 []) (rep8 47) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
