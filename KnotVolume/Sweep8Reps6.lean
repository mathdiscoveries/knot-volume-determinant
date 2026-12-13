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


-- Class map 43 (E8.71, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep43_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) false false false = true := by
  decide +kernel

theorem checks8_rep43_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) false false true = true := by
  decide +kernel

theorem checks8_rep43_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) false true false = true := by
  decide +kernel

theorem checks8_rep43_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) false true true = true := by
  decide +kernel

theorem checks8_rep43_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) true false false = true := by
  decide +kernel

theorem checks8_rep43_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) true false true = true := by
  decide +kernel

theorem checks8_rep43_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) true true false = true := by
  decide +kernel

theorem checks8_rep43_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) true true true = true := by
  decide +kernel

theorem checks8_rep43 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 43 []) (rep8 43) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep43_000 checks8_rep43_001 checks8_rep43_010 checks8_rep43_011 checks8_rep43_100 checks8_rep43_101 checks8_rep43_110 checks8_rep43_111

-- Class map 26 (E8.35, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep26_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 26 []) (rep8 26) false false = true := by
  decide +kernel

theorem checks8_rep26_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 26 []) (rep8 26) false true = true := by
  decide +kernel

theorem checks8_rep26_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 26 []) (rep8 26) true false = true := by
  decide +kernel

theorem checks8_rep26_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 26 []) (rep8 26) true true = true := by
  decide +kernel

theorem checks8_rep26 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 26 []) (rep8 26) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep26_00 checks8_rep26_01 checks8_rep26_10 checks8_rep26_11

-- Class map 8 (E8.10, 225 twist-reduced parts, mode=fast)

theorem checks8_rep8 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 8 []) (rep8 8) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
