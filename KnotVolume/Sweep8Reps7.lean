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


-- Class map 39 (E8.52, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep39_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) false false false = true := by
  decide +kernel

theorem checks8_rep39_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) false false true = true := by
  decide +kernel

theorem checks8_rep39_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) false true false = true := by
  decide +kernel

theorem checks8_rep39_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) false true true = true := by
  decide +kernel

theorem checks8_rep39_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) true false false = true := by
  decide +kernel

theorem checks8_rep39_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) true false true = true := by
  decide +kernel

theorem checks8_rep39_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) true true false = true := by
  decide +kernel

theorem checks8_rep39_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) true true true = true := by
  decide +kernel

theorem checks8_rep39 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 39 []) (rep8 39) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep39_000 checks8_rep39_001 checks8_rep39_010 checks8_rep39_011 checks8_rep39_100 checks8_rep39_101 checks8_rep39_110 checks8_rep39_111

-- Class map 25 (E8.33, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep25_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 25 []) (rep8 25) false false = true := by
  decide +kernel

theorem checks8_rep25_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 25 []) (rep8 25) false true = true := by
  decide +kernel

theorem checks8_rep25_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 25 []) (rep8 25) true false = true := by
  decide +kernel

theorem checks8_rep25_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 25 []) (rep8 25) true true = true := by
  decide +kernel

theorem checks8_rep25 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 25 []) (rep8 25) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep25_00 checks8_rep25_01 checks8_rep25_10 checks8_rep25_11

-- Class map 7 (E8.09, 225 twist-reduced parts, mode=fast)

theorem checks8_rep7 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 7 []) (rep8 7) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
