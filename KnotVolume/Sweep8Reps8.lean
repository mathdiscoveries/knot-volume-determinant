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


-- Class map 34 (E8.47, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep34_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) false false false = true := by
  decide +kernel

theorem checks8_rep34_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) false false true = true := by
  decide +kernel

theorem checks8_rep34_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) false true false = true := by
  decide +kernel

theorem checks8_rep34_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) false true true = true := by
  decide +kernel

theorem checks8_rep34_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) true false false = true := by
  decide +kernel

theorem checks8_rep34_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) true false true = true := by
  decide +kernel

theorem checks8_rep34_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) true true false = true := by
  decide +kernel

theorem checks8_rep34_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) true true true = true := by
  decide +kernel

theorem checks8_rep34 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 34 []) (rep8 34) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep34_000 checks8_rep34_001 checks8_rep34_010 checks8_rep34_011 checks8_rep34_100 checks8_rep34_101 checks8_rep34_110 checks8_rep34_111

-- Class map 23 (E8.31, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep23_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 23 []) (rep8 23) false false = true := by
  decide +kernel

theorem checks8_rep23_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 23 []) (rep8 23) false true = true := by
  decide +kernel

theorem checks8_rep23_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 23 []) (rep8 23) true false = true := by
  decide +kernel

theorem checks8_rep23_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 23 []) (rep8 23) true true = true := by
  decide +kernel

theorem checks8_rep23 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 23 []) (rep8 23) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep23_00 checks8_rep23_01 checks8_rep23_10 checks8_rep23_11

-- Class map 6 (E8.08, 225 twist-reduced parts, mode=fast)

theorem checks8_rep6 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 6 []) (rep8 6) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
