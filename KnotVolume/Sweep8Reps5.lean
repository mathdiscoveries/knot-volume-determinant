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


-- Class map 44 (E8.72, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep44_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) false false false = true := by
  decide +kernel

theorem checks8_rep44_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) false false true = true := by
  decide +kernel

theorem checks8_rep44_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) false true false = true := by
  decide +kernel

theorem checks8_rep44_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) false true true = true := by
  decide +kernel

theorem checks8_rep44_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) true false false = true := by
  decide +kernel

theorem checks8_rep44_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) true false true = true := by
  decide +kernel

theorem checks8_rep44_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) true true false = true := by
  decide +kernel

theorem checks8_rep44_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) true true true = true := by
  decide +kernel

theorem checks8_rep44 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 44 []) (rep8 44) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep44_000 checks8_rep44_001 checks8_rep44_010 checks8_rep44_011 checks8_rep44_100 checks8_rep44_101 checks8_rep44_110 checks8_rep44_111

-- Class map 27 (E8.36, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep27_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 27 []) (rep8 27) false false = true := by
  decide +kernel

theorem checks8_rep27_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 27 []) (rep8 27) false true = true := by
  decide +kernel

theorem checks8_rep27_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 27 []) (rep8 27) true false = true := by
  decide +kernel

theorem checks8_rep27_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 27 []) (rep8 27) true true = true := by
  decide +kernel

theorem checks8_rep27 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 27 []) (rep8 27) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep27_00 checks8_rep27_01 checks8_rep27_10 checks8_rep27_11

-- Class map 9 (E8.11, 225 twist-reduced parts, mode=fast)

theorem checks8_rep9 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 9 []) (rep8 9) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
