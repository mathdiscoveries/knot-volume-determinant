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


-- Class map 33 (E8.46, 2025 twist-reduced parts, mode=bits3)

theorem checks8_rep33_000 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) false false false = true := by
  decide +kernel

theorem checks8_rep33_001 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) false false true = true := by
  decide +kernel

theorem checks8_rep33_010 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) false true false = true := by
  decide +kernel

theorem checks8_rep33_011 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) false true true = true := by
  decide +kernel

theorem checks8_rep33_100 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) true false false = true := by
  decide +kernel

theorem checks8_rep33_101 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) true false true = true := by
  decide +kernel

theorem checks8_rep33_110 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) true true false = true := by
  decide +kernel

theorem checks8_rep33_111 :
    checkRepFirstStageBits3 sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) true true true = true := by
  decide +kernel

theorem checks8_rep33 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 33 []) (rep8 33) = true :=
  checkRepFirstStage_of_bits3 _ _ _ checks8_rep33_000 checks8_rep33_001 checks8_rep33_010 checks8_rep33_011 checks8_rep33_100 checks8_rep33_101 checks8_rep33_110 checks8_rep33_111

-- Class map 20 (E8.27, 525 twist-reduced parts, mode=bits2)

theorem checks8_rep20_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 20 []) (rep8 20) false false = true := by
  decide +kernel

theorem checks8_rep20_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 20 []) (rep8 20) false true = true := by
  decide +kernel

theorem checks8_rep20_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 20 []) (rep8 20) true false = true := by
  decide +kernel

theorem checks8_rep20_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 20 []) (rep8 20) true true = true := by
  decide +kernel

theorem checks8_rep20 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 20 []) (rep8 20) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep20_00 checks8_rep20_01 checks8_rep20_10 checks8_rep20_11

-- Class map 4 (E8.05, 189 twist-reduced parts, mode=fast)

theorem checks8_rep4 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 4 []) (rep8 4) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
