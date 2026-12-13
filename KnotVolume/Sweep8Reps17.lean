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


-- Class map 38 (E8.51, 1125 twist-reduced parts, mode=bits2)

theorem checks8_rep38_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 38 []) (rep8 38) false false = true := by
  decide +kernel

theorem checks8_rep38_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 38 []) (rep8 38) false true = true := by
  decide +kernel

theorem checks8_rep38_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 38 []) (rep8 38) true false = true := by
  decide +kernel

theorem checks8_rep38_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 38 []) (rep8 38) true true = true := by
  decide +kernel

theorem checks8_rep38 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 38 []) (rep8 38) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep38_00 checks8_rep38_01 checks8_rep38_10 checks8_rep38_11

-- Class map 59 (E8.120, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep59_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 59 []) (rep8 59) false false = true := by
  decide +kernel

theorem checks8_rep59_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 59 []) (rep8 59) false true = true := by
  decide +kernel

theorem checks8_rep59_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 59 []) (rep8 59) true false = true := by
  decide +kernel

theorem checks8_rep59_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 59 []) (rep8 59) true true = true := by
  decide +kernel

theorem checks8_rep59 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 59 []) (rep8 59) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep59_00 checks8_rep59_01 checks8_rep59_10 checks8_rep59_11

-- Class map 49 (E8.79, 625 twist-reduced parts, mode=bits2)

theorem checks8_rep49_00 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 49 []) (rep8 49) false false = true := by
  decide +kernel

theorem checks8_rep49_01 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 49 []) (rep8 49) false true = true := by
  decide +kernel

theorem checks8_rep49_10 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 49 []) (rep8 49) true false = true := by
  decide +kernel

theorem checks8_rep49_11 :
    checkRepFirstStageBits2 sig8Tree (survivorPartsByRep8.getD 49 []) (rep8 49) true true = true := by
  decide +kernel

theorem checks8_rep49 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 49 []) (rep8 49) = true :=
  checkRepFirstStage_of_bits2 _ _ _ checks8_rep49_00 checks8_rep49_01 checks8_rep49_10 checks8_rep49_11

-- Class map 22 (E8.30, 245 twist-reduced parts, mode=fast)

theorem checks8_rep22 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 22 []) (rep8 22) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel

-- Class map 0 (E8.01, 17 twist-reduced parts, mode=fast)

theorem checks8_rep0 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 0 []) (rep8 0) = true := by
  rw [← checkRepFirstStageFast_eq]
  decide +kernel


end Sweep
end KnotVolume
