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


-- Class map 61 (E8.143, 6561 twist-reduced parts, mode=bits4_hi_a)

theorem checks8_rep61_1000 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) true false false false = true := by
  decide +kernel

theorem checks8_rep61_1001 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) true false false true = true := by
  decide +kernel

theorem checks8_rep61_1010 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) true false true false = true := by
  decide +kernel

theorem checks8_rep61_1011 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) true false true true = true := by
  decide +kernel


end Sweep
end KnotVolume
