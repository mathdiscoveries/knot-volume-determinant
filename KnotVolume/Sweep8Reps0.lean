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


-- Class map 61 (E8.143, 6561 twist-reduced parts, mode=bits4_lo)

theorem checks8_rep61_0000 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false false false false = true := by
  decide +kernel

theorem checks8_rep61_0001 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false false false true = true := by
  decide +kernel

theorem checks8_rep61_0010 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false false true false = true := by
  decide +kernel

theorem checks8_rep61_0011 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false false true true = true := by
  decide +kernel

theorem checks8_rep61_0100 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false true false false = true := by
  decide +kernel

theorem checks8_rep61_0101 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false true false true = true := by
  decide +kernel

theorem checks8_rep61_0110 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false true true false = true := by
  decide +kernel

theorem checks8_rep61_0111 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) false true true true = true := by
  decide +kernel


end Sweep
end KnotVolume
