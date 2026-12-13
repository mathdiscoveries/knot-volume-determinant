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


-- Class map 57 (E8.102, 3645 twist-reduced parts, mode=bits4_hi)

theorem checks8_rep57_1000 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true false false false = true := by
  decide +kernel

theorem checks8_rep57_1001 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true false false true = true := by
  decide +kernel

theorem checks8_rep57_1010 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true false true false = true := by
  decide +kernel

theorem checks8_rep57_1011 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true false true true = true := by
  decide +kernel

theorem checks8_rep57_1100 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true true false false = true := by
  decide +kernel

theorem checks8_rep57_1101 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true true false true = true := by
  decide +kernel

theorem checks8_rep57_1110 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true true true false = true := by
  decide +kernel

theorem checks8_rep57_1111 :
    checkRepFirstStageBits4 sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) true true true true = true := by
  decide +kernel


end Sweep
end KnotVolume
