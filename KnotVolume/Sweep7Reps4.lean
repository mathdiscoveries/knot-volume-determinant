/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 4 of 10: rep 11)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep11_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 11 []) (rep7 11) false = true := by
  decide +kernel

theorem checks7_rep11_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 11 []) (rep7 11) true = true := by
  decide +kernel

theorem checks7_rep11 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 11 []) (rep7 11) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep11_0 checks7_rep11_1

end Sweep
end KnotVolume
