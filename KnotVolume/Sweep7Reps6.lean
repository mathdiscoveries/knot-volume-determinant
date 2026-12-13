/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 6 of 10: rep 13)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep13_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 13 []) (rep7 13) false = true := by
  decide +kernel

theorem checks7_rep13_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 13 []) (rep7 13) true = true := by
  decide +kernel

theorem checks7_rep13 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 13 []) (rep7 13) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep13_0 checks7_rep13_1

end Sweep
end KnotVolume
