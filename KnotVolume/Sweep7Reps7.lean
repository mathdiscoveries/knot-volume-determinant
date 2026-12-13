/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 7 of 10: reps 16, 17)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep16_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 16 []) (rep7 16) false = true := by
  decide +kernel

theorem checks7_rep16_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 16 []) (rep7 16) true = true := by
  decide +kernel

theorem checks7_rep16 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 16 []) (rep7 16) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep16_0 checks7_rep16_1

theorem checks7_rep17_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 17 []) (rep7 17) false = true := by
  decide +kernel

theorem checks7_rep17_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 17 []) (rep7 17) true = true := by
  decide +kernel

theorem checks7_rep17 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 17 []) (rep7 17) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep17_0 checks7_rep17_1

end Sweep
end KnotVolume
