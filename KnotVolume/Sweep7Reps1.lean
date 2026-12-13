/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 1 of 10: reps 5..6)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep5_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 5 []) (rep7 5) false = true := by
  decide +kernel

theorem checks7_rep5_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 5 []) (rep7 5) true = true := by
  decide +kernel

theorem checks7_rep5 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 5 []) (rep7 5) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep5_0 checks7_rep5_1

theorem checks7_rep6 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 6 []) (rep7 6) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

end Sweep
end KnotVolume
