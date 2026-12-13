/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 3 of 10: reps 10, 15)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep10_0 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 10 []) (rep7 10) false = true := by
  decide +kernel

theorem checks7_rep10_1 :
    checkRepFastBit nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 10 []) (rep7 10) true = true := by
  decide +kernel

theorem checks7_rep10 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 10 []) (rep7 10) = true :=
  checkRep_of_bits _ _ _ _ _ checks7_rep10_0 checks7_rep10_1

theorem checks7_rep15 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 15 []) (rep7 15) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

end Sweep
end KnotVolume
