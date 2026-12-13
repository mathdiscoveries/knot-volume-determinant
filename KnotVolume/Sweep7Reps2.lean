/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 2 of 10: reps 7..9)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep7 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 7 []) (rep7 7) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep8 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 8 []) (rep7 8) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep9 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 9 []) (rep7 9) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

end Sweep
end KnotVolume
