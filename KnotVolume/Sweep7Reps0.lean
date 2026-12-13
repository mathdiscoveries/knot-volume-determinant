/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 0 of 10: reps 0..4)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep0 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 0 []) (rep7 0) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep1 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 1 []) (rep7 1) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep2 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 2 []) (rep7 2) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep3 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 3 []) (rep7 3) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

theorem checks7_rep4 :
    checkRep nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 4 []) (rep7 4) = true := by
  rw [← checkRepFast_eq]
  decide +kernel

end Sweep
end KnotVolume
