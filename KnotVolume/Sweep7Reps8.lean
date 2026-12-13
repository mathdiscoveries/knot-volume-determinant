/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel class-map sweep checks for t = 7 (rep shard 8 of 10: rep 14 / E7.21, bit0 = false)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_rep14_00 :
    checkRepFastBits2 nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 14 []) (rep7 14) false false =
      true := by
  decide +kernel

theorem checks7_rep14_01 :
    checkRepFastBits2 nerveTable7 bcbFloor7 sig7Tree (lefts7.getD 14 []) (rep7 14) false true =
      true := by
  decide +kernel

end Sweep
end KnotVolume
