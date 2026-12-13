/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel signature checks for t = 7 (depth-5 shard 2 of 4)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_sig_10000 :
    (sig7Tree.sub [true, false, false, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10001 :
    (sig7Tree.sub [true, false, false, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10010 :
    (sig7Tree.sub [true, false, false, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10011 :
    (sig7Tree.sub [true, false, false, true, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10100 :
    (sig7Tree.sub [true, false, true, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10101 :
    (sig7Tree.sub [true, false, true, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10110 :
    (sig7Tree.sub [true, false, true, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_10111 :
    (sig7Tree.sub [true, false, true, true, true]).all sig7Pred = true := by
  decide +kernel

end Sweep
end KnotVolume
