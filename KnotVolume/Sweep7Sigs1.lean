/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel signature checks for t = 7 (depth-5 shard 1 of 4)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_sig_01000 :
    (sig7Tree.sub [false, true, false, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01001 :
    (sig7Tree.sub [false, true, false, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01010 :
    (sig7Tree.sub [false, true, false, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01011 :
    (sig7Tree.sub [false, true, false, true, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01100 :
    (sig7Tree.sub [false, true, true, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01101 :
    (sig7Tree.sub [false, true, true, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01110 :
    (sig7Tree.sub [false, true, true, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_01111 :
    (sig7Tree.sub [false, true, true, true, true]).all sig7Pred = true := by
  decide +kernel

end Sweep
end KnotVolume
