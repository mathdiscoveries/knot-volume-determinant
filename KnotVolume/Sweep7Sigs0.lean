/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Headline7

/-!
# Kernel signature checks for t = 7 (depth-5 shard 0 of 4)
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem checks7_sigs_top : sig7Tree.topOK sig7Pred 5 = true := by decide +kernel

theorem checks7_sig_00000 :
    (sig7Tree.sub [false, false, false, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00001 :
    (sig7Tree.sub [false, false, false, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00010 :
    (sig7Tree.sub [false, false, false, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00011 :
    (sig7Tree.sub [false, false, false, true, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00100 :
    (sig7Tree.sub [false, false, true, false, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00101 :
    (sig7Tree.sub [false, false, true, false, true]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00110 :
    (sig7Tree.sub [false, false, true, true, false]).all sig7Pred = true := by
  decide +kernel

theorem checks7_sig_00111 :
    (sig7Tree.sub [false, false, true, true, true]).all sig7Pred = true := by
  decide +kernel

end Sweep
end KnotVolume
