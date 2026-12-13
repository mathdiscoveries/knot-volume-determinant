/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.Sweep8SigData2

@[expose] public section

namespace KnotVolume
namespace Sweep


theorem checks8_sig2_10000 :
    (sig8Sub2.sub [true, false, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10001 :
    (sig8Sub2.sub [true, false, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10010 :
    (sig8Sub2.sub [true, false, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10011 :
    (sig8Sub2.sub [true, false, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10100 :
    (sig8Sub2.sub [true, false, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10101 :
    (sig8Sub2.sub [true, false, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10110 :
    (sig8Sub2.sub [true, false, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_10111 :
    (sig8Sub2.sub [true, false, true, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11000 :
    (sig8Sub2.sub [true, true, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11001 :
    (sig8Sub2.sub [true, true, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11010 :
    (sig8Sub2.sub [true, true, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11011 :
    (sig8Sub2.sub [true, true, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11100 :
    (sig8Sub2.sub [true, true, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11101 :
    (sig8Sub2.sub [true, true, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11110 :
    (sig8Sub2.sub [true, true, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_11111 :
    (sig8Sub2.sub [true, true, true, true, true]).all sig8Pred = true := by
  decide +kernel


end Sweep
end KnotVolume
