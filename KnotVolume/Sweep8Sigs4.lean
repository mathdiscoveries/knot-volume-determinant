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


theorem checks8_sig2_top : sig8Sub2.topOK sig8Pred 5 = true := by decide +kernel

theorem checks8_sig2_00000 :
    (sig8Sub2.sub [false, false, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00001 :
    (sig8Sub2.sub [false, false, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00010 :
    (sig8Sub2.sub [false, false, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00011 :
    (sig8Sub2.sub [false, false, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00100 :
    (sig8Sub2.sub [false, false, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00101 :
    (sig8Sub2.sub [false, false, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00110 :
    (sig8Sub2.sub [false, false, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_00111 :
    (sig8Sub2.sub [false, false, true, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01000 :
    (sig8Sub2.sub [false, true, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01001 :
    (sig8Sub2.sub [false, true, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01010 :
    (sig8Sub2.sub [false, true, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01011 :
    (sig8Sub2.sub [false, true, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01100 :
    (sig8Sub2.sub [false, true, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01101 :
    (sig8Sub2.sub [false, true, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01110 :
    (sig8Sub2.sub [false, true, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig2_01111 :
    (sig8Sub2.sub [false, true, true, true, true]).all sig8Pred = true := by
  decide +kernel


end Sweep
end KnotVolume
