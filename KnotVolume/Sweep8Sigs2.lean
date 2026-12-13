/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.Sweep8SigData1

@[expose] public section

namespace KnotVolume
namespace Sweep


theorem checks8_sig1_top : sig8Sub1.topOK sig8Pred 5 = true := by decide +kernel

theorem checks8_sig1_00000 :
    (sig8Sub1.sub [false, false, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00001 :
    (sig8Sub1.sub [false, false, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00010 :
    (sig8Sub1.sub [false, false, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00011 :
    (sig8Sub1.sub [false, false, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00100 :
    (sig8Sub1.sub [false, false, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00101 :
    (sig8Sub1.sub [false, false, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00110 :
    (sig8Sub1.sub [false, false, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_00111 :
    (sig8Sub1.sub [false, false, true, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01000 :
    (sig8Sub1.sub [false, true, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01001 :
    (sig8Sub1.sub [false, true, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01010 :
    (sig8Sub1.sub [false, true, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01011 :
    (sig8Sub1.sub [false, true, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01100 :
    (sig8Sub1.sub [false, true, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01101 :
    (sig8Sub1.sub [false, true, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01110 :
    (sig8Sub1.sub [false, true, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig1_01111 :
    (sig8Sub1.sub [false, true, true, true, true]).all sig8Pred = true := by
  decide +kernel


end Sweep
end KnotVolume
