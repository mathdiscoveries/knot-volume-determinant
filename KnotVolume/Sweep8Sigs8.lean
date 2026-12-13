/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.Sweep8SigData4

@[expose] public section

namespace KnotVolume
namespace Sweep


theorem checks8_sig4_top : sig8Sub4.topOK sig8Pred 5 = true := by decide +kernel

theorem checks8_sig4_00000 :
    (sig8Sub4.sub [false, false, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00001 :
    (sig8Sub4.sub [false, false, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00010 :
    (sig8Sub4.sub [false, false, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00011 :
    (sig8Sub4.sub [false, false, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00100 :
    (sig8Sub4.sub [false, false, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00101 :
    (sig8Sub4.sub [false, false, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00110 :
    (sig8Sub4.sub [false, false, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_00111 :
    (sig8Sub4.sub [false, false, true, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01000 :
    (sig8Sub4.sub [false, true, false, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01001 :
    (sig8Sub4.sub [false, true, false, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01010 :
    (sig8Sub4.sub [false, true, false, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01011 :
    (sig8Sub4.sub [false, true, false, true, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01100 :
    (sig8Sub4.sub [false, true, true, false, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01101 :
    (sig8Sub4.sub [false, true, true, false, true]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01110 :
    (sig8Sub4.sub [false, true, true, true, false]).all sig8Pred = true := by
  decide +kernel

theorem checks8_sig4_01111 :
    (sig8Sub4.sub [false, true, true, true, true]).all sig8Pred = true := by
  decide +kernel


end Sweep
end KnotVolume
