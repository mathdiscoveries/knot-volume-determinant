/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base

@[expose] public section

namespace KnotVolume
namespace Sweep


theorem checks8_floors : checkFloors bcbFloor8 = true := by decide +kernel

theorem checks8_maps_0 : classMaps8SliceOK 0 31 = true := by decide +kernel

theorem checks8_census_0 : census8SliceOK 0 243 = true := by decide +kernel

theorem checks8_census_1 : census8SliceOK 242 485 = true := by decide +kernel


end Sweep
end KnotVolume
