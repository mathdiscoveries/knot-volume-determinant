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


theorem checks8_maps_1 : classMaps8SliceOK 31 62 = true := by decide +kernel

theorem checks8_census_2 : census8SliceOK 484 727 = true := by decide +kernel

theorem checks8_census_3 : census8SliceOK 726 969 = true := by decide +kernel


end Sweep
end KnotVolume
