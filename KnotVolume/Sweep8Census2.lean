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


theorem checks8_census_4 : census8SliceOK 968 1211 = true := by decide +kernel

theorem checks8_census_5 : census8SliceOK 1210 1453 = true := by decide +kernel


end Sweep
end KnotVolume
