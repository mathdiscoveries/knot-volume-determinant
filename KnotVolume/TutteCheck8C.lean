/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteIso

/-!
# Sharded `E = 7 → 8` Deletion–Contraction Witness Check (Slice 2: parents `[204, 306)`)
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Sweep

theorem checkStep78_slice2 :
    checkStepSlice 7 204 306 census7Tables census8Tables tutteWit7 = true := by
  decide +kernel

end Tutte
end KnotVolume
