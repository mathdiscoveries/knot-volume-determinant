/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteIso

/-!
# Sharded `E = 7 → 8` Deletion–Contraction Witness Check (Slice 3: parents `[306, 408)`)
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Sweep

theorem checkStep78_slice3 :
    checkStepSlice 7 306 408 census7Tables census8Tables tutteWit7 = true := by
  decide +kernel

end Tutte
end KnotVolume
