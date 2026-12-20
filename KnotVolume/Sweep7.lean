/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.SweepData7
public import KnotVolume.SweepSound

import KnotVolume.Tactics

/-!
# The t = 7 elimination sweep, checked by the kernel

The class maps of the sweep are read from their dart tables (`rep7`).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

theorem seven_pos : 0 < 7 := by decide

/-- The class map `i` of the sweep, from its dart table (the identity if the table does not
check). -/
noncomputable def rep7 (i : ℕ) : Equiv.Perm (Dart 7) :=
  if h : tableOK seven_pos (rep7Tables.getD i []) = true then permOfTable seven_pos _ h else 1

/-- The signature check predicate on a single `(key, (sig, undecided))` entry of `sig7Tree`. -/
noncomputable def sig7Pred (k : ℕ) (v : Sig × List (List ℕ)) : Bool :=
  decide (sigKey v.1 = k) && sigOK nerveTable7 bcbFloor7 7 v.1 v.2

end Sweep
end KnotVolume
