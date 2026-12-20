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

set_option maxHeartbeats 0

set_option maxRecDepth 100000

-- Kernel-reducible equality on nerve trees, so `decide +kernel` can compare
-- `nerveTree (rep8 i)` against the recorded `t8NerveTree_i` literals.
deriving instance DecidableEq for BTree

def t8Trees_5 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [true, true, false, false, true, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, false, false, true, true, false, true, true],
  [true, false, false, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_5 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_6 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [false, true, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [false, false, true, true, true, false, true, true],
  [false, false, true, true, false, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_6 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24) (.leaf 23)) (.node (.leaf 23) (.leaf 22))) (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20)))) (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))))) (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))))))

def t8Trees_11 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, true, false, true, true],
  [true, false, true, false, false, true, true, true],
  [true, false, false, true, false, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_11 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 18)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_12 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, false, false, true, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [true, false, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_12 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 11) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_13 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_13 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_14 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, false, false, true, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_14 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 18))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 17)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_16 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, false, true, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, true],
  [true, false, true, false, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_16 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24) (.leaf 23)) (.node (.leaf 23) (.leaf 22))) (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20)))) (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))))) (.node (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))))))

def t8Trees_17 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, false, true, true, false, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, true, false, true, true],
  [false, false, true, true, false, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_17 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_20 : List (List Bool) := [
  [true, true, true, true, false, false, true, false],
  [true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [false, true, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, true],
  [true, false, true, true, false, true, false, true],
  [true, false, true, false, true, true, false, true],
  [true, false, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [true, false, false, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_20 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 13)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 13)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 13)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 12)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))))))

def t8Trees_21 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, true, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [true, false, false, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_21 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 11))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 11))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 11)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_30 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, false, false, true, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, true, true, false, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_30 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_31 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true]
]

def t8NerveTree_31 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_32 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true]
]

def t8NerveTree_32 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_33 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_33 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_34 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_34 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_35 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_35 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_36 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_36 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_37 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [false, true, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [false, false, true, true, false, true, true, false],
  [false, false, true, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [true, false, true, false, false, true, false, true],
  [true, false, false, true, false, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [false, true, true, false, false, false, true, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [false, false, true, false, false, true, true, true],
  [false, false, false, true, false, true, true, true]
]

def t8NerveTree_37 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_38 : List (List Bool) := [
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, true, true, false, false, true, false],
  [true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [false, true, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [true, true, true, false, false, false, true, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [false, true, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_38 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 18)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 17)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 14)))))))))

def t8Trees_39 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, false, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [false, false, true, true, true, false, false, true],
  [true, false, true, false, false, true, false, true],
  [true, false, false, true, false, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [true, false, false, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_39 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_40 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [false, true, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true]
]

def t8NerveTree_40 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))) (.node (.node (.leaf 16) (.leaf 17)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))))))))

def t8Trees_41 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, false, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [false, false, true, true, true, false, false, true],
  [true, true, false, false, false, true, false, true],
  [true, false, true, false, false, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true]
]

def t8NerveTree_41 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))))))))

def t8Trees_42 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, true, false, false, false, true],
  [false, true, true, false, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [false, false, true, true, true, false, false, true],
  [true, true, false, false, false, true, false, true],
  [true, false, true, false, false, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true]
]

def t8NerveTree_42 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 16) (.leaf 17))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 17) (.leaf 18)))))))))

def t8Trees_43 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, true, false, false, true, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [false, true, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [true, true, true, false, false, false, true, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, true, false, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, true, false, false, true, true, true],
  [true, false, false, true, false, true, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_43 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 11) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 10)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 11) (.leaf 12))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 10) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_44 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, false, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [false, false, true, true, false, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [true, false, false, true, false, false, true, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [true, false, false, false, true, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [false, false, false, true, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_44 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 10))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 11) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 10) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_45 : List (List Bool) := [
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, true, true, false, false, true, false],
  [true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [false, true, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, true, true, false, false, false, true, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [false, true, true, true, false, false, true, true],
  [true, true, false, false, false, true, true, true],
  [true, false, true, false, false, true, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true]
]

def t8NerveTree_45 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_46 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, false, true, true, false, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true],
  [true, false, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [true, true, false, true, false, false, true, true],
  [true, false, true, true, false, false, true, true],
  [true, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, true],
  [true, false, false, true, true, false, true, true],
  [true, false, false, true, false, true, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [true, false, false, false, true, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, true, true]
]

def t8NerveTree_46 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 11)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 11) (.leaf 11))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 11) (.leaf 11)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))))))

def t8Trees_47 : List (List Bool) := [
  [true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, false, true, true, true, false, true, false],
  [true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [true, true, true, true, false, false, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, false, true],
  [true, false, true, true, false, false, true, true],
  [true, false, true, false, false, true, true, true],
  [true, false, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true]
]

def t8NerveTree_47 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 24) (.leaf 23)) (.node (.leaf 23) (.leaf 22))) (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20)))) (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))))) (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 23) (.leaf 22)) (.node (.leaf 22) (.leaf 21))) (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19)))) (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))))) (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 22) (.leaf 21)) (.node (.leaf 21) (.leaf 20))) (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18)))) (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))))) (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 21) (.leaf 20)) (.node (.leaf 20) (.leaf 19))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))))) (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))))))))

def t8Trees_48 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [false, true, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [false, false, true, true, false, true, true, false],
  [false, false, true, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, false, true, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [true, false, false, true, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [false, true, false, true, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [false, false, false, true, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_48 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_49 : List (List Bool) := [
  [true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, false, false],
  [true, true, false, true, true, true, false, false],
  [true, false, true, true, true, true, false, false],
  [false, true, true, true, true, true, false, false],
  [true, true, true, true, false, false, true, false],
  [true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false],
  [true, false, true, true, true, false, true, false],
  [false, true, true, true, true, false, true, false],
  [true, true, false, true, false, true, true, false],
  [true, false, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, false],
  [false, true, false, true, true, true, true, false],
  [false, false, true, true, true, true, true, false],
  [false, true, true, true, false, true, false, true],
  [false, true, true, false, true, true, false, true],
  [false, true, false, true, true, true, false, true],
  [false, false, true, true, true, true, false, true],
  [false, true, true, true, false, false, true, true],
  [false, true, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true],
  [false, false, true, true, true, false, true, true],
  [false, true, false, true, false, true, true, true],
  [false, false, true, true, false, true, true, true],
  [false, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, true]
]

def t8NerveTree_49 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20) (.leaf 19)) (.node (.leaf 19) (.leaf 18))) (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17)))) (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))))) (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 18)) (.node (.leaf 18) (.leaf 17))) (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))))))))

def t8Trees_52 : List (List Bool) := [
  [true, true, true, false, false, true, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [false, true, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, false, false, false, true, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [false, true, true, true, false, false, true, false],
  [true, false, true, false, true, false, true, false],
  [true, false, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, false],
  [true, false, true, false, false, true, true, false],
  [false, true, false, true, false, true, true, false],
  [false, false, true, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [false, true, true, false, false, true, false, true],
  [false, true, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [false, true, true, false, false, false, true, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [false, true, false, false, false, true, true, true],
  [false, false, true, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_52 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 13) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 16)) (.node (.leaf 16) (.leaf 16))))) (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 16)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_53 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [true, false, true, false, false, true, false, true],
  [true, false, false, true, false, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [true, false, false, true, false, false, true, true],
  [true, false, false, false, true, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [true, false, false, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_53 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 12) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 14))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 11) (.leaf 11)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 11) (.leaf 11)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_55 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, false, true, true, false, true, false, false],
  [true, false, true, false, true, true, false, false],
  [true, false, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, false, false, false, true, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, false, true, false, false, true, true, false],
  [true, false, false, true, false, true, true, false],
  [false, false, true, false, true, true, true, false],
  [false, false, false, true, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, true, false, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true],
  [true, false, false, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_55 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 17)) (.node (.leaf 17) (.leaf 16))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 16) (.leaf 15))) (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 15)) (.node (.leaf 16) (.leaf 16))) (.node (.node (.leaf 15) (.leaf 15)) (.node (.leaf 16) (.leaf 16)))) (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))))) (.node (.node (.node (.node (.leaf 15) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_56 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, false, false, false, true, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, false],
  [true, false, true, false, false, true, true, false],
  [false, true, false, false, true, true, true, false],
  [false, false, true, false, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, true, false, false, false, true, false, true],
  [true, false, true, false, false, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [true, true, false, false, false, false, true, true],
  [true, false, true, false, false, false, true, true],
  [false, true, false, false, true, false, true, true],
  [false, false, true, false, true, false, true, true]
]

def t8NerveTree_56 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 16))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 13) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 14) (.leaf 16)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13)))) (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14))))) (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 12) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 13) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 14) (.leaf 16))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_57 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, false, false, false, true, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, false],
  [true, false, true, false, false, true, true, false],
  [false, true, false, false, true, true, true, false],
  [false, false, true, false, true, true, true, false],
  [true, true, true, false, false, false, false, true],
  [true, true, false, true, false, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [true, true, false, false, false, true, false, true],
  [true, false, true, false, false, true, false, true],
  [true, false, false, true, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [true, false, true, false, false, false, true, true],
  [true, false, false, true, false, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [true, false, false, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_57 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 14) (.leaf 15)))))) (.node (.node (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 15) (.leaf 16)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 15))))) (.node (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 14))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 15)))) (.node (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 15) (.leaf 16)))))))))

def t8Trees_58 : List (List Bool) := [
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, true, false, false, true, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [false, true, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, false],
  [true, false, true, false, false, true, true, false],
  [false, true, false, true, false, true, true, false],
  [false, false, true, true, false, true, true, false],
  [true, true, false, false, true, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [false, false, true, true, true, false, false, true],
  [true, true, false, false, false, true, false, true],
  [true, false, true, false, false, true, false, true],
  [false, true, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true]
]

def t8NerveTree_58 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16)))) (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17))))) (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 14) (.leaf 16)) (.node (.leaf 16) (.leaf 18))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17))))) (.node (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))))) (.node (.node (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18))))) (.node (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))) (.node (.node (.node (.leaf 12) (.leaf 16)) (.node (.leaf 16) (.leaf 18))) (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 15))) (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 16))) (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17))))) (.node (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))))) (.node (.node (.node (.node (.node (.leaf 12) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18))))) (.node (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))) (.node (.node (.node (.leaf 12) (.leaf 16)) (.node (.leaf 16) (.leaf 18))) (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 14)) (.node (.leaf 14) (.leaf 16))) (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17)))) (.node (.node (.node (.leaf 14) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 14) (.leaf 16)) (.node (.leaf 16) (.leaf 18))))) (.node (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 12) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))) (.node (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18))) (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 15)) (.node (.leaf 15) (.leaf 17))) (.node (.node (.leaf 12) (.leaf 16)) (.node (.leaf 16) (.leaf 18)))) (.node (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18))) (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19))))) (.node (.node (.node (.node (.leaf 13) (.leaf 16)) (.node (.leaf 16) (.leaf 18))) (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19)))) (.node (.node (.node (.leaf 13) (.leaf 17)) (.node (.leaf 17) (.leaf 19))) (.node (.node (.leaf 12) (.leaf 18)) (.node (.leaf 18) (.leaf 20)))))))))

def t8Trees_61 : List (List Bool) := [
  [true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false],
  [true, true, false, true, true, false, false, false],
  [true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false],
  [true, true, false, true, false, true, false, false],
  [true, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, false, false],
  [true, false, true, false, true, true, false, false],
  [false, true, false, true, true, true, false, false],
  [false, false, true, true, true, true, false, false],
  [true, true, true, false, false, false, true, false],
  [true, true, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, false],
  [false, true, true, false, true, false, true, false],
  [false, true, false, true, true, false, true, false],
  [false, false, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, false],
  [true, false, true, false, false, true, true, false],
  [false, true, false, false, true, true, true, false],
  [false, false, true, false, true, true, true, false],
  [true, false, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true],
  [true, false, true, false, true, false, false, true],
  [false, true, true, false, true, false, false, true],
  [true, false, false, true, true, false, false, true],
  [false, true, false, true, true, false, false, true],
  [true, false, false, true, false, true, false, true],
  [false, true, false, true, false, true, false, true],
  [false, false, true, true, false, true, false, true],
  [true, false, false, false, true, true, false, true],
  [false, true, false, false, true, true, false, true],
  [false, false, true, false, true, true, false, true],
  [false, false, false, true, true, true, false, true],
  [true, false, true, false, false, false, true, true],
  [false, true, true, false, false, false, true, true],
  [true, false, false, true, false, false, true, true],
  [false, true, false, true, false, false, true, true],
  [false, false, true, true, false, false, true, true],
  [false, false, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true],
  [true, false, false, false, false, true, true, true],
  [false, true, false, false, false, true, true, true],
  [false, false, true, false, false, true, true, true],
  [false, false, false, false, true, true, true, true]
]

def t8NerveTree_61 : BTree ℕ :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 11)) (.node (.leaf 13) (.leaf 11))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 11)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 10)) (.node (.leaf 12) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 11))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 11)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 10))) (.node (.node (.leaf 12) (.leaf 10)) (.node (.leaf 12) (.leaf 11))))) (.node (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 10))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 11) (.leaf 10)) (.node (.leaf 11) (.leaf 11))) (.node (.node (.leaf 11) (.leaf 11)) (.node (.leaf 12) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 11) (.leaf 10)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 11)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 10) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 14) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12)))) (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 11) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))))) (.node (.node (.node (.node (.leaf 11) (.leaf 10)) (.node (.leaf 11) (.leaf 11))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 10) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13))))))) (.node (.node (.node (.node (.node (.node (.leaf 14) (.leaf 13)) (.node (.leaf 13) (.leaf 12))) (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13)))) (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 12) (.leaf 11)) (.node (.leaf 12) (.leaf 12))) (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 13) (.leaf 13)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14)))) (.node (.node (.node (.leaf 12) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 12) (.leaf 13)) (.node (.leaf 13) (.leaf 14))))) (.node (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 12) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 11) (.leaf 12)) (.node (.leaf 13) (.leaf 13))) (.node (.node (.leaf 13) (.leaf 13)) (.node (.leaf 14) (.leaf 14)))))))))

private theorem p_t8Trees_5_eq : treeLists (rep8 5) = t8Trees_5 := by
  decide +kernel

private theorem p_t8NerveTree_5_eq : nerveTree (rep8 5) = t8NerveTree_5 := by
  decide +kernel

private theorem p_t8Trees_6_eq : treeLists (rep8 6) = t8Trees_6 := by
  decide +kernel

private theorem p_t8NerveTree_6_eq : nerveTree (rep8 6) = t8NerveTree_6 := by
  decide +kernel

private theorem p_t8Trees_11_eq : treeLists (rep8 11) = t8Trees_11 := by
  decide +kernel

private theorem p_t8NerveTree_11_eq : nerveTree (rep8 11) = t8NerveTree_11 := by
  decide +kernel

private theorem p_t8Trees_12_eq : treeLists (rep8 12) = t8Trees_12 := by
  decide +kernel

private theorem p_t8NerveTree_12_eq : nerveTree (rep8 12) = t8NerveTree_12 := by
  decide +kernel

private theorem p_t8Trees_13_eq : treeLists (rep8 13) = t8Trees_13 := by
  decide +kernel

private theorem p_t8NerveTree_13_eq : nerveTree (rep8 13) = t8NerveTree_13 := by
  decide +kernel

private theorem p_t8Trees_14_eq : treeLists (rep8 14) = t8Trees_14 := by
  decide +kernel

private theorem p_t8NerveTree_14_eq : nerveTree (rep8 14) = t8NerveTree_14 := by
  decide +kernel

private theorem p_t8Trees_16_eq : treeLists (rep8 16) = t8Trees_16 := by
  decide +kernel

private theorem p_t8NerveTree_16_eq : nerveTree (rep8 16) = t8NerveTree_16 := by
  decide +kernel

private theorem p_t8Trees_17_eq : treeLists (rep8 17) = t8Trees_17 := by
  decide +kernel

private theorem p_t8NerveTree_17_eq : nerveTree (rep8 17) = t8NerveTree_17 := by
  decide +kernel

private theorem p_t8Trees_20_eq : treeLists (rep8 20) = t8Trees_20 := by
  decide +kernel

private theorem p_t8NerveTree_20_eq : nerveTree (rep8 20) = t8NerveTree_20 := by
  decide +kernel

private theorem p_t8Trees_21_eq : treeLists (rep8 21) = t8Trees_21 := by
  decide +kernel

private theorem p_t8NerveTree_21_eq : nerveTree (rep8 21) = t8NerveTree_21 := by
  decide +kernel

private theorem p_t8Trees_30_eq : treeLists (rep8 30) = t8Trees_30 := by
  decide +kernel

private theorem p_t8NerveTree_30_eq : nerveTree (rep8 30) = t8NerveTree_30 := by
  decide +kernel

private theorem p_t8Trees_31_eq : treeLists (rep8 31) = t8Trees_31 := by
  decide +kernel

private theorem p_t8NerveTree_31_eq : nerveTree (rep8 31) = t8NerveTree_31 := by
  decide +kernel

private theorem p_t8Trees_32_eq : treeLists (rep8 32) = t8Trees_32 := by
  decide +kernel

private theorem p_t8NerveTree_32_eq : nerveTree (rep8 32) = t8NerveTree_32 := by
  decide +kernel

private theorem p_t8Trees_33_eq : treeLists (rep8 33) = t8Trees_33 := by
  decide +kernel

private theorem p_t8NerveTree_33_eq : nerveTree (rep8 33) = t8NerveTree_33 := by
  decide +kernel

private theorem p_t8Trees_34_eq : treeLists (rep8 34) = t8Trees_34 := by
  decide +kernel

private theorem p_t8NerveTree_34_eq : nerveTree (rep8 34) = t8NerveTree_34 := by
  decide +kernel

private theorem p_t8Trees_35_eq : treeLists (rep8 35) = t8Trees_35 := by
  decide +kernel

private theorem p_t8NerveTree_35_eq : nerveTree (rep8 35) = t8NerveTree_35 := by
  decide +kernel

private theorem p_t8Trees_36_eq : treeLists (rep8 36) = t8Trees_36 := by
  decide +kernel

private theorem p_t8NerveTree_36_eq : nerveTree (rep8 36) = t8NerveTree_36 := by
  decide +kernel

private theorem p_t8Trees_37_eq : treeLists (rep8 37) = t8Trees_37 := by
  decide +kernel

private theorem p_t8NerveTree_37_eq : nerveTree (rep8 37) = t8NerveTree_37 := by
  decide +kernel

private theorem p_t8Trees_38_eq : treeLists (rep8 38) = t8Trees_38 := by
  decide +kernel

private theorem p_t8NerveTree_38_eq : nerveTree (rep8 38) = t8NerveTree_38 := by
  decide +kernel

private theorem p_t8Trees_39_eq : treeLists (rep8 39) = t8Trees_39 := by
  decide +kernel

private theorem p_t8NerveTree_39_eq : nerveTree (rep8 39) = t8NerveTree_39 := by
  decide +kernel

private theorem p_t8Trees_40_eq : treeLists (rep8 40) = t8Trees_40 := by
  decide +kernel

private theorem p_t8NerveTree_40_eq : nerveTree (rep8 40) = t8NerveTree_40 := by
  decide +kernel

private theorem p_t8Trees_41_eq : treeLists (rep8 41) = t8Trees_41 := by
  decide +kernel

private theorem p_t8NerveTree_41_eq : nerveTree (rep8 41) = t8NerveTree_41 := by
  decide +kernel

private theorem p_t8Trees_42_eq : treeLists (rep8 42) = t8Trees_42 := by
  decide +kernel

private theorem p_t8NerveTree_42_eq : nerveTree (rep8 42) = t8NerveTree_42 := by
  decide +kernel

private theorem p_t8Trees_43_eq : treeLists (rep8 43) = t8Trees_43 := by
  decide +kernel

private theorem p_t8NerveTree_43_eq : nerveTree (rep8 43) = t8NerveTree_43 := by
  decide +kernel

private theorem p_t8Trees_44_eq : treeLists (rep8 44) = t8Trees_44 := by
  decide +kernel

private theorem p_t8NerveTree_44_eq : nerveTree (rep8 44) = t8NerveTree_44 := by
  decide +kernel

private theorem p_t8Trees_45_eq : treeLists (rep8 45) = t8Trees_45 := by
  decide +kernel

private theorem p_t8NerveTree_45_eq : nerveTree (rep8 45) = t8NerveTree_45 := by
  decide +kernel

private theorem p_t8Trees_46_eq : treeLists (rep8 46) = t8Trees_46 := by
  decide +kernel

private theorem p_t8NerveTree_46_eq : nerveTree (rep8 46) = t8NerveTree_46 := by
  decide +kernel

private theorem p_t8Trees_47_eq : treeLists (rep8 47) = t8Trees_47 := by
  decide +kernel

private theorem p_t8NerveTree_47_eq : nerveTree (rep8 47) = t8NerveTree_47 := by
  decide +kernel

private theorem p_t8Trees_48_eq : treeLists (rep8 48) = t8Trees_48 := by
  decide +kernel

private theorem p_t8NerveTree_48_eq : nerveTree (rep8 48) = t8NerveTree_48 := by
  decide +kernel

private theorem p_t8Trees_49_eq : treeLists (rep8 49) = t8Trees_49 := by
  decide +kernel

private theorem p_t8NerveTree_49_eq : nerveTree (rep8 49) = t8NerveTree_49 := by
  decide +kernel

private theorem p_t8Trees_52_eq : treeLists (rep8 52) = t8Trees_52 := by
  decide +kernel

private theorem p_t8NerveTree_52_eq : nerveTree (rep8 52) = t8NerveTree_52 := by
  decide +kernel

private theorem p_t8Trees_53_eq : treeLists (rep8 53) = t8Trees_53 := by
  decide +kernel

private theorem p_t8NerveTree_53_eq : nerveTree (rep8 53) = t8NerveTree_53 := by
  decide +kernel

private theorem p_t8Trees_55_eq : treeLists (rep8 55) = t8Trees_55 := by
  decide +kernel

private theorem p_t8NerveTree_55_eq : nerveTree (rep8 55) = t8NerveTree_55 := by
  decide +kernel

private theorem p_t8Trees_56_eq : treeLists (rep8 56) = t8Trees_56 := by
  decide +kernel

private theorem p_t8NerveTree_56_eq : nerveTree (rep8 56) = t8NerveTree_56 := by
  decide +kernel

private theorem p_t8Trees_57_eq : treeLists (rep8 57) = t8Trees_57 := by
  decide +kernel

private theorem p_t8NerveTree_57_eq : nerveTree (rep8 57) = t8NerveTree_57 := by
  decide +kernel

private theorem p_t8Trees_58_eq : treeLists (rep8 58) = t8Trees_58 := by
  decide +kernel

private theorem p_t8NerveTree_58_eq : nerveTree (rep8 58) = t8NerveTree_58 := by
  decide +kernel

private theorem p_t8Trees_61_eq : treeLists (rep8 61) = t8Trees_61 := by
  decide +kernel

private theorem p_t8NerveTree_61_eq : nerveTree (rep8 61) = t8NerveTree_61 := by
  decide +kernel

structure T8TreesOK : Prop where
  trees_5 : treeLists (rep8 5) = t8Trees_5
  nerve_5 : nerveTree (rep8 5) = t8NerveTree_5
  trees_6 : treeLists (rep8 6) = t8Trees_6
  nerve_6 : nerveTree (rep8 6) = t8NerveTree_6
  trees_11 : treeLists (rep8 11) = t8Trees_11
  nerve_11 : nerveTree (rep8 11) = t8NerveTree_11
  trees_12 : treeLists (rep8 12) = t8Trees_12
  nerve_12 : nerveTree (rep8 12) = t8NerveTree_12
  trees_13 : treeLists (rep8 13) = t8Trees_13
  nerve_13 : nerveTree (rep8 13) = t8NerveTree_13
  trees_14 : treeLists (rep8 14) = t8Trees_14
  nerve_14 : nerveTree (rep8 14) = t8NerveTree_14
  trees_16 : treeLists (rep8 16) = t8Trees_16
  nerve_16 : nerveTree (rep8 16) = t8NerveTree_16
  trees_17 : treeLists (rep8 17) = t8Trees_17
  nerve_17 : nerveTree (rep8 17) = t8NerveTree_17
  trees_20 : treeLists (rep8 20) = t8Trees_20
  nerve_20 : nerveTree (rep8 20) = t8NerveTree_20
  trees_21 : treeLists (rep8 21) = t8Trees_21
  nerve_21 : nerveTree (rep8 21) = t8NerveTree_21
  trees_30 : treeLists (rep8 30) = t8Trees_30
  nerve_30 : nerveTree (rep8 30) = t8NerveTree_30
  trees_31 : treeLists (rep8 31) = t8Trees_31
  nerve_31 : nerveTree (rep8 31) = t8NerveTree_31
  trees_32 : treeLists (rep8 32) = t8Trees_32
  nerve_32 : nerveTree (rep8 32) = t8NerveTree_32
  trees_33 : treeLists (rep8 33) = t8Trees_33
  nerve_33 : nerveTree (rep8 33) = t8NerveTree_33
  trees_34 : treeLists (rep8 34) = t8Trees_34
  nerve_34 : nerveTree (rep8 34) = t8NerveTree_34
  trees_35 : treeLists (rep8 35) = t8Trees_35
  nerve_35 : nerveTree (rep8 35) = t8NerveTree_35
  trees_36 : treeLists (rep8 36) = t8Trees_36
  nerve_36 : nerveTree (rep8 36) = t8NerveTree_36
  trees_37 : treeLists (rep8 37) = t8Trees_37
  nerve_37 : nerveTree (rep8 37) = t8NerveTree_37
  trees_38 : treeLists (rep8 38) = t8Trees_38
  nerve_38 : nerveTree (rep8 38) = t8NerveTree_38
  trees_39 : treeLists (rep8 39) = t8Trees_39
  nerve_39 : nerveTree (rep8 39) = t8NerveTree_39
  trees_40 : treeLists (rep8 40) = t8Trees_40
  nerve_40 : nerveTree (rep8 40) = t8NerveTree_40
  trees_41 : treeLists (rep8 41) = t8Trees_41
  nerve_41 : nerveTree (rep8 41) = t8NerveTree_41
  trees_42 : treeLists (rep8 42) = t8Trees_42
  nerve_42 : nerveTree (rep8 42) = t8NerveTree_42
  trees_43 : treeLists (rep8 43) = t8Trees_43
  nerve_43 : nerveTree (rep8 43) = t8NerveTree_43
  trees_44 : treeLists (rep8 44) = t8Trees_44
  nerve_44 : nerveTree (rep8 44) = t8NerveTree_44
  trees_45 : treeLists (rep8 45) = t8Trees_45
  nerve_45 : nerveTree (rep8 45) = t8NerveTree_45
  trees_46 : treeLists (rep8 46) = t8Trees_46
  nerve_46 : nerveTree (rep8 46) = t8NerveTree_46
  trees_47 : treeLists (rep8 47) = t8Trees_47
  nerve_47 : nerveTree (rep8 47) = t8NerveTree_47
  trees_48 : treeLists (rep8 48) = t8Trees_48
  nerve_48 : nerveTree (rep8 48) = t8NerveTree_48
  trees_49 : treeLists (rep8 49) = t8Trees_49
  nerve_49 : nerveTree (rep8 49) = t8NerveTree_49
  trees_52 : treeLists (rep8 52) = t8Trees_52
  nerve_52 : nerveTree (rep8 52) = t8NerveTree_52
  trees_53 : treeLists (rep8 53) = t8Trees_53
  nerve_53 : nerveTree (rep8 53) = t8NerveTree_53
  trees_55 : treeLists (rep8 55) = t8Trees_55
  nerve_55 : nerveTree (rep8 55) = t8NerveTree_55
  trees_56 : treeLists (rep8 56) = t8Trees_56
  nerve_56 : nerveTree (rep8 56) = t8NerveTree_56
  trees_57 : treeLists (rep8 57) = t8Trees_57
  nerve_57 : nerveTree (rep8 57) = t8NerveTree_57
  trees_58 : treeLists (rep8 58) = t8Trees_58
  nerve_58 : nerveTree (rep8 58) = t8NerveTree_58
  trees_61 : treeLists (rep8 61) = t8Trees_61
  nerve_61 : nerveTree (rep8 61) = t8NerveTree_61

theorem t8_trees_ok : T8TreesOK :=
  ⟨p_t8Trees_5_eq, p_t8NerveTree_5_eq,
  p_t8Trees_6_eq, p_t8NerveTree_6_eq,
  p_t8Trees_11_eq, p_t8NerveTree_11_eq,
  p_t8Trees_12_eq, p_t8NerveTree_12_eq,
  p_t8Trees_13_eq, p_t8NerveTree_13_eq,
  p_t8Trees_14_eq, p_t8NerveTree_14_eq,
  p_t8Trees_16_eq, p_t8NerveTree_16_eq,
  p_t8Trees_17_eq, p_t8NerveTree_17_eq,
  p_t8Trees_20_eq, p_t8NerveTree_20_eq,
  p_t8Trees_21_eq, p_t8NerveTree_21_eq,
  p_t8Trees_30_eq, p_t8NerveTree_30_eq,
  p_t8Trees_31_eq, p_t8NerveTree_31_eq,
  p_t8Trees_32_eq, p_t8NerveTree_32_eq,
  p_t8Trees_33_eq, p_t8NerveTree_33_eq,
  p_t8Trees_34_eq, p_t8NerveTree_34_eq,
  p_t8Trees_35_eq, p_t8NerveTree_35_eq,
  p_t8Trees_36_eq, p_t8NerveTree_36_eq,
  p_t8Trees_37_eq, p_t8NerveTree_37_eq,
  p_t8Trees_38_eq, p_t8NerveTree_38_eq,
  p_t8Trees_39_eq, p_t8NerveTree_39_eq,
  p_t8Trees_40_eq, p_t8NerveTree_40_eq,
  p_t8Trees_41_eq, p_t8NerveTree_41_eq,
  p_t8Trees_42_eq, p_t8NerveTree_42_eq,
  p_t8Trees_43_eq, p_t8NerveTree_43_eq,
  p_t8Trees_44_eq, p_t8NerveTree_44_eq,
  p_t8Trees_45_eq, p_t8NerveTree_45_eq,
  p_t8Trees_46_eq, p_t8NerveTree_46_eq,
  p_t8Trees_47_eq, p_t8NerveTree_47_eq,
  p_t8Trees_48_eq, p_t8NerveTree_48_eq,
  p_t8Trees_49_eq, p_t8NerveTree_49_eq,
  p_t8Trees_52_eq, p_t8NerveTree_52_eq,
  p_t8Trees_53_eq, p_t8NerveTree_53_eq,
  p_t8Trees_55_eq, p_t8NerveTree_55_eq,
  p_t8Trees_56_eq, p_t8NerveTree_56_eq,
  p_t8Trees_57_eq, p_t8NerveTree_57_eq,
  p_t8Trees_58_eq, p_t8NerveTree_58_eq,
  p_t8Trees_61_eq, p_t8NerveTree_61_eq⟩

end Sweep
end KnotVolume
