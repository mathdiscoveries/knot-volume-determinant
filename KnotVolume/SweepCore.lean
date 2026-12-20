/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.SweepLists
public import KnotVolume.ConstantsAndNerve
public import KnotVolume.TutteAndWitnesses
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Fin

import KnotVolume.Tactics

/-!
# The elimination sweep as a kernel-checkable boolean function

`checkRep σ …` runs the sweep of Proposition 1 on one class map `σ`: every labelling that is
merge-free, every set of single crossings allowed by the part minimums and twist-reducedness,
the signature of bounds A and B of the part, the critical cells it leaves undecided, and the
upward expansion of those cells to the rows that remain for SnapPy. `checkSigs` checks, once for
each signature, that every critical cell is decided by bound A or B or listed as undecided, and
`checkFloors` checks the certificate of every BCB floor.

This module holds the computable definitions and the arithmetic facts they rest on: the
integer root (`iroot_pow_le`), the BCB upper end in millionths (`bcbUpper_le_bcbU`) and its
floor certificates (`floorCert_sound`), and the lookups (`NTree.all_find?`). The soundness of
the sweep is `KnotVolume.Sweep.checkRep_sound` (module `SweepSound`).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

variable {E : ℕ}

/-! ### Search trees keyed by naturals -/

/-- A binary search tree with natural keys. -/
inductive NTree (α : Type) where
  | leaf : NTree α
  | node : NTree α → ℕ → α → NTree α → NTree α

namespace NTree

variable {α : Type}

/-- The value at key `x`, if any. -/
def find? : NTree α → ℕ → Option α
  | leaf, _ => none
  | node l k v r, x => if x < k then find? l x else if k < x then find? r x else some v

/-- Whether `P` holds at every entry. -/
def all (P : ℕ → α → Bool) : NTree α → Bool
  | leaf => true
  | node l k v r => P k v && all P l && all P r

theorem all_find? {P : ℕ → α → Bool} {t : NTree α} {x : ℕ} {v : α}
    (hall : t.all P = true) (hf : t.find? x = some v) : P x v = true := by
  induction t with
  | leaf => simp [find?] at hf
  | node l k v' r ihl ihr =>
    simp only [all, Bool.and_eq_true] at hall
    simp only [find?] at hf
    split_ifs at hf with h1 h2
    · exact ihl hall.1.2 hf
    · exact ihr hall.2 hf
    · obtain rfl : x = k := by omega
      cases hf
      exact hall.1.1

/-- The subtree reached by following `false` (left) / `true` (right) branches. -/
def sub : NTree α → List Bool → NTree α
  | t, [] => t
  | leaf, _ :: _ => leaf
  | node l _ _ _, false :: p => sub l p
  | node _ _ _ r, true :: p => sub r p

/-- Whether `P` holds at every node strictly above depth `d`. -/
def topOK (P : ℕ → α → Bool) : ℕ → NTree α → Bool
  | 0, _ => true
  | _, leaf => true
  | d + 1, node l k v r => P k v && topOK P d l && topOK P d r

theorem all_of_depth {P : ℕ → α → Bool} :
    ∀ (d : ℕ) (t : NTree α), topOK P d t = true →
      (∀ p : List Bool, p.length = d → (sub t p).all P = true) → t.all P = true
  | 0, t, _, hsub => by cases t <;> exact hsub [] rfl
  | _ + 1, leaf, _, _ => rfl
  | d + 1, node l k v r, htop, hsub => by
    simp only [topOK, Bool.and_eq_true] at htop
    simp only [all, Bool.and_eq_true]
    refine ⟨⟨htop.1.1, ?_⟩, ?_⟩
    · exact all_of_depth d l htop.1.2 fun p hp => hsub (false :: p) (by simp [hp])
    · exact all_of_depth d r htop.2 fun p hp => hsub (true :: p) (by simp [hp])

end NTree

/-! ### Permutations -/

theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

theorem perm_inv_apply_self {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

/-! ### Rotation systems from tables -/

/-- The dart with code `n < 2E`: edge `n / 2`, end `n % 2`. -/
def dartOfCode (hE : 0 < E) (n : ℕ) : Dart E := (⟨n / 2 % E, Nat.mod_lt _ hE⟩, decide (n % 2 = 1))

theorem dartOfCode_dartCode (hE : 0 < E) (d : Dart E) : dartOfCode hE (dartCode d) = d := by
  obtain ⟨e, b⟩ := d
  have he := e.isLt
  refine Prod.ext (Fin.ext ?_) ?_
  · show (2 * e.val + b.toNat) / 2 % E = e.val
    have h1 : (2 * e.val + b.toNat) / 2 = e.val := by cases b <;> simp; omega
    rw [h1, Nat.mod_eq_of_lt he]
  · show decide ((2 * e.val + b.toNat) % 2 = 1) = b
    cases b <;> simp

/-- The dart map of a table of dart codes. -/
def tableFun (hE : 0 < E) (t : List ℕ) (d : Dart E) : Dart E := dartOfCode hE (t.getD (dartCode d) 0)

/-- The inverse table: the position of each code. -/
def tableInv (t : List ℕ) : List ℕ := (List.range t.length).map fun j => t.idxOf j

/-- Whether `t` and its inverse table are mutually inverse on the darts. -/
def tableOK (hE : 0 < E) (t : List ℕ) : Bool :=
  (allDarts E).all fun d =>
    tableFun hE (tableInv t) (tableFun hE t d) == d && tableFun hE t (tableFun hE (tableInv t) d) == d

/-- The rotation system of a checked table. -/
def permOfTable (hE : 0 < E) (t : List ℕ) (h : tableOK hE t = true) : Equiv.Perm (Dart E) where
  toFun := tableFun hE t
  invFun := tableFun hE (tableInv t)
  left_inv d := by
    have := List.all_eq_true.1 h d (mem_allDarts d)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  right_inv d := by
    have := List.all_eq_true.1 h d (mem_allDarts d)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2

/-! ### Kernel call-by-value helpers -/

/-- Force a natural number to a kernel numeral before passing it to `k`, preventing exponential
term growth under call-by-name kernel reduction. -/
def cbvNat {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem cbvNat_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : cbvNat n k = k n := by
  cases n <;> rfl

/-- Strict-in-both-arguments maximum on `ℕ` for kernel reduction. -/
def cbvMax (a b : ℕ) : ℕ :=
  cbvNat a fun a' => cbvNat b fun b' => if a' ≤ b' then b' else a'

theorem cbvMax_eq (a b : ℕ) : cbvMax a b = max a b := by
  simp [cbvMax, cbvNat_eq, Nat.max_def]

/-! ### Integer roots -/

/-- Bisection for the integer `p`-th root of `x`, keeping `lo ^ p ≤ x`. -/
def irootAux (x p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    if lo + 1 < hi then
      cbvNat ((lo + hi) / 2) fun mid =>
        if mid ^ p ≤ x then irootAux x p n mid hi
        else irootAux x p n lo mid
    else lo

theorem irootAux_pow_le (x p : ℕ) :
    ∀ (n lo hi : ℕ), lo ^ p ≤ x → (irootAux x p n lo hi) ^ p ≤ x
  | 0, lo, hi, h => h
  | n + 1, lo, hi, h => by
    unfold irootAux
    split_ifs with h1
    · rw [cbvNat_eq]
      split_ifs with h2
      · exact irootAux_pow_le x p n _ hi h2
      · exact irootAux_pow_le x p n lo _ h
    · exact h

/-- The integer `p`-th root of `x` from the bracket `[lo, hi)`: the lower end is used only when
`lo ^ p ≤ x`. -/
def iroot (x p lo hi : ℕ) : ℕ :=
  cbvNat x fun x' =>
    cbvNat (if lo ^ p ≤ x' then lo else 0) fun lo' =>
      cbvNat hi fun hi' =>
        irootAux x' p 64 lo' hi'

theorem iroot_pow_le {x p : ℕ} (hp : 0 < p) (lo hi : ℕ) : (iroot x p lo hi) ^ p ≤ x := by
  unfold iroot
  simp only [cbvNat_eq]
  apply irootAux_pow_le
  split_ifs with h
  · exact h
  · rw [zero_pow hp.ne']; exact Nat.zero_le _

/-! ### Bounds A and B on a critical cell -/

/-- `∏ cell_j ^ ms_j` over paired entries. -/
def zipPow : List ℕ → List ℕ → ℕ
  | k :: ks, m :: ms => k ^ m * zipPow ks ms
  | _, _ => 1

/-- The lower bound of one class `(p, ms)` at the cell: `⌊(p^p ∏ cell_j^{ms_j})^{1/p}⌋`, from the
bracket `p · (min cell)^⌊S/p⌋ ≤ root ≤ p · (max cell)^⌈S/p⌉` with `S = ∑ ms`. -/
def classBound (cell : List ℕ) (c : ℕ × List ℕ) : ℕ :=
  if c.1 = 0 then 0 else
    iroot (c.1 ^ c.1 * zipPow cell c.2) c.1
      (c.1 * cell.foldr min (cell.headD 1) ^ (c.2.sum / c.1))
      (c.1 * cell.foldr max 1 ^ ((c.2.sum + c.1 - 1) / c.1) + 1)

/-- Bound A or B at a cell: the sum of its class bounds. -/
def boundL (cls : List (ℕ × List ℕ)) (cell : List ℕ) : ℕ := (cls.map (classBound cell)).sum

/-! ### Adams's bigon-chain bound in millionths -/

/-- Adams's weight `w(k)` in millionths, rounded up. -/
def wUp : ℕ → ℕ
  | 0 => 0
  | 1 => 3663863
  | 2 => 6089650
  | 3 => 7855000
  | 4 => 9237600
  | _ + 5 => 10149417

/-- Adams's subtraction `α(k)` at the largest size `k`, in millionths, rounded down. -/
def cutDown : ℕ → ℕ
  | 0 => 0
  | 1 => 15497100
  | 2 => 11164357
  | 3 => 10087000
  | 4 => 10287200
  | _ + 5 => 12110000

/-- The upper end of Adams's bound, in millionths, at the sizes `xs`. -/
def bcbU (xs : List ℕ) : ℕ := (xs.map wUp).sum - cutDown (xs.foldr max 0)

theorem bcbWeightCons_le_wUp {k : ℕ} :
    bcbWeightCons v3 v8 k ≤ (wUp k : ℝ) / 1000000 := by
  have hv3 := v3_bounds
  have hv8 := v8_bounds
  match k with
  | 0 => simp [bcbWeightCons, wUp]
  | 1 => simp only [bcbWeightCons, wUp]; push_cast; linarith [hv8.2]
  | 2 => simp only [bcbWeightCons, wUp]; push_cast; linarith [hv3.2]
  | 3 => simp only [bcbWeightCons, wUp]; norm_num
  | 4 => simp only [bcbWeightCons, wUp]; norm_num
  | k + 5 => simp only [bcbWeightCons, wUp]; push_cast; linarith [hv3.2]

theorem cutDown_le_bcbCutCons {k : ℕ} :
    (cutDown k : ℝ) / 1000000 ≤ bcbCutCons v3 k := by
  have hv3 := v3_bounds
  match k with
  | 0 => simp [bcbCutCons, cutDown]
  | 1 => simp only [bcbCutCons, cutDown]; norm_num
  | 2 => simp only [bcbCutCons, cutDown]; push_cast; linarith [hv3.1]
  | 3 => simp only [bcbCutCons, cutDown]; norm_num
  | 4 => simp only [bcbCutCons, cutDown]; norm_num
  | k + 5 => simp only [bcbCutCons, cutDown]; norm_num

theorem sum_ofFn_eq {β : Type*} [AddCommMonoid β] (a : Fin E → ℕ) (w : ℕ → β) :
    ((List.ofFn a).map w).sum = ∑ e, w (a e) := by
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem foldr_max_ofFn (a : Fin E → ℕ) : (List.ofFn a).foldr max 0 = maxTwist a := by
  unfold maxTwist
  apply le_antisymm
  · have key : ∀ l : List ℕ, (∀ x ∈ l, x ≤ Finset.univ.sup a) →
        l.foldr max 0 ≤ Finset.univ.sup a := by
      intro l hl
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.foldr_cons]
        exact max_le (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
    apply key
    intro x hx
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hx
    exact Finset.le_sup (Finset.mem_univ e)
  · apply Finset.sup_le
    intro e _
    have key : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
      intro l x hx
      induction l with
      | nil => simp at hx
      | cons y l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih hx).trans (le_max_right _ _)
    exact key _ _ (List.mem_ofFn.2 ⟨e, rfl⟩)

theorem foldr_max_perm {l l' : List ℕ} (h : l.Perm l') : l.foldr max 0 = l'.foldr max 0 :=
  h.foldr_eq' (fun x _ y _ z => max_left_comm y x z) 0

/-- Adams's conservative bound is at most `bcbU / 10^6` at any listing of the sizes. -/
theorem bcbUpper_le_bcbU (a : Fin E → ℕ) {xs : List ℕ} (hxs : xs.Perm (List.ofFn a)) :
    bcbUpper v3 v8 a ≤ (bcbU xs : ℝ) / 1000000 := by
  unfold bcbUpper bcbU
  have hsum : (xs.map wUp).sum = ∑ e, wUp (a e) := by
    rw [(hxs.map wUp).sum_eq, sum_ofFn_eq]
  have hmax : xs.foldr max 0 = maxTwist a := by
    rw [foldr_max_perm hxs, foldr_max_ofFn]
  rw [hsum, hmax]
  have hw : ∑ e, bcbWeightCons v3 v8 (a e) ≤ ∑ e, (wUp (a e) : ℝ) / 1000000 :=
    Finset.sum_le_sum fun e _ => bcbWeightCons_le_wUp
  rw [← Finset.sum_div] at hw
  have hc := cutDown_le_bcbCutCons (k := maxTwist a)
  have hsub : (∑ e, (wUp (a e) : ℝ)) - (cutDown (maxTwist a) : ℝ) ≤
      ((∑ e, wUp (a e) - cutDown (maxTwist a) : ℕ) : ℝ) := by
    rcases le_total (cutDown (maxTwist a)) (∑ e, wUp (a e)) with h | h
    · rw [Nat.cast_sub h, Nat.cast_sum]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : (∑ e, (wUp (a e) : ℝ)) ≤ (cutDown (maxTwist a) : ℝ) := by exact_mod_cast h
      linarith
  linarith [hw, hc, hsub]

/-! ### Certificates for the BCB floors -/

/-- `2π > piLo / 10^6`. -/
def piLo : ℕ := 6283184

/-- The certificate that `U / 10^6 < 2π log k`: with `y = expTaylorHiQP 10 (U / (16 piLo))`,
`y^16 < k`. -/
def floorCert (U k : ℕ) : Bool :=
  decide (U ≤ 16 * piLo) && decide (0 < k) && decide (0 ≤ (expTaylorHiQP 10 ⟨U, 16 * piLo⟩).num) &&
    decide (0 < (expTaylorHiQP 10 ⟨U, 16 * piLo⟩).den) &&
    decide ((expTaylorHiQP 10 ⟨U, 16 * piLo⟩).num.toNat ^ 16 <
      k * (expTaylorHiQP 10 ⟨U, 16 * piLo⟩).den ^ 16)

theorem floorCert_sound {U k : ℕ} (h : floorCert U k = true) :
    (U : ℝ) / 1000000 < 2 * Real.pi * Real.log (k : ℝ) := by
  simp only [floorCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hU, hk⟩, hnum⟩, hden⟩, hpow⟩ := h
  set y := expTaylorHiQP 10 ⟨U, 16 * piLo⟩ with hy
  have htay : QPair.leBool (expTaylorHiQP 10 ⟨U, 16 * piLo⟩) ⟨y.num.toNat, y.den⟩ = true := by
    rw [← hy]
    simp only [QPair.leBool, decide_eq_true_eq, Int.toNat_of_nonneg hnum]
    exact le_refl _
  have hlog := log_gt_of_exp16 k U piLo y.num.toNat y.den hk (by norm_num [piLo]) hU hden htay hpow
  have hpi := Real.pi_gt_d6
  have hU0 : (0 : ℝ) ≤ (U : ℝ) / (piLo : ℝ) := by positivity
  have hlogpos : 0 < Real.log (k : ℝ) := lt_of_le_of_lt hU0 hlog
  have hpiLo : (piLo : ℝ) / 1000000 < 2 * Real.pi := by
    have h2 : (piLo : ℝ) / 1000000 = 2 * (3.141592 : ℝ) := by norm_num [piLo]
    rw [h2]; linarith
  have hsplit : (U : ℝ) / 1000000 = (U : ℝ) / (piLo : ℝ) * ((piLo : ℝ) / 1000000) := by
    rw [div_mul_div_comm, mul_comm (U : ℝ) (piLo : ℝ),
      mul_div_mul_left _ _ (by norm_num [piLo] : (piLo : ℝ) ≠ 0)]
  rw [hsplit]
  calc (U : ℝ) / (piLo : ℝ) * ((piLo : ℝ) / 1000000)
      < Real.log (k : ℝ) * ((piLo : ℝ) / 1000000) :=
        mul_lt_mul_of_pos_right hlog (by norm_num [piLo])
    _ ≤ Real.log (k : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hpiLo.le hlogpos.le
    _ = 2 * Real.pi * Real.log (k : ℝ) := by ring

theorem floorCert_pos {U k : ℕ} (h : floorCert U k = true) : 0 < k := by
  simp only [floorCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- Every floor in the tree carries its certificate. -/
def checkFloors (fl : NTree ℕ) : Bool := fl.all floorCert

/-! ### The decision of a bound or an exact `τ` -/

/-- The nerve thresholds `B_7(D)`. -/
def nerveTable7 : List (ℕ × ℕ) :=
  [(10, 6290), (11, 4699), (12, 3511), (13, 2623), (14, 1959), (15, 1464), (16, 1093)]

theorem nerveTable7_sound {D B : ℕ} (h : (D, B) ∈ nerveTable7) : nerveThreshold 7 D = B := by
  have ht := nerveThresholds_t7_and_margin
  simp only [nerveTable7, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2.1
  · exact ht.2.2.2.2.1
  · exact ht.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.1

/-- The nerve decides a part with degree sum `D` at `τ ≥ lo`: the table's threshold at `D` is
below `lo`. -/
def nerveOK (nt : List (ℕ × ℕ)) (D lo : ℕ) : Bool := nt.any fun p => p.1 == D && decide (p.2 < lo)

/-- Adams's bound decides the sizes `full` at `τ ≥ lo`: the certified floor of `bcbU full` is at
most `lo`. -/
def bcbOK (fl : NTree ℕ) (full : List ℕ) (lo : ℕ) : Bool :=
  cbvNat (bcbU full) fun u =>
    match fl.find? u with
    | some k => decide (k ≤ lo)
    | none => false

/-- A lower bound `lo` for `τ` decides the part (with nerve degree sum `D` and sizes `full`):
`lo` exceeds the nerve threshold, or reaches the certified BCB floor. -/
def decideBound (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (D : ℕ) (full : List ℕ) (lo : ℕ) : Bool :=
  cbvNat lo fun lo' => nerveOK nt D lo' || bcbOK fl full lo'

/-! ### Signatures of parts -/

/-- The signature of a part: the classes `(p, ms)` of bounds A and B, the nerve degree sum `D`,
and the number of single crossings. -/
structure Sig where
  A : List (ℕ × List ℕ)
  B : List (ℕ × List ℕ)
  D : ℕ
  n : ℕ
  deriving DecidableEq

/-- The entries of a signature, as in the sweep's key. -/
def sigFlat (s : Sig) : List ℕ :=
  [s.n, s.D, s.A.length] ++ s.A.flatMap (fun c => c.1 :: c.2.length :: c.2) ++ [s.B.length] ++
    s.B.flatMap (fun c => c.1 :: c.2.length :: c.2)

/-- The key of a signature: its entries plus one, in base 256. -/
def sigKey (s : Sig) : ℕ := (sigFlat s).foldl (fun k x => k * 256 + x + 1) 0

/-- A non-increasing sort. -/
def descSort (l : List ℕ) : List ℕ := (natSort l).reverse

/-- Nerve cutoff `B(D) + 1`, if `D` is in the nerve table. -/
def nerveCutoff (nt : List (ℕ × ℕ)) (D : ℕ) : Option ℕ :=
  (nt.find? fun p => p.1 == D).map fun p => p.2 + 1

/-- Smallest threshold `T` deciding the sizes `full` (nerve cutoff or certified BCB floor). -/
def cellTarget (tN : Option ℕ) (fl : NTree ℕ) (full : List ℕ) : Option ℕ :=
  cbvNat (bcbU full) fun u =>
    match tN, fl.find? u with
    | none, t => t
    | t, none => t
    | some a, some b => some (min a b)

/-- Fast single-class check: class `(p, ms)` alone gives lower bound `≥ T`, without bisection. -/
def classGe (cell : List ℕ) (T : ℕ) (c : ℕ × List ℕ) : Bool :=
  c.1 != 0 && decide (T ^ c.1 ≤ c.1 ^ c.1 * zipPow cell c.2)

/-- Whether class list `cls` gives lower bound `≥ T` at `cell`: tries single-class power checks
first (no bisection), falling back to `boundL` only when needed. -/
def clsGe (cls : List (ℕ × List ℕ)) (cell : List ℕ) (T : ℕ) : Bool :=
  cls.any (classGe cell T) || decide (T ≤ boundL cls cell)

/-- Fast cell decision given precomputed nerve cutoff `tN` and single-crossing list `ones`. -/
def cellDecidedAt (tN : Option ℕ) (ones : List ℕ) (fl : NTree ℕ) (s : Sig)
    (cell : List ℕ) : Bool :=
  match cellTarget tN fl (cell ++ ones) with
  | none => false
  | some T => cbvNat T fun T' => s.A.any (classGe cell T') || clsGe s.B cell T'

/-- The cell of a critical part is decided by bound A or bound B. -/
def cellDecided (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (s : Sig) (cell : List ℕ) : Bool :=
  cellDecidedAt (nerveCutoff nt s.D) (List.replicate s.n 1) fl s cell

/-- Every critical cell of the signature is decided or listed in `und`. -/
def sigOK (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (E : ℕ) (s : Sig) (und : List (List ℕ)) : Bool :=
  let tN := nerveCutoff nt s.D
  let ones := List.replicate s.n 1
  (critCells (E - s.n) s.n).all fun cell => und.contains cell || cellDecidedAt tN ones fl s cell

/-- The check of every signature in the tree. -/
def checkSigs (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (E : ℕ)
    (sigs : NTree (Sig × List (List ℕ))) : Bool :=
  sigs.all fun k v => decide (sigKey v.1 = k) && sigOK nt fl E v.1 v.2

/-! ### The nerve degree sum of a part -/

/-- The largest degree sum `deg x + deg y` of a nerve edge whose ends have degree at least `2`
and sum at most `6t - 2 = 40`, for the diagonal choice `diag`. -/
def nerveMax (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) : ℕ :=
  (nerveEdges σ diag).foldl (fun acc uv =>
    if 2 ≤ nerveDeg σ diag uv.1 ∧ 2 ≤ nerveDeg σ diag uv.2 ∧
        nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2 ≤ 40 then
      max acc (nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2)
    else acc) 0

/-- Whether the diagonal choice `dl` is compatible with the part: a region that is not a single
crossing takes its own diagonal. -/
def diagCompatible (sl ol dl : List Bool) (E : ℕ) : Bool :=
  (List.finRange E).all fun e => bit ol e.val || (bit dl e.val == bit sl e.val)

/-- The nerve degree sum `D` of a part: the largest over compatible diagonal choices. -/
def nerveBest (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : ℕ :=
  ((boolLists E).filter (fun dl => diagCompatible sl ol dl E)).foldl
    (fun acc dl => max acc (nerveMax σ (fun e => bit dl e.val))) 0

/-- The signature of the part `(sl, ol)` of the map `σ`. -/
def sigOf (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : Sig :=
  ⟨sigA σ sl ol, sigB σ sl ol, nerveBest σ sl ol, (oneEdges (E := E) ol).length⟩

/-! ### Parts and the upward expansion -/

/-- The regions that may hold a single crossing: bundles whose least size is `1`. -/
def eligible (σ : Equiv.Perm (Dart E)) (sl : List Bool) : List (Fin E) :=
  (List.finRange E).filter fun e => bit sl e.val && minimumSize σ (labOf sl) e == 1

/-- The boolean list of a list of edges. -/
def maskOf (E : ℕ) (es : List (Fin E)) : List Bool := List.ofFn fun e : Fin E => decide (e ∈ es)

/-- The sets of single crossings of a labelling: the subsets of the eligible regions. -/
def onesLists (σ : Equiv.Perm (Dart E)) (sl : List Bool) : List (List Bool) :=
  (eligible σ sl).sublists.map (maskOf E)

/-- The free sizes of a row, in edge order. -/
def freeVals (ol : List Bool) (row : List ℕ) : List ℕ :=
  (freeEdges (E := E) ol).map fun e => rowFun row e

/-- The row with entry `k` raised by one. -/
def bumpAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: bumpAt xs k

/-- The exact decision of a row, by its `τ`. -/
def rowDecided (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (σ : Equiv.Perm (Dart E)) (sl : List Bool)
    (D : ℕ) (row : List ℕ) : Bool :=
  decideBound nt fl D row (tauL σ sl (rowFun row))

/-- The upward expansion of a part's undecided cells: every placement of an undecided cell is
decided or left, and the left rows are closed under raising an entry of at least `5`. -/
def expandOK (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (σ : Equiv.Perm (Dart E)) (sl ol : List Bool)
    (D : ℕ) (und : List (List ℕ)) (left : List (List ℕ)) : Bool :=
  left.all (fun row => row.length == E) &&
  und.all (fun cell => (rowsOf E ol cell).all fun row =>
    rowDecided nt fl σ sl D row || left.contains row) &&
  left.all (fun row => (List.range E).all fun k =>
    decide (row.getD k 0 < 5) || rowDecided nt fl σ sl D (bumpAt row k) ||
      left.contains (bumpAt row k))

/-- The check of one part. -/
def checkPart (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E))
    (sl ol : List Bool) : Bool :=
  match sigs.find? (sigKey (sigOf σ sl ol)) with
  | none => false
  | some v =>
    decide (v.1 = sigOf σ sl ol) &&
      (v.2.isEmpty ||
        match lefts.find? (fun x => x.1 == sl && x.2.1 == ol) with
        | none => false
        | some x => expandOK nt fl σ sl ol (sigOf σ sl ol).D v.2 x.2.2)

/-- The sweep on one labelling `sl` of the class map `σ`: it forces a merge, or every
twist-reduced set of single crossings it allows passes `checkPart`. -/
def checkLab (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E))
    (sl : List Bool) : Bool :=
  forcedMerge σ (labOf sl) ||
    (onesLists σ sl).all fun ol =>
      !twistReduced σ (labOf sl) (fun e => bit ol e.val) || checkPart nt fl sigs lefts σ sl ol

/-- The sweep on the class map `σ`: every labelling. -/
def checkRep (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E)) : Bool :=
  (boolLists E).all (checkLab nt fl sigs lefts σ)

/-! ### Fast precomputed nerve table for `checkRep` -/

/-- Degree of vertex `x` in an explicit edge list `es`. -/
def edgeDeg (es : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (es.filter fun uv => uv.1 == x).length + (es.filter fun uv => uv.2 == x).length

/-- Fast `nerveMax` on a precomputed edge list `es`, computing each endpoint's degree once. -/
def nerveMaxOfEdges (es : List (ℕ × ℕ)) : ℕ :=
  es.foldl (fun acc uv =>
    cbvNat (edgeDeg es uv.1) fun d1 =>
      cbvNat (edgeDeg es uv.2) fun d2 =>
        if 2 ≤ d1 ∧ 2 ≤ d2 ∧ d1 + d2 ≤ 40 then cbvMax acc (d1 + d2) else acc) 0

theorem nerveMaxOfEdges_eq (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) :
    nerveMaxOfEdges (nerveEdges σ diag) = nerveMax σ diag := by
  unfold nerveMaxOfEdges nerveMax
  congr 1
  funext acc uv
  simp only [cbvNat_eq, cbvMax_eq, edgeDeg, nerveDeg]
  rfl

/-- The `2E` fixed corner edges of the nerve of `σ`. -/
def nerveCorners (σ : Equiv.Perm (Dart E)) : List (ℕ × ℕ) :=
  (allDarts E).map fun d => (vertexOf σ d, faceNode E (faceOf σ d))

/-- The `E` bundle (`true`) or path (`false`) diagonal edges of `σ`. -/
def nerveDiags (σ : Equiv.Perm (Dart E)) (b : Bool) : List (ℕ × ℕ) :=
  (List.finRange E).map (diagonalOf σ b)

/-- Pick each edge's diagonal from precomputed bundle/path diagonal lists according to `ds`. -/
def selectDiags : List Bool → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | false :: ds, _ :: bs, p :: ps => p :: selectDiags ds bs ps
  | true :: ds, b :: bs, _ :: ps => b :: selectDiags ds bs ps
  | _, _, _ => []

theorem selectDiags_map {α : Type*} (f : Bool → α → ℕ × ℕ) :
    ∀ (ds : List Bool) (xs : List α), ds.length = xs.length →
      selectDiags ds (xs.map (f true)) (xs.map (f false)) = List.zipWith f ds xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | false :: ds, x :: xs, h => by
    simp only [List.map_cons, selectDiags, List.zipWith_cons_cons]
    congr 1
    exact selectDiags_map f ds xs (by simpa using h)
  | true :: ds, x :: xs, h => by
    simp only [List.map_cons, selectDiags, List.zipWith_cons_cons]
    congr 1
    exact selectDiags_map f ds xs (by simpa using h)

theorem nerveEdgesFast_eq (σ : Equiv.Perm (Dart E)) {dl : List Bool} (hdl : dl.length = E) :
    nerveCorners σ ++ selectDiags dl (nerveDiags σ true) (nerveDiags σ false) =
      nerveEdges σ (fun e => bit dl e.val) := by
  unfold nerveCorners nerveDiags nerveEdges
  congr 1
  rw [selectDiags_map (fun b e => diagonalOf σ b e) dl (List.finRange E) (by simp [hdl])]
  apply List.ext_getElem
  · simp [hdl]
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange]
    simp [bit_eq_getElem (hdl.symm ▸ h2)]

/-- Binary decision tree indexed by a list of booleans. -/
inductive BTree (α : Type) where
  | leaf (v : α) : BTree α
  | node (l r : BTree α) : BTree α

/-- Build a depth-`k` tree whose leaf at path `p` holds `f (acc.reverse ++ p)`. -/
def BTree.build (f : List Bool → ℕ) : ℕ → List Bool → BTree ℕ
  | 0, acc => .leaf (f acc.reverse)
  | k + 1, acc => .node (BTree.build f k (false :: acc)) (BTree.build f k (true :: acc))

/-- Maximum leaf value over all paths compatible with `(sl, ol)`. -/
def maxCompat : BTree ℕ → List Bool → List Bool → ℕ
  | .leaf v, _, _ => v
  | .node l r, s :: sl, o :: ol =>
    if o then cbvMax (maxCompat l sl ol) (maxCompat r sl ol)
    else if s then maxCompat r sl ol else maxCompat l sl ol
  | .node l _, _, _ => maxCompat l [] []

/-- Pointwise compatibility predicate matching `diagCompatible`. -/
def compatAt : List Bool → List Bool → List Bool → Prop
  | _, _, [] => True
  | s :: sl, o :: ol, d :: dl => (o = true ∨ d = s) ∧ compatAt sl ol dl
  | _, _, _ :: _ => False

theorem compatAt_iff :
    ∀ (sl ol dl : List Bool), sl.length = dl.length → ol.length = dl.length →
      (compatAt sl ol dl ↔ ∀ i, i < dl.length → bit ol i = true ∨ bit dl i = bit sl i)
  | [], [], [], _, _ => by simp [compatAt]
  | [], _, _ :: _, hs, _ => by simp at hs
  | _ :: _, [], _ :: _, _, ho => by simp at ho
  | _ :: _, _, [], hs, _ => by simp at hs
  | _, _ :: _, [], _, ho => by simp at ho
  | s :: sl, o :: ol, d :: dl, hs, ho => by
    have hs' : sl.length = dl.length := by simpa using hs
    have ho' : ol.length = dl.length := by simpa using ho
    simp only [compatAt, compatAt_iff sl ol dl hs' ho']
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa [bit] using h0
      | succ j => exact hrest j (by simpa using hi)
    · intro hall
      refine ⟨?_, fun j hj => hall (j + 1) (by simpa using hj)⟩
      simpa [bit] using hall 0 (by simp)

theorem diagCompatible_iff_compatAt {sl ol dl : List Bool}
    (hs : sl.length = E) (ho : ol.length = E) (hd : dl.length = E) :
    diagCompatible sl ol dl E = true ↔ compatAt sl ol dl := by
  rw [compatAt_iff sl ol dl (hs.trans hd.symm) (ho.trans hd.symm)]
  simp only [diagCompatible, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi
    exact h ⟨i, hd ▸ hi⟩
  · intro h e
    exact h e.val (hd.symm ▸ e.isLt)

theorem le_maxCompat_build (f : List Bool → ℕ) :
    ∀ (k : ℕ) (acc sl ol dl : List Bool),
      sl.length = k → ol.length = k → dl.length = k → compatAt sl ol dl →
      f (acc.reverse ++ dl) ≤ maxCompat (BTree.build f k acc) sl ol
  | 0, acc, [], [], [], _, _, _, _ => by simp [BTree.build, maxCompat]
  | 0, _, _ :: _, _, _, hs, _, _, _ => by simp at hs
  | 0, _, _, _ :: _, _, _, ho, _, _ => by simp at ho
  | 0, _, _, _, _ :: _, _, _, hd, _ => by simp at hd
  | _ + 1, _, [], _, _, hs, _, _, _ => by simp at hs
  | _ + 1, _, _, [], _, _, ho, _, _ => by simp at ho
  | _ + 1, _, _, _, [], _, _, hd, _ => by simp at hd
  | k + 1, acc, s :: sl, o :: ol, d :: dl, hs, ho, hd, h => by
    have hs' : sl.length = k := by simpa using hs
    have ho' : ol.length = k := by simpa using ho
    have hd' : dl.length = k := by simpa using hd
    have happ : acc.reverse ++ d :: dl = (d :: acc).reverse ++ dl := by simp
    rw [happ]
    simp only [compatAt] at h
    simp only [BTree.build, maxCompat, cbvMax_eq]
    cases o
    · simp only [Bool.false_eq_true, false_or] at h
      rcases h with ⟨rfl, hrest⟩
      cases d
      · simp only [Bool.false_eq_true, ite_false]
        exact le_maxCompat_build f k (false :: acc) sl ol dl hs' ho' hd' hrest
      · simp only [ite_true]
        exact le_maxCompat_build f k (true :: acc) sl ol dl hs' ho' hd' hrest
    · simp only [ite_true]
      cases d
      · exact (le_maxCompat_build f k (false :: acc) sl ol dl hs' ho' hd' h.2).trans
          (le_max_left _ _)
      · exact (le_maxCompat_build f k (true :: acc) sl ol dl hs' ho' hd' h.2).trans
          (le_max_right _ _)

theorem maxCompat_build_mem (f : List Bool → ℕ) :
    ∀ (k : ℕ) (acc sl ol : List Bool),
      sl.length = k → ol.length = k →
      ∃ dl, dl.length = k ∧ compatAt sl ol dl ∧
        maxCompat (BTree.build f k acc) sl ol = f (acc.reverse ++ dl)
  | 0, acc, [], [], _, _ => ⟨[], rfl, trivial, by simp [BTree.build, maxCompat]⟩
  | 0, _, _ :: _, _, hs, _ => by simp at hs
  | 0, _, _, _ :: _, _, ho => by simp at ho
  | _ + 1, _, [], _, hs, _ => by simp at hs
  | _ + 1, _, _, [], _, ho => by simp at ho
  | k + 1, acc, s :: sl, o :: ol, hs, ho => by
    have hs' : sl.length = k := by simpa using hs
    have ho' : ol.length = k := by simpa using ho
    obtain ⟨dl0, hd0, hc0, he0⟩ := maxCompat_build_mem f k (false :: acc) sl ol hs' ho'
    obtain ⟨dl1, hd1, hc1, he1⟩ := maxCompat_build_mem f k (true :: acc) sl ol hs' ho'
    simp only [BTree.build, maxCompat, cbvMax_eq]
    cases o
    · simp only [Bool.false_eq_true, ite_false]
      cases s
      · refine ⟨false :: dl0, by simp [hd0], ⟨Or.inr rfl, hc0⟩, ?_⟩
        simpa using he0
      · refine ⟨true :: dl1, by simp [hd1], ⟨Or.inr rfl, hc1⟩, ?_⟩
        simpa using he1
    · simp only [ite_true]
      rcases le_total (maxCompat (BTree.build f k (false :: acc)) sl ol)
          (maxCompat (BTree.build f k (true :: acc)) sl ol) with hle | hle
      · refine ⟨true :: dl1, by simp [hd1], ⟨Or.inl rfl, hc1⟩, ?_⟩
        rw [max_eq_right hle]; simpa using he1
      · refine ⟨false :: dl0, by simp [hd0], ⟨Or.inl rfl, hc0⟩, ?_⟩
        rw [max_eq_left hle]; simpa using he0

theorem foldl_max_le {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (init M : ℕ), init ≤ M → (∀ x ∈ l, g x ≤ M) →
      l.foldl (fun acc x => max acc (g x)) init ≤ M
  | [], _, _, h0, _ => h0
  | x :: l, init, M, h0, hl =>
    foldl_max_le g l (max init (g x)) M (max_le h0 (hl x (by simp)))
      (fun y hy => hl y (by simp [hy]))

theorem le_foldl_max_init {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (g x)) init
  | [], _ => le_rfl
  | x :: l, init => (le_max_left init (g x)).trans (le_foldl_max_init g l _)

theorem le_foldl_max {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (init : ℕ) {x : α}, x ∈ l →
      g x ≤ l.foldl (fun acc y => max acc (g y)) init
  | [], _, _, hx => by simp at hx
  | y :: l, init, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right init (g x)).trans (le_foldl_max_init g l _)
    · exact le_foldl_max g l (max init (g y)) hx

/-- Precomputed depth-`E` nerve-maximum table for all `2^E` diagonal choices of `σ`. -/
def nerveTree (σ : Equiv.Perm (Dart E)) : BTree ℕ :=
  let cs := nerveCorners σ
  let bs := nerveDiags σ true
  let ps := nerveDiags σ false
  BTree.build (fun dl => nerveMaxOfEdges (cs ++ selectDiags dl bs ps)) E []

theorem maxCompat_nerveTree_eq (σ : Equiv.Perm (Dart E)) {sl ol : List Bool}
    (hs : sl.length = E) (ho : ol.length = E) :
    maxCompat (nerveTree σ) sl ol = nerveBest σ sl ol := by
  set f : List Bool → ℕ := fun dl =>
    nerveMaxOfEdges (nerveCorners σ ++ selectDiags dl (nerveDiags σ true) (nerveDiags σ false))
  have hf : ∀ dl : List Bool, dl.length = E → f dl = nerveMax σ (fun e => bit dl e.val) := by
    intro dl hdl
    show nerveMaxOfEdges _ = _
    rw [nerveEdgesFast_eq σ hdl, nerveMaxOfEdges_eq]
  apply le_antisymm
  · obtain ⟨dl, hdl, hcompat, heq⟩ := maxCompat_build_mem f E [] sl ol hs ho
    change maxCompat (BTree.build f E []) sl ol ≤ _
    rw [heq, List.reverse_nil, List.nil_append, hf dl hdl]
    exact le_foldl_max (fun dl => nerveMax σ (fun e => bit dl e.val)) _ 0
      (List.mem_filter.2 ⟨mem_boolLists_iff.2 hdl,
        (diagCompatible_iff_compatAt hs ho hdl).2 hcompat⟩)
  · apply foldl_max_le _ _ 0 _ (Nat.zero_le _)
    intro dl hmem
    obtain ⟨hbl, hdc⟩ := List.mem_filter.1 hmem
    have hdl : dl.length = E := mem_boolLists_iff.1 hbl
    have hcompat : compatAt sl ol dl := (diagCompatible_iff_compatAt hs ho hdl).1 hdc
    rw [← hf dl hdl]
    change f dl ≤ maxCompat (BTree.build f E []) sl ol
    have := le_maxCompat_build f E [] sl ol dl hs ho hdl hcompat
    simpa using this

theorem list_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- Signature computed with a precomputed nerve table `ntree`. -/
def sigOfFast (ntree : BTree ℕ) (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : Sig :=
  ⟨sigA σ sl ol, sigB σ sl ol, maxCompat ntree sl ol, (oneEdges (E := E) ol).length⟩

/-- Fast part check reusing the precomputed nerve table `ntree`. -/
def checkPartFast (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E))
    (ntree : BTree ℕ) (sl ol : List Bool) : Bool :=
  let s := sigOfFast ntree σ sl ol
  cbvNat (sigKey s) fun key =>
    match sigs.find? key with
    | none => false
    | some v =>
      decide (v.1 = s) &&
        (v.2.isEmpty ||
          match lefts.find? (fun x => x.1 == sl && x.2.1 == ol) with
          | none => false
          | some x => expandOK nt fl σ sl ol s.D v.2 x.2.2)

/-- Fast labelling check reusing the precomputed nerve table `ntree`. -/
def checkLabFast (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E))
    (ntree : BTree ℕ) (sl : List Bool) : Bool :=
  forcedMerge σ (labOf sl) ||
    (onesLists σ sl).all fun ol =>
      !twistReduced σ (labOf sl) (fun e => bit ol e.val) ||
        checkPartFast nt fl sigs lefts σ ntree sl ol

/-- Fast class-map sweep precomputing all `2^E` nerve degree maxima once per map. -/
def checkRepFast (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E)) : Bool :=
  let ntree := nerveTree σ
  (boolLists E).all (checkLabFast nt fl sigs lefts σ ntree)

theorem checkRepFast_eq (nt : List (ℕ × ℕ)) (fl : NTree ℕ)
    (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart E)) :
    checkRepFast nt fl sigs lefts σ = checkRep nt fl sigs lefts σ := by
  unfold checkRepFast checkRep
  apply list_all_congr
  intro sl hsl
  have hs : sl.length = E := mem_boolLists_iff.1 hsl
  unfold checkLabFast checkLab
  congr 1
  apply list_all_congr
  intro ol hol
  obtain ⟨es, _, rfl⟩ := List.mem_map.1 hol
  have ho : (maskOf E es).length = E := by simp [maskOf]
  congr 1
  unfold checkPartFast checkPart sigOfFast sigOf
  simp only [cbvNat_eq, maxCompat_nerveTree_eq σ hs ho]

theorem boolLists_succ_all {n : ℕ} {P : List Bool → Bool}
    (h0 : ((boolLists n).map (false :: ·)).all P = true)
    (h1 : ((boolLists n).map (true :: ·)).all P = true) :
    (boolLists (n + 1)).all P = true := by
  rw [List.all_eq_true] at h0 h1 ⊢
  intro sl hsl
  rw [boolLists, List.mem_flatMap] at hsl
  obtain ⟨l, hl, hmem⟩ := hsl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact h0 _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  · exact h1 _ (List.mem_map.2 ⟨l, hl, rfl⟩)

/-- Half-sweep on a class map `σ` for labellings starting with bit `b`. -/
def checkRepFastBit (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart (E + 1)))
    (b : Bool) : Bool :=
  let ntree := nerveTree σ
  ((boolLists E).map (b :: ·)).all (checkLabFast nt fl sigs lefts σ ntree)

theorem checkRep_of_bits (nt : List (ℕ × ℕ)) (fl : NTree ℕ)
    (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart (E + 1)))
    (h0 : checkRepFastBit nt fl sigs lefts σ false = true)
    (h1 : checkRepFastBit nt fl sigs lefts σ true = true) :
    checkRep nt fl sigs lefts σ = true := by
  rw [← checkRepFast_eq]
  exact boolLists_succ_all h0 h1

/-- Quarter-sweep on a class map `σ` for labellings starting with bits `b0, b1`. -/
def checkRepFastBits2 (nt : List (ℕ × ℕ)) (fl : NTree ℕ) (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart (E + 2)))
    (b0 b1 : Bool) : Bool :=
  let ntree := nerveTree σ
  ((boolLists E).map fun l => b0 :: b1 :: l).all (checkLabFast nt fl sigs lefts σ ntree)

theorem checkRepFastBit_of_bits2 (nt : List (ℕ × ℕ)) (fl : NTree ℕ)
    (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart (E + 2)))
    (b0 : Bool)
    (h0 : checkRepFastBits2 nt fl sigs lefts σ b0 false = true)
    (h1 : checkRepFastBits2 nt fl sigs lefts σ b0 true = true) :
    checkRepFastBit nt fl sigs lefts σ b0 = true := by
  unfold checkRepFastBit
  rw [List.all_map]
  exact boolLists_succ_all
    (by simpa [checkRepFastBits2, List.all_map, Function.comp_def] using h0)
    (by simpa [checkRepFastBits2, List.all_map, Function.comp_def] using h1)

theorem checkRep_of_bits2 (nt : List (ℕ × ℕ)) (fl : NTree ℕ)
    (sigs : NTree (Sig × List (List ℕ)))
    (lefts : List (List Bool × List Bool × List (List ℕ))) (σ : Equiv.Perm (Dart (E + 2)))
    (h00 : checkRepFastBits2 nt fl sigs lefts σ false false = true)
    (h01 : checkRepFastBits2 nt fl sigs lefts σ false true = true)
    (h10 : checkRepFastBits2 nt fl sigs lefts σ true false = true)
    (h11 : checkRepFastBits2 nt fl sigs lefts σ true true = true) :
    checkRep nt fl sigs lefts σ = true :=
  checkRep_of_bits nt fl sigs lefts σ
    (checkRepFastBit_of_bits2 nt fl sigs lefts σ false h00 h01)
    (checkRepFastBit_of_bits2 nt fl sigs lefts σ true h10 h11)

end Sweep
end KnotVolume
