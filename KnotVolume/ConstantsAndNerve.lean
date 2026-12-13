/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.DefsAndMaps
public import KnotVolume.NervePolyhedron
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic

/-!
# Main Lemma 1 (`lem:nerve-bound`): Certified Constants, Orthoscheme Maximization, and Nerve Thresholds

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard 3 axioms only) of:

1. **General Euler acceleration of completely monotone alternating series** (`fwdDiff`,
   `CompletelyMonotone`, `completelyMonotone_inv_linear`, `completelyMonotone_inv_sq`,
   `euler_accel_bounds`) together with a zero-division `O(r · N)` pure-`ℤ` interval evaluator
   (`IntIV`, `eulerBoundsIV`).
2. **Certified high-precision enclosures of transcendental constants directly from their exact
   series definitions**:
   - Catalan's constant `catalanG = ∑' k, (-1)^k / (2k+1)^2` to `7 × 10⁻¹¹` precision,
   - Regular ideal octahedral volume `v8 = 4 * catalanG`,
   - Regular ideal tetrahedral volume `v3 = (√3 / 2) * ∑' k, (-1)^k * (1/(3k+1)^2 + 1/(3k+2)^2)`
     to `2 × 10⁻⁹` precision,
   - `exp(catalanG / π)` to `3 × 10⁻¹⁰` precision via Mathlib's `Real.pi_gt_d20`/`pi_lt_d20` and
     `Real.exp_bound'`.
3. **Calculus maximization of Milnor's orthoscheme sum** (`orthoscheme_sum_le_catalan`):
   `Λ(θ) + Λ(π/2 - θ) ≤ 2 Λ(π/4) = G` for all `θ ∈ (0, π/2)`.
4. **Polyhedral edge-count algebra and Main Lemma 1 (`lem_nerve_bound`)**:
   - Exact edge count `6t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6t - 2 - (d₁ + d₂)` and ABEV
     Lemma 3.2 equivalence `(3t - 4 - m/2)(v₈/2) = (6t - 2 - D)G`,
   - Reduction from atomic published geometric hypotheses (`NervePolyhedronHyp`) to
     `vol(S³ \ K) < 2(6t - 2 - D_max)G` and the determinant threshold `det(K) > B_t(D_max)`.
5. **All 25 exact nerve thresholds `B_t(D)` for `t ∈ {5, 6, 7, 8}`**, shift identity
   `B_{t+1}(D + 6) = B_t(D)`, and certified integer-distance margins `> 0.1389` (`t = 7`) and
   `> 0.0809` (`t = 8`).
-/

@[expose] public section

namespace KnotVolume

open Finset Filter Topology

/-! ### 1. Transparent Rational-Pair Arithmetic (`QPair`) for Fast Taylor Verification -/

/-- Transparent rational pair `(num, den)` (`den > 0`) for fast pure-kernel `decide` arithmetic
without opaque `Rat.div` reduction in Lean 4.35 `module` mode. -/
structure QPair where
  num : ℤ
  den : ℕ
  deriving DecidableEq, Repr

/-- Normalize `(n, d)` by dividing both by `gcd(|n|, d)`. -/
def QPair.norm (n : ℤ) (d : ℕ) : QPair :=
  let g := Nat.gcd n.natAbs d
  if g = 0 then ⟨0, 1⟩ else ⟨n / (g : ℤ), d / g⟩

def QPair.add (a b : QPair) : QPair := QPair.norm (a.num * b.den + b.num * a.den) (a.den * b.den)
def QPair.sub (a b : QPair) : QPair := QPair.norm (a.num * b.den - b.num * a.den) (a.den * b.den)
def QPair.mul (a b : QPair) : QPair := QPair.norm (a.num * b.num) (a.den * b.den)
def QPair.divNat (a : QPair) (k : ℕ) : QPair := QPair.norm a.num (a.den * k)
def QPair.ltBool (a b : QPair) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))
def QPair.leBool (a b : QPair) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
noncomputable def QPair.toReal (a : QPair) : ℝ := (a.num : ℝ) / (a.den : ℝ)

theorem QPair.norm_den_pos (n : ℤ) {d : ℕ} (hd : 0 < d) : 0 < (QPair.norm n d).den := by
  unfold QPair.norm
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  simp only [hg_ne, ↓reduceIte]
  have hle : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)
  exact Nat.div_pos hle hg_pos

theorem QPair.norm_toReal (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (QPair.norm n d).toReal = (n : ℝ) / (d : ℝ) := by
  unfold QPair.norm QPair.toReal
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  simp only [hg_ne, ↓reduceIte]
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hgn_nat : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hgn : (g : ℤ) ∣ n := Int.ofNat_dvd_left.mpr hgn_nat
  have hd_eq : (d / g : ℕ) * g = d := Nat.div_mul_cancel hgd
  have hn_eq : (n / (g : ℤ)) * (g : ℤ) = n := Int.ediv_mul_cancel hgn
  have hd_eqR : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
  have hn_eqR : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
  rw [← hn_eqR, ← hd_eqR, mul_div_mul_right _ _ hgR]

theorem QPair.add_den_pos {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (a.add b).den := QPair.norm_den_pos _ (Nat.mul_pos ha hb)

theorem QPair.mul_den_pos {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (a.mul b).den := QPair.norm_den_pos _ (Nat.mul_pos ha hb)

theorem QPair.divNat_den_pos {a : QPair} {k : ℕ} (ha : 0 < a.den) (hk : 0 < k) :
    0 < (a.divNat k).den := QPair.norm_den_pos _ (Nat.mul_pos ha hk)

theorem QPair.add_toReal {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.add b).toReal = a.toReal + b.toReal := by
  unfold QPair.add
  rw [QPair.norm_toReal _ (Nat.mul_pos ha hb)]
  unfold QPair.toReal
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  push_cast
  field_simp [haR, hbR]

theorem QPair.mul_toReal {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.mul b).toReal = a.toReal * b.toReal := by
  unfold QPair.mul
  rw [QPair.norm_toReal _ (Nat.mul_pos ha hb)]
  unfold QPair.toReal
  push_cast
  ring

theorem QPair.divNat_toReal {a : QPair} {k : ℕ} (ha : 0 < a.den) (hk : 0 < k) :
    (a.divNat k).toReal = a.toReal / (k : ℝ) := by
  unfold QPair.divNat
  rw [QPair.norm_toReal _ (Nat.mul_pos ha hk)]
  unfold QPair.toReal
  push_cast
  rw [div_div]

theorem QPair.lt_of_ltBool {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : a.ltBool b = true) : a.toReal < b.toReal := by
  unfold QPair.ltBool at h
  rw [decide_eq_true_eq] at h
  have hR : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast h
  unfold QPair.toReal
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact hR

theorem QPair.le_of_leBool {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : a.leBool b = true) : a.toReal ≤ b.toReal := by
  unfold QPair.leBool at h
  rw [decide_eq_true_eq] at h
  have hR : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast h
  unfold QPair.toReal
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact hR

/-! ### 2. Forward Differences, Complete Monotonicity, and Euler Acceleration -/

/-- `r`-th iterated backward-sign forward difference `Δ^r f(k)`, defined by
`Δ^0 f(k) = f(k)` and `Δ^{r+1} f(k) = Δ^r f(k) - Δ^r f(k + 1)`. -/
def fwdDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, k => f k
  | r + 1, f, k => fwdDiff r f k - fwdDiff r f (k + 1)

theorem fwdDiff_zero (f : ℕ → ℝ) (k : ℕ) : fwdDiff 0 f k = f k := rfl

theorem fwdDiff_succ (r : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    fwdDiff (r + 1) f k = fwdDiff r f k - fwdDiff r f (k + 1) := rfl

theorem fwdDiff_succ_right (r : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    fwdDiff (r + 1) f k = fwdDiff r (fwdDiff 1 f) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [fwdDiff_succ, ih k, ih (k + 1), ← fwdDiff_succ]

theorem fwdDiff_add (r : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    fwdDiff r (fun n => f n + g n) k = fwdDiff r f k + fwdDiff r g k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [fwdDiff_succ, ih k, ih (k + 1), fwdDiff_succ, fwdDiff_succ]
    ring

theorem fwdDiff_shift (r : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    fwdDiff r (fun n => f (n + 1)) k = fwdDiff r f (k + 1) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [fwdDiff_succ, ih k, ih (k + 1), ← fwdDiff_succ]

/-- A real sequence `f : ℕ → ℝ` is completely monotone if every iterated forward difference
`Δ^r f(k)` is nonnegative for all `r, k : ℕ`. -/
def CompletelyMonotone (f : ℕ → ℝ) : Prop :=
  ∀ r k : ℕ, 0 ≤ fwdDiff r f k

theorem CompletelyMonotone.antitone_fwdDiff {f : ℕ → ℝ} (hf : CompletelyMonotone f) (r : ℕ) :
    Antitone (fwdDiff r f) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h := hf (r + 1) k
  rw [fwdDiff_succ] at h
  linarith

theorem CompletelyMonotone.add {f g : ℕ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun k => f k + g k) := fun r k => by
  rw [fwdDiff_add]
  exact add_nonneg (hf r k) (hg r k)

theorem CompletelyMonotone.shift {f : ℕ → ℝ} (hf : CompletelyMonotone f) :
    CompletelyMonotone (fun k => f (k + 1)) := fun r k => by
  rw [fwdDiff_shift]
  exact hf r (k + 1)

theorem CompletelyMonotone.step {f : ℕ → ℝ} (hf : CompletelyMonotone f) :
    CompletelyMonotone (fwdDiff 1 f) := fun r k => by
  rw [← fwdDiff_succ_right]
  exact hf (r + 1) k

/-- Product of two completely monotone sequences is completely monotone. -/
theorem CompletelyMonotone.mul {f g : ℕ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun k => f k * g k) := by
  intro r
  induction r generalizing f g with
  | zero =>
    intro k
    exact mul_nonneg (hf 0 k) (hg 0 k)
  | succ r ih =>
    intro k
    rw [fwdDiff_succ_right]
    have hprod : fwdDiff 1 (fun n => f n * g n) =
        fun n => f n * fwdDiff 1 g n + fwdDiff 1 f n * g (n + 1) := by
      funext n
      simp only [fwdDiff_succ, fwdDiff_zero]
      ring
    rw [hprod, fwdDiff_add]
    exact add_nonneg (ih hf hg.step k) (ih hf.step hg.shift k)

/-- Exact closed form for the `r`-th forward difference of `k ↦ 1 / (a * k + b)`. -/
theorem fwdDiff_inv_linear (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r k : ℕ) :
    fwdDiff r (fun n => 1 / (a * (n : ℝ) + b)) k =
    (r.factorial : ℝ) * a ^ r / ∏ j ∈ range (r + 1), (a * ((k + j : ℕ) : ℝ) + b) := by
  induction r generalizing k with
  | zero =>
    simp [fwdDiff_zero]
  | succ r ih =>
    rw [fwdDiff_succ, ih k, ih (k + 1)]
    have hpos : ∀ m : ℕ, 0 < a * (m : ℝ) + b := fun m => by positivity
    set P := ∏ j ∈ range (r + 2), (a * ((k + j : ℕ) : ℝ) + b)
    have hP_left : P = (∏ j ∈ range (r + 1), (a * ((k + j : ℕ) : ℝ) + b)) *
        (a * ((k + (r + 1) : ℕ) : ℝ) + b) := by
      simpa [P] using Finset.prod_range_succ (fun j => a * ((k + j : ℕ) : ℝ) + b) (r + 1)
    have hP_right : P = (a * (k : ℝ) + b) *
        (∏ j ∈ range (r + 1), (a * ((k + 1 + j : ℕ) : ℝ) + b)) := by
      have h := Finset.prod_range_succ' (fun j => a * ((k + j : ℕ) : ℝ) + b) (r + 1)
      have hcongr : ∏ j ∈ range (r + 1), (a * ((k + (j + 1) : ℕ) : ℝ) + b) =
          ∏ j ∈ range (r + 1), (a * ((k + 1 + j : ℕ) : ℝ) + b) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        exact_mod_cast (show k + (j + 1) = k + 1 + j by omega)
      rw [hcongr] at h
      simpa [P, mul_comm] using h
    have hterm1 : (r.factorial : ℝ) * a ^ r /
        (∏ j ∈ range (r + 1), (a * ((k + j : ℕ) : ℝ) + b)) =
        (r.factorial : ℝ) * a ^ r * (a * ((k + (r + 1) : ℕ) : ℝ) + b) / P := by
      rw [hP_left, mul_div_mul_right _ _ (ne_of_gt (hpos (k + (r + 1))))]
    have hterm2 : (r.factorial : ℝ) * a ^ r /
        (∏ j ∈ range (r + 1), (a * ((k + 1 + j : ℕ) : ℝ) + b)) =
        (r.factorial : ℝ) * a ^ r * (a * (k : ℝ) + b) / P := by
      rw [hP_right, mul_comm (a * (k : ℝ) + b), mul_div_mul_right _ _ (ne_of_gt (hpos k))]
    rw [hterm1, hterm2, ← sub_div]
    congr 1
    push_cast [Nat.factorial_succ]
    ring

theorem completelyMonotone_inv_linear (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    CompletelyMonotone (fun n => 1 / (a * (n : ℝ) + b)) := fun r k => by
  rw [fwdDiff_inv_linear a b ha hb r k]
  exact div_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)

theorem completelyMonotone_inv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    CompletelyMonotone (fun n => 1 / (a * (n : ℝ) + b) ^ 2) := by
  have h := (completelyMonotone_inv_linear a b ha hb).mul (completelyMonotone_inv_linear a b ha hb)
  have heq : (fun n : ℕ => (1 / (a * (n : ℝ) + b)) * (1 / (a * (n : ℝ) + b))) =
      (fun n : ℕ => 1 / (a * (n : ℝ) + b) ^ 2) := by
    funext n
    rw [one_div_mul_one_div, sq]
  rwa [heq] at h

/-- Summability is preserved under forward differencing. -/
theorem summable_fwdDiff {f : ℕ → ℝ} (hf : Summable f) (r : ℕ) :
    Summable (fwdDiff r f) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    have hshift : Summable (fun k => fwdDiff r f (k + 1)) :=
      ih.comp_injective Nat.succ_injective
    exact ih.sub hshift

/-- Single Euler-acceleration step on an alternating absolutely summable series:
`∑' k, (-1)^k f(k) = f(0)/2 + (1/2) ∑' k, (-1)^k (f(k) - f(k+1))`. -/
theorem euler_step {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * f k =
    f 0 / 2 + (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ k * fwdDiff 1 f k := by
  have halt : Summable (fun k : ℕ => (-1 : ℝ) ^ k * f k) := hf.alternating
  have hshift_f : Summable (fun k : ℕ => f (k + 1)) := hf.comp_injective Nat.succ_injective
  have halt_shift : Summable (fun k : ℕ => (-1 : ℝ) ^ k * f (k + 1)) := hshift_f.alternating
  have hsplit : ∑' k : ℕ, (-1 : ℝ) ^ k * f k =
      f 0 - ∑' k : ℕ, (-1 : ℝ) ^ k * f (k + 1) := by
    rw [halt.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, pow_succ', neg_mul, tsum_neg, sub_eq_add_neg]
  have hdiff : ∑' k : ℕ, (-1 : ℝ) ^ k * fwdDiff 1 f k =
      (∑' k : ℕ, (-1 : ℝ) ^ k * f k) - ∑' k : ℕ, (-1 : ℝ) ^ k * f (k + 1) := by
    have heq : (fun k : ℕ => (-1 : ℝ) ^ k * fwdDiff 1 f k) =
        fun k : ℕ => (-1 : ℝ) ^ k * f k - (-1 : ℝ) ^ k * f (k + 1) := by
      funext k; simp [fwdDiff_succ, fwdDiff_zero, mul_sub]
    rw [heq, halt.tsum_sub halt_shift]
  linarith

/-- `r`-step iterated Euler-acceleration identity. -/
theorem euler_accel_eq (r : ℕ) {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * f k =
    (∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1)) +
    (1 / 2 ^ r) * ∑' k : ℕ, (-1 : ℝ) ^ k * fwdDiff r f k := by
  induction r with
  | zero => simp [fwdDiff_zero]
  | succ r ih =>
    rw [ih, Finset.sum_range_succ, euler_step (summable_fwdDiff hf r)]
    have hstep : fwdDiff 1 (fwdDiff r f) = fwdDiff (r + 1) f := by
      funext k; rfl
    rw [hstep]
    ring

/-- **Euler-accelerated Leibniz bracketing theorem**: for any summable completely monotone
sequence `f`, the `r`-step Euler-accelerated partial sums of length `2m` and `2m + 1` bracket
`∑' k, (-1)^k f(k)` from below and above. -/
theorem euler_accel_bounds (r m : ℕ) {f : ℕ → ℝ} (hf : Summable f)
    (hcm : CompletelyMonotone f) :
    (∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1)) +
      (1 / 2 ^ r) * ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * fwdDiff r f k
      ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * f k ∧
    ∑' k : ℕ, (-1 : ℝ) ^ k * f k ≤
    (∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1)) +
      (1 / 2 ^ r) * ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * fwdDiff r f k := by
  rw [euler_accel_eq r hf]
  have htend := (summable_fwdDiff hf r).tendsto_alternating_series_tsum
  have hanti := hcm.antitone_fwdDiff r
  have hlo := hanti.alternating_series_le_tendsto htend m
  have hhi := hanti.tendsto_le_alternating_series htend m
  constructor <;> gcongr

/-! ### 3. Zero-Division Pure-`ℤ` Interval Evaluator for Euler Acceleration -/

/-- Scaled integer interval `(lo, hi)` representing `[lo / M, hi / M]`. -/
abbrev IntIV := ℤ × ℤ

/-- Interval containment predicate: `x ∈ [iv.1 / M, iv.2 / M]`. -/
def IntIV.Contains (M : ℝ) (iv : IntIV) (x : ℝ) : Prop :=
  (iv.1 : ℝ) / M ≤ x ∧ x ≤ (iv.2 : ℝ) / M

/-- Interval subtraction `[a₁, a₂] - [b₁, b₂] = [a₁ - b₂, a₂ - b₁]`. -/
def IntIV.sub (a b : IntIV) : IntIV := (a.1 - b.2, a.2 - b.1)

theorem IntIV.sub_contains {M : ℝ} {a b : IntIV} {x y : ℝ}
    (hx : IntIV.Contains M a x) (hy : IntIV.Contains M b y) :
    IntIV.Contains M (IntIV.sub a b) (x - y) := by
  unfold IntIV.Contains IntIV.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨by linarith, by linarith⟩

/-- Linear-time interval forward-difference pass (ZERO `gcd`, ZERO division). -/
def listDiffIV : List IntIV → List IntIV
  | [] => []
  | [_] => []
  | a :: b :: rest => IntIV.sub a b :: listDiffIV (b :: rest)

theorem listDiffIV_length (xs : List IntIV) :
    (listDiffIV xs).length = xs.length - 1 := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    simp only [listDiffIV, List.length_cons]
    have ih := listDiffIV_length (b :: rest)
    simp only [List.length_cons] at ih
    omega

theorem listDiffIV_getElem (xs : List IntIV) (k : ℕ) (hk : k + 1 < xs.length) :
    (listDiffIV xs)[k]'(by rw [listDiffIV_length]; omega) =
      IntIV.sub xs[k] xs[k + 1] := by
  match xs, k with
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, k + 1 =>
    simp only [listDiffIV, List.getElem_cons_succ]
    exact listDiffIV_getElem (b :: rest) k (by simpa using hk)

/-- Pure-`ℤ` alternating interval sum `∑ (-1)^k xs[k]`. -/
def altListSumIV : List IntIV → IntIV
  | [] => (0, 0)
  | a :: rest => IntIV.sub a (altListSumIV rest)

theorem altListSumIV_contains (M : ℝ) (g : ℕ → ℝ) (xs : List IntIV)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), IntIV.Contains M xs[k] (g k)) :
    IntIV.Contains M (altListSumIV xs) (∑ k ∈ range xs.length, (-1 : ℝ) ^ k * g k) := by
  induction xs generalizing g with
  | nil =>
    simp [altListSumIV, IntIV.Contains]
  | cons a rest ih =>
    simp only [altListSumIV, List.length_cons]
    have ha : IntIV.Contains M a (g 0) := hxs 0 (by simp)
    have hrest : IntIV.Contains M (altListSumIV rest)
        (∑ k ∈ range rest.length, (-1 : ℝ) ^ k * g (k + 1)) :=
      ih (fun k => g (k + 1)) (fun k hk => hxs (k + 1) (by simpa using hk))
    have hsub := IntIV.sub_contains ha hrest
    have hsum : g 0 - ∑ k ∈ range rest.length, (-1 : ℝ) ^ k * g (k + 1) =
        ∑ k ∈ range (rest.length + 1), (-1 : ℝ) ^ k * g k := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, pow_succ', neg_mul, Finset.sum_neg_distrib,
        sub_eq_add_neg, add_comm]
    rwa [hsum] at hsub

/-- Pure-`ℤ` iterative Euler-acceleration interval evaluator (ZERO `gcd`, ZERO division).
Accumulates scaled integer intervals `∑_{j < r} 2^{r - 1 - j} * Δ^j f(0)`. -/
def eulerIterIV : ℕ → ℤ → ℤ → List IntIV → IntIV × List IntIV
  | 0, accLo, accHi, xs => ((accLo, accHi), xs)
  | r + 1, accLo, accHi, xs =>
      let h0 := xs.headD (0, 0)
      let w : ℤ := (2 ^ r : ℕ)
      eulerIterIV r (accLo + h0.1 * w) (accHi + h0.2 * w) (listDiffIV xs)

theorem eulerIterIV_spec (M : ℝ) (_hM : 0 < M) (r : ℕ) (f : ℕ → ℝ) (N : ℕ) (s : ℕ)
    (accLo accHi : ℤ) (xs : List IntIV) (hlen : xs.length = N + r)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), IntIV.Contains M xs[k] (fwdDiff s f k)) :
    let res := eulerIterIV r accLo accHi xs
    ((res.1.1 : ℝ) - (accLo : ℝ)) / M ≤
      ∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff (s + j) f 0 ∧
    ∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff (s + j) f 0 ≤
      ((res.1.2 : ℝ) - (accHi : ℝ)) / M ∧
    res.2.length = N ∧
    ∀ (k : ℕ) (hk : k < res.2.length), IntIV.Contains M res.2[k] (fwdDiff (s + r) f k) := by
  induction r generalizing s accLo accHi xs with
  | zero =>
    simp only [eulerIterIV, range_zero, sum_empty, sub_self, zero_div, le_refl, true_and,
      Nat.add_zero] at hlen ⊢
    exact ⟨hlen, hxs⟩
  | succ r ih =>
    dsimp only [eulerIterIV]
    have hpos_len : 0 < xs.length := by omega
    have hhead : xs.headD (0, 0) = xs[0] := by
      cases xs with
      | nil => simp at hpos_len
      | cons a rest => rfl
    rw [hhead]
    have h0 := hxs 0 hpos_len
    have hdiff_len : (listDiffIV xs).length = N + r := by
      rw [listDiffIV_length]; omega
    have hdiff_xs : ∀ (k : ℕ) (hk : k < (listDiffIV xs).length),
        IntIV.Contains M (listDiffIV xs)[k] (fwdDiff (s + 1) f k) := by
      intro k hk
      have hk1 : k + 1 < xs.length := by omega
      have hget := listDiffIV_getElem xs k hk1
      rw [hget]
      exact IntIV.sub_contains (hxs k (by omega)) (hxs (k + 1) hk1)
    set wZ : ℤ := ((2 ^ r : ℕ) : ℤ)
    set res' := eulerIterIV r (accLo + xs[0].1 * wZ) (accHi + xs[0].2 * wZ) (listDiffIV xs)
    have hih := ih (s + 1) (accLo + xs[0].1 * wZ) (accHi + xs[0].2 * wZ)
      (listDiffIV xs) hdiff_len hdiff_xs
    have hsum_split : ∑ j ∈ range (r + 1), ((2 ^ (r + 1 - 1 - j) : ℕ) : ℝ) * fwdDiff (s + j) f 0 =
        ((2 ^ r : ℕ) : ℝ) * fwdDiff s f 0 +
        ∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff (s + 1 + j) f 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : r - (j + 1) = r - 1 - j := by omega
      have h2 : s + (j + 1) = s + 1 + j := by omega
      rw [h1, h2]
    have h2r_nonneg : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by positivity
    have h0lo : ((xs[0].1 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M ≤ ((2 ^ r : ℕ) : ℝ) * fwdDiff s f 0 := by
      have hm := mul_le_mul_of_nonneg_left h0.1 h2r_nonneg
      have hring : ((xs[0].1 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M = ((2 ^ r : ℕ) : ℝ) * ((xs[0].1 : ℝ) / M) := by ring
      rwa [hring]
    have h0hi : ((2 ^ r : ℕ) : ℝ) * fwdDiff s f 0 ≤ ((xs[0].2 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M := by
      have hm := mul_le_mul_of_nonneg_left h0.2 h2r_nonneg
      have hring : ((xs[0].2 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M = ((2 ^ r : ℕ) : ℝ) * ((xs[0].2 : ℝ) / M) := by ring
      rwa [hring]
    change ((res'.1.1 : ℝ) - (accLo : ℝ)) / M ≤ _ ∧ _ ≤ ((res'.1.2 : ℝ) - (accHi : ℝ)) / M ∧
      res'.2.length = N ∧ ∀ (k : ℕ) (hk : k < res'.2.length), IntIV.Contains M res'.2[k] (fwdDiff (s + (r + 1)) f k)
    refine ⟨?_, ?_, hih.2.2.1, ?_⟩
    · rw [hsum_split]
      have h1 : ((res'.1.1 : ℝ) - ((accLo + xs[0].1 * wZ : ℤ) : ℝ)) / M ≤
          ∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff (s + 1 + j) f 0 := hih.1
      have hcast : ((accLo + xs[0].1 * wZ : ℤ) : ℝ) =
          (accLo : ℝ) + (xs[0].1 : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
        simp only [wZ, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [hcast] at h1
      have hsplit_div : ((res'.1.1 : ℝ) - (accLo : ℝ)) / M =
          ((res'.1.1 : ℝ) - ((accLo : ℝ) + (xs[0].1 : ℝ) * ((2 ^ r : ℕ) : ℝ))) / M +
          ((xs[0].1 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M := by ring
      linarith
    · rw [hsum_split]
      have h2 : ∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff (s + 1 + j) f 0 ≤
          ((res'.1.2 : ℝ) - ((accHi + xs[0].2 * wZ : ℤ) : ℝ)) / M := hih.2.1
      have hcast : ((accHi + xs[0].2 * wZ : ℤ) : ℝ) =
          (accHi : ℝ) + (xs[0].2 : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
        simp only [wZ, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [hcast] at h2
      have hsplit_div : ((res'.1.2 : ℝ) - (accHi : ℝ)) / M =
          ((res'.1.2 : ℝ) - ((accHi : ℝ) + (xs[0].2 : ℝ) * ((2 ^ r : ℕ) : ℝ))) / M +
          ((xs[0].2 : ℝ) * ((2 ^ r : ℕ) : ℝ)) / M := by ring
      linarith
    · intro k hk
      have heq : s + 1 + r = s + (r + 1) := by omega
      simpa [heq] using hih.2.2.2 k hk

/-- Complete pure-`ℤ` Euler-acceleration lower/upper integer bounds (denominator `2^r * M`). -/
def eulerBoundsIV (r m : ℕ) (initIV : ℕ → IntIV) : ℤ × ℤ :=
  let ((pLo, pHi), tail) := eulerIterIV r 0 0 ((List.range (2 * m + 1 + r)).map initIV)
  (pLo + (altListSumIV (tail.take (2 * m))).1, pHi + (altListSumIV tail).2)

theorem eulerBoundsIV_sound (M : ℝ) (hM : 0 < M) (r m : ℕ)
    (f : ℕ → ℝ) (initIV : ℕ → IntIV)
    (hinit : ∀ k, IntIV.Contains M (initIV k) (f k))
    (hf : Summable f) (hcm : CompletelyMonotone f) :
    ((eulerBoundsIV r m initIV).1 : ℝ) / ((2 ^ r : ℝ) * M) ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * f k ∧
    ∑' k : ℕ, (-1 : ℝ) ^ k * f k ≤ ((eulerBoundsIV r m initIV).2 : ℝ) / ((2 ^ r : ℝ) * M) := by
  let xs := (List.range (2 * m + 1 + r)).map initIV
  have hlen : xs.length = (2 * m + 1) + r := by simp [xs]
  have hxs : ∀ (k : ℕ) (hk : k < xs.length), IntIV.Contains M xs[k] (fwdDiff 0 f k) := by
    intro k hk
    have hk' : k < 2 * m + 1 + r := by simpa [xs] using hk
    simpa [xs, fwdDiff_zero] using hinit k
  have hspec := eulerIterIV_spec M hM r f (2 * m + 1) 0 0 0 xs hlen hxs
  simp only [Nat.zero_add, Int.cast_zero, sub_zero] at hspec
  set res := eulerIterIV r 0 0 xs
  have hpref_eq : (∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff j f 0) / (2 ^ r : ℝ) =
      ∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < r := mem_range.mp hj
    have hexp : (2 : ℝ) ^ r = ((2 ^ (r - 1 - j) : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by
      push_cast
      rw [← pow_add]
      congr 1; omega
    rw [hexp, mul_div_mul_left _ _ (by positivity)]
  have htail_hi := altListSumIV_contains M (fwdDiff r f) res.2 hspec.2.2.2
  rw [hspec.2.2.1] at htail_hi
  have htake_len : (res.2.take (2 * m)).length = 2 * m := by
    rw [List.length_take, hspec.2.2.1]; omega
  have htail_lo := altListSumIV_contains M (fwdDiff r f) (res.2.take (2 * m)) (fun k hk => by
    have hk' : k < res.2.length := by rw [hspec.2.2.1]; omega
    simpa [List.getElem_take] using hspec.2.2.2 k hk')
  rw [htake_len] at htail_lo
  have hbounds := euler_accel_bounds r m hf hcm
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  unfold eulerBoundsIV
  dsimp only [res] at hspec htail_lo htail_hi ⊢
  constructor
  · have hstep1 : ((res.1.1 : ℝ) / M + ((altListSumIV (res.2.take (2 * m))).1 : ℝ) / M) / (2 ^ r : ℝ) ≤
        (∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1)) +
        (1 / 2 ^ r) * ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * fwdDiff r f k := by
      rw [add_div, ← hpref_eq]
      have h1 : (res.1.1 : ℝ) / M / (2 ^ r : ℝ) ≤
          (∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff j f 0) / (2 ^ r : ℝ) :=
        div_le_div_of_nonneg_right hspec.1 (le_of_lt h2r_pos)
      have h2 : ((altListSumIV (res.2.take (2 * m))).1 : ℝ) / M / (2 ^ r : ℝ) ≤
          (1 / 2 ^ r) * ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * fwdDiff r f k := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right htail_lo.1 (le_of_lt h2r_pos)
      linarith
    have hcast : (((res.1.1 + (altListSumIV (res.2.take (2 * m))).1 : ℤ) : ℝ)) / ((2 ^ r : ℝ) * M) =
        ((res.1.1 : ℝ) / M + ((altListSumIV (res.2.take (2 * m))).1 : ℝ) / M) / (2 ^ r : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact hstep1.trans hbounds.1
  · have hstep2 : (∑ j ∈ range r, fwdDiff j f 0 / 2 ^ (j + 1)) +
        (1 / 2 ^ r) * ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * fwdDiff r f k ≤
        ((res.1.2 : ℝ) / M + ((altListSumIV res.2).2 : ℝ) / M) / (2 ^ r : ℝ) := by
      rw [add_div, ← hpref_eq]
      have h1 : (∑ j ∈ range r, ((2 ^ (r - 1 - j) : ℕ) : ℝ) * fwdDiff j f 0) / (2 ^ r : ℝ) ≤
          (res.1.2 : ℝ) / M / (2 ^ r : ℝ) :=
        div_le_div_of_nonneg_right hspec.2.1 (le_of_lt h2r_pos)
      have h2 : (1 / 2 ^ r) * ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * fwdDiff r f k ≤
          ((altListSumIV res.2).2 : ℝ) / M / (2 ^ r : ℝ) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right htail_hi.2 (le_of_lt h2r_pos)
      linarith
    have hcast : (((res.1.2 + (altListSumIV res.2).2 : ℤ) : ℝ)) / ((2 ^ r : ℝ) * M) =
        ((res.1.2 : ℝ) / M + ((altListSumIV res.2).2 : ℝ) / M) / (2 ^ r : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact hbounds.2.trans hstep2

/-- Elementary floor/ceil integer-interval containment for `1 / (d : ℝ)` (`d > 0`). -/
theorem intIV_inv_nat_contains (M d : ℕ) (hM : 0 < M) (hd : 0 < d) :
    IntIV.Contains (M : ℝ) ((M / d : ℕ), (M / d + 1 : ℕ)) (1 / (d : ℝ)) := by
  unfold IntIV.Contains
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · dsimp only
    rw [div_le_div_iff₀ hMR hdR, one_mul, Int.cast_natCast]
    have h1 : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    exact_mod_cast h1
  · dsimp only
    rw [div_le_div_iff₀ hdR hMR, one_mul, Int.cast_natCast]
    have h2 : M < (M / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := M) hd
      linarith
    exact_mod_cast (le_of_lt h2)

/-! ### 4. Certified Transcendental Constants (`G`, `v₈`, `v₃`, `π`, `exp(G/π)`) -/

/-- **Catalan's constant** `G = ∑_{k=0}^∞ (-1)^k / (2k + 1)^2`. -/
noncomputable def catalanG : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (((2 : ℕ) : ℝ) * (k : ℝ) + 1) ^ 2)

theorem catalanG_eq_div :
    catalanG = ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 := by
  unfold catalanG
  congr 1; funext k; push_cast; ring

/-- Volume of the regular ideal octahedron `v₈ = 4G`. -/
noncomputable def v8 : ℝ := 4 * catalanG

/-- **Volume of the regular ideal tetrahedron**
`v₃ = Cl₂(π/3) = (√3 / 2) ∑_{k=0}^∞ (-1)^k (1/(3k+1)^2 + 1/(3k+2)^2)`. -/
noncomputable def v3 : ℝ :=
  (Real.sqrt 3 / ((2 : ℕ) : ℝ)) *
    ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + ((2 : ℕ) : ℝ)) ^ 2)

theorem summable_inv_linear_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun k : ℕ => 1 / (a * (k : ℝ) + b) ^ 2) := by
  have hbase : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by omega)
    have hshift := h.comp_injective Nat.succ_injective
    refine hshift.congr fun k => ?_
    simp
  let c : ℝ := max (1 / a ^ 2) (1 / b ^ 2)
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hbase.mul_left c)
  intro k
  have h1 : 0 < a * (k : ℝ) + b := by positivity
  have h2 : 0 < (k : ℝ) + 1 := by positivity
  have hmin : min a b * ((k : ℝ) + 1) ≤ a * (k : ℝ) + b := by
    nlinarith [min_le_left a b, min_le_right a b, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hmpos : 0 < min a b := lt_min ha hb
  have hsq : (min a b) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ (a * (k : ℝ) + b) ^ 2 := by
    have h0 : 0 ≤ min a b * ((k : ℝ) + 1) := by positivity
    nlinarith [sq_nonneg (a * (k : ℝ) + b - min a b * ((k : ℝ) + 1))]
  have hinv : 1 / (a * (k : ℝ) + b) ^ 2 ≤ (1 / (min a b) ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hcle : 1 / (min a b) ^ 2 ≤ c := by
    rcases min_choice a b with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact hinv.trans (mul_le_mul_of_nonneg_right hcle (by positivity))

def catalanInitIV (k : ℕ) : IntIV :=
  let d := (2 * k + 1) ^ 2
  ((10000000000000 / d : ℕ), (10000000000000 / d + 1 : ℕ))

def v3InitIV (k : ℕ) : IntIV :=
  let d1 := (3 * k + 1) ^ 2
  let d2 := (3 * k + 2) ^ 2
  ((10000000000000 / d1 + 10000000000000 / d2 : ℕ),
   (10000000000000 / d1 + 10000000000000 / d2 + 2 : ℕ))

private theorem catalan_iv_lo_check :
    (45798279707 : ℤ) * (64 * 10000000000000) <
      (eulerBoundsIV 6 12 catalanInitIV).1 * 50000000000 := by
  decide

private theorem catalan_iv_hi_check :
    (eulerBoundsIV 6 12 catalanInitIV).2 * 100000000000 <
      (91596559421 : ℤ) * (64 * 10000000000000) := by
  decide

/-- **10-digit pure-kernel enclosure of Catalan's constant `G`**:
`0.91596559414 < G < 0.91596559421`. -/
theorem catalanG_bounds :
    (45798279707 : ℝ) / 50000000000 < catalanG ∧
    catalanG < (91596559421 : ℝ) / 100000000000 := by
  have hinit : ∀ k, IntIV.Contains (10000000000000 : ℝ) (catalanInitIV k) (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have h := intIV_inv_nat_contains 10000000000000 ((2 * k + 1) ^ 2) (by omega) (by positivity)
    simpa [catalanInitIV] using h
  have hb := eulerBoundsIV_sound 10000000000000 (by norm_num) 6 12
    (fun k => 1 / (2 * (k : ℝ) + 1) ^ 2) catalanInitIV hinit
    (summable_inv_linear_sq 2 1 (by norm_num) (by norm_num))
    (completelyMonotone_inv_sq 2 1 (by norm_num) (by norm_num))
  have hloR : (45798279707 : ℝ) * (64 * 10000000000000) <
      ((eulerBoundsIV 6 12 catalanInitIV).1 : ℝ) * 50000000000 := by
    exact_mod_cast catalan_iv_lo_check
  have hhiR : ((eulerBoundsIV 6 12 catalanInitIV).2 : ℝ) * 100000000000 <
      (91596559421 : ℝ) * (64 * 10000000000000) := by
    exact_mod_cast catalan_iv_hi_check
  unfold catalanG
  simp only [Nat.cast_ofNat]
  have hden : (2 : ℝ) ^ 6 * 10000000000000 = 64 * 10000000000000 := by norm_num
  rw [hden] at hb
  constructor
  · have hq : (45798279707 : ℝ) / 50000000000 <
        ((eulerBoundsIV 6 12 catalanInitIV).1 : ℝ) / (64 * 10000000000000) := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    exact lt_of_lt_of_le hq hb.1
  · have hq : ((eulerBoundsIV 6 12 catalanInitIV).2 : ℝ) / (64 * 10000000000000) <
        (91596559421 : ℝ) / 100000000000 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    exact lt_of_le_of_lt hb.2 hq

theorem catalanG_pos : 0 < catalanG := by
  linarith [catalanG_bounds.1]

theorem v8_bounds :
    (45798279707 : ℝ) / 12500000000 < v8 ∧ v8 < (91596559421 : ℝ) / 25000000000 := by
  unfold v8
  have ⟨h1, h2⟩ := catalanG_bounds
  constructor <;> linarith

private theorem v3_iv_lo_check :
    (1171953618 : ℤ) * (64 * 10000000000000) <
      (eulerBoundsIV 6 8 v3InitIV).1 * 1000000000 := by
  decide

private theorem v3_iv_hi_check :
    (eulerBoundsIV 6 8 v3InitIV).2 * 1000000000 <
      (1171953620 : ℤ) * (64 * 10000000000000) := by
  decide

theorem sqrt3_bounds :
    (17320508075 : ℝ) / 10000000000 < Real.sqrt 3 ∧
    Real.sqrt 3 < (17320508076 : ℝ) / 10000000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **9-digit pure-kernel enclosure of the regular ideal tetrahedral volume `v₃`**:
`1.014941605 < v₃ < 1.014941607`. -/
theorem v3_bounds :
    (202988321 : ℝ) / 200000000 < v3 ∧ v3 < (1014941607 : ℝ) / 1000000000 := by
  have hinit : ∀ k, IntIV.Contains (10000000000000 : ℝ) (v3InitIV k)
      (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + 2) ^ 2) := by
    intro k
    have h1 := intIV_inv_nat_contains 10000000000000 ((3 * k + 1) ^ 2) (by omega) (by positivity)
    have h2 := intIV_inv_nat_contains 10000000000000 ((3 * k + 2) ^ 2) (by omega) (by positivity)
    unfold IntIV.Contains v3InitIV at *
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hb := eulerBoundsIV_sound 10000000000000 (by norm_num) 6 8
    (fun k => 1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + 2) ^ 2) v3InitIV hinit
    ((summable_inv_linear_sq 3 1 (by norm_num) (by norm_num)).add
      (summable_inv_linear_sq 3 2 (by norm_num) (by norm_num)))
    ((completelyMonotone_inv_sq 3 1 (by norm_num) (by norm_num)).add
      (completelyMonotone_inv_sq 3 2 (by norm_num) (by norm_num)))
  have hden : (2 : ℝ) ^ 6 * 10000000000000 = 64 * 10000000000000 := by norm_num
  rw [hden] at hb
  have hloR : (1171953618 : ℝ) * (64 * 10000000000000) <
      ((eulerBoundsIV 6 8 v3InitIV).1 : ℝ) * 1000000000 := by
    exact_mod_cast v3_iv_lo_check
  have hhiR : ((eulerBoundsIV 6 8 v3InitIV).2 : ℝ) * 1000000000 <
      (1171953620 : ℝ) * (64 * 10000000000000) := by
    exact_mod_cast v3_iv_hi_check
  have hslo : (1171953618 : ℝ) / 1000000000 <
      ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + 2) ^ 2) := by
    have hq : (1171953618 : ℝ) / 1000000000 <
        ((eulerBoundsIV 6 8 v3InitIV).1 : ℝ) / (64 * 10000000000000) := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    exact lt_of_lt_of_le hq hb.1
  have hshi : ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + 2) ^ 2) <
      (1171953620 : ℝ) / 1000000000 := by
    have hq : ((eulerBoundsIV 6 8 v3InitIV).2 : ℝ) / (64 * 10000000000000) <
        (1171953620 : ℝ) / 1000000000 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    exact lt_of_le_of_lt hb.2 hq
  have ⟨hrlo, hrhi⟩ := sqrt3_bounds
  unfold v3
  simp only [Nat.cast_ofNat]
  constructor <;> nlinarith

/-! ### 5. Transparent `QPair` Taylor Evaluator for `exp(x)` and `exp(G / π)` -/

/-- Recursive `QPair` power `x ^ m`. -/
def QPair.pow (x : QPair) : ℕ → QPair
  | 0 => ⟨1, 1⟩
  | m + 1 => (x.pow m).mul x

theorem QPair.pow_den_pos {x : QPair} (hx : 0 < x.den) (m : ℕ) :
    0 < (x.pow m).den := by
  induction m with
  | zero => simp [QPair.pow]
  | succ m ih => exact QPair.mul_den_pos ih hx

theorem QPair.pow_toReal {x : QPair} (hx : 0 < x.den) (m : ℕ) :
    (x.pow m).toReal = x.toReal ^ m := by
  induction m with
  | zero => simp [QPair.pow, QPair.toReal]
  | succ m ih =>
    simp only [QPair.pow, pow_succ]
    rw [QPair.mul_toReal (QPair.pow_den_pos hx m) hx, ih]

/-- Pure-kernel transparent `QPair` Taylor lower sum `∑_{m < n} x^m / m!`. -/
def expTaylorLoQP : ℕ → QPair → QPair
  | 0, _ => ⟨0, 1⟩
  | n + 1, x => (expTaylorLoQP n x).add ((x.pow n).divNat n.factorial)

/-- Pure-kernel transparent `QPair` Taylor upper bound matching `Real.exp_bound'`. -/
def expTaylorHiQP (n : ℕ) (x : QPair) : QPair :=
  (expTaylorLoQP n x).add (((x.pow n).mul ⟨n + 1, 1⟩).divNat (n.factorial * n))

theorem expTaylorLoQP_den_pos (n : ℕ) {x : QPair} (hx : 0 < x.den) :
    0 < (expTaylorLoQP n x).den := by
  induction n with
  | zero => simp [expTaylorLoQP]
  | succ n ih =>
    exact QPair.add_den_pos ih (QPair.divNat_den_pos (QPair.pow_den_pos hx n) (Nat.factorial_pos n))

theorem expTaylorLoQP_toReal (n : ℕ) {x : QPair} (hx : 0 < x.den) :
    (expTaylorLoQP n x).toReal = ∑ m ∈ range n, x.toReal ^ m / (m.factorial : ℝ) := by
  induction n with
  | zero => simp [expTaylorLoQP, QPair.toReal]
  | succ n ih =>
    simp only [expTaylorLoQP, Finset.sum_range_succ]
    rw [QPair.add_toReal (expTaylorLoQP_den_pos n hx)
      (QPair.divNat_den_pos (QPair.pow_den_pos hx n) (Nat.factorial_pos n)),
      ih, QPair.divNat_toReal (QPair.pow_den_pos hx n) (Nat.factorial_pos n),
      QPair.pow_toReal hx n]

theorem expTaylorHiQP_den_pos {n : ℕ} (hn : 0 < n) {x : QPair} (hx : 0 < x.den) :
    0 < (expTaylorHiQP n x).den :=
  QPair.add_den_pos (expTaylorLoQP_den_pos n hx)
    (QPair.divNat_den_pos (QPair.mul_den_pos (QPair.pow_den_pos hx n) Nat.zero_lt_one)
      (Nat.mul_pos (Nat.factorial_pos n) hn))

theorem expTaylorLoQP_le_exp {x : QPair} (hx : 0 < x.den) (hx0 : 0 ≤ x.toReal) (n : ℕ) :
    (expTaylorLoQP n x).toReal ≤ Real.exp x.toReal := by
  rw [expTaylorLoQP_toReal n hx]
  exact Real.sum_le_exp_of_nonneg hx0 n

theorem exp_le_expTaylorHiQP {x : QPair} (hx : 0 < x.den) (hx0 : 0 ≤ x.toReal)
    (hx1 : x.toReal ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x.toReal ≤ (expTaylorHiQP n x).toReal := by
  unfold expTaylorHiQP
  have h1 := Real.exp_bound' hx0 hx1 hn
  rw [QPair.add_toReal (expTaylorLoQP_den_pos n hx)
      (QPair.divNat_den_pos (QPair.mul_den_pos (QPair.pow_den_pos hx n) Nat.zero_lt_one)
        (Nat.mul_pos (Nat.factorial_pos n) hn)),
    expTaylorLoQP_toReal n hx,
    QPair.divNat_toReal (QPair.mul_den_pos (QPair.pow_den_pos hx n) Nat.zero_lt_one)
      (Nat.mul_pos (Nat.factorial_pos n) hn),
    QPair.mul_toReal (QPair.pow_den_pos hx n) Nat.zero_lt_one,
    QPair.pow_toReal hx n]
  simpa [QPair.toReal] using h1

/-- Tight rational bracket for `G / π`. -/
theorem catalanG_div_pi_bounds :
    (29156090400 : ℝ) / 100000000000 < catalanG / Real.pi ∧
    catalanG / Real.pi < (29156090417 : ℝ) / 100000000000 := by
  have ⟨hGlo, hGhi⟩ := catalanG_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hpi_pos : 0 < Real.pi := by linarith
  constructor
  · rw [lt_div_iff₀ hpi_pos]; nlinarith
  · rw [div_lt_iff₀ hpi_pos]; nlinarith

private theorem expGpi_taylor_lo_qp :
    QPair.ltBool ⟨13385151519, 10000000000⟩
      (expTaylorLoQP 12 ⟨29156090400, 100000000000⟩) = true := by
  decide

private theorem expGpi_taylor_hi_qp :
    QPair.ltBool (expTaylorHiQP 12 ⟨29156090417, 100000000000⟩)
      ⟨6692575761, 5000000000⟩ = true := by
  decide

/-- **10-digit pure-kernel enclosure of `exp(G / π)`**:
`1.3385151519 < exp(G / π) < 1.3385151522`. -/
theorem exp_catalanG_div_pi_bounds :
    (13385151519 : ℝ) / 10000000000 < Real.exp (catalanG / Real.pi) ∧
    Real.exp (catalanG / Real.pi) < (6692575761 : ℝ) / 5000000000 := by
  have ⟨hxlo, hxhi⟩ := catalanG_div_pi_bounds
  constructor
  · have h1 := QPair.lt_of_ltBool (by decide)
      (expTaylorLoQP_den_pos 12 (x := ⟨29156090400, 100000000000⟩) (by decide)) expGpi_taylor_lo_qp
    have h2 := expTaylorLoQP_le_exp (x := ⟨29156090400, 100000000000⟩)
      (by decide) (by unfold QPair.toReal; norm_num) 12
    have h3 : Real.exp ((⟨29156090400, 100000000000⟩ : QPair).toReal) <
        Real.exp (catalanG / Real.pi) :=
      Real.exp_lt_exp.mpr (by unfold QPair.toReal; norm_num at hxlo ⊢; exact hxlo)
    have h1' : (13385151519 : ℝ) / 10000000000 <
        (expTaylorLoQP 12 ⟨29156090400, 100000000000⟩).toReal := by
      simpa [QPair.toReal] using h1
    linarith
  · have h1 := QPair.lt_of_ltBool
      (expTaylorHiQP_den_pos (n := 12) (by omega) (x := ⟨29156090417, 100000000000⟩) (by decide))
      (by decide) expGpi_taylor_hi_qp
    have h2 := exp_le_expTaylorHiQP (x := ⟨29156090417, 100000000000⟩)
      (by decide) (by unfold QPair.toReal; norm_num) (by unfold QPair.toReal; norm_num) (n := 12) (by omega)
    have h3 : Real.exp (catalanG / Real.pi) <
        Real.exp ((⟨29156090417, 100000000000⟩ : QPair).toReal) :=
      Real.exp_lt_exp.mpr (by unfold QPair.toReal; norm_num at hxhi ⊢; exact hxhi)
    have h1' : (expTaylorHiQP 12 ⟨29156090417, 100000000000⟩).toReal <
        (6692575761 : ℝ) / 5000000000 := by
      simpa [QPair.toReal] using h1
    linarith

/-! ### 6. Lobachevsky Orthoscheme Maximization and Main Lemma 1 (`lem:nerve-bound`) -/

/-- **Orthoscheme edge-angle maximization (Atkinson 2009 / ABEV 2023)**: For any function `Λ`
whose derivative on `(0, π/2)` is `-log(2 sin u)` (Lobachevsky's function) with `2 Λ(π/4) = G`,
every edge angle `θ ∈ (0, π/2)` satisfies `Λ(θ) + Λ(π/2 - θ) ≤ G`. -/
theorem orthoscheme_sum_le_catalan (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), Λ θ + Λ (Real.pi / 2 - θ) ≤ catalanG := by
  let g : ℝ → ℝ := fun θ => Λ θ + Λ (Real.pi / 2 - θ)
  have hg_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt g (-Real.log (2 * Real.sin θ) + Real.log (2 * Real.cos θ)) θ := by
    intro θ hθ
    have hθ' : Real.pi / 2 - θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h1 := hderiv θ hθ
    have h2 := (hderiv (Real.pi / 2 - θ) hθ').comp θ
      ((hasDerivAt_const θ (Real.pi / 2)).sub (hasDerivAt_id θ))
    have hsin : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
    rw [hsin] at h2
    have h12 := h1.add h2
    have hval : -Real.log (2 * Real.sin θ) + -Real.log (2 * Real.cos θ) * (0 - 1) =
        -Real.log (2 * Real.sin θ) + Real.log (2 * Real.cos θ) := by ring
    rw [hval] at h12
    exact h12
  have hg_mono : MonotoneOn g (Set.Ioc (0 : ℝ) (Real.pi / 4)) := by
    have hsub : Set.Ioc (0 : ℝ) (Real.pi / 4) ⊆ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      intro x hx; exact ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hdiff : DifferentiableOn ℝ g (Set.Ioc (0 : ℝ) (Real.pi / 4)) := fun x hx =>
      (hg_deriv x (hsub hx)).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 4)) hdiff.continuousOn
      (hdiff.mono interior_subset) fun x hx => ?_
    have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := by rwa [interior_Ioc] at hx
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hx'.1, by linarith [hx'.2, Real.pi_pos]⟩
    rw [(hg_deriv x hx_oo).deriv]
    have hsin_pos : 0 < 2 * Real.sin x := by
      have := Real.sin_pos_of_pos_of_lt_pi hx_oo.1 (by linarith [hx_oo.2, Real.pi_pos])
      linarith
    have hsin_le_cos : Real.sin x ≤ Real.cos x := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx'.1, Real.pi_pos])
        (by linarith [hx'.1]) (by linarith [hx'.2])
    have hlog : Real.log (2 * Real.sin x) ≤ Real.log (2 * Real.cos x) :=
      Real.log_le_log hsin_pos (by linarith)
    linarith
  have hg_pi4 : g (Real.pi / 4) = catalanG := by
    dsimp [g]
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    rw [hsub, ← two_mul, hpi4]
  intro θ hθ
  change g θ ≤ catalanG
  rw [← hg_pi4]
  by_cases hle : θ ≤ Real.pi / 4
  · exact hg_mono ⟨hθ.1, hle⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hle
  · have hsym : g θ = g (Real.pi / 2 - θ) := by
      dsimp [g]
      have : Real.pi / 2 - (Real.pi / 2 - θ) = θ := by ring
      rw [this, add_comm]
    rw [hsym]
    exact hg_mono ⟨by linarith [hθ.2], by linarith⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)

/-- Natural-number arithmetic identity matching the hemisphere–hemisphere edge count
(externally interpreted on a `4`-valent right-angled ideal polyhedron `P` with `V = 3t` ideal
vertices and `6t` edges when an edge of nerve degree sum `d₁ + d₂` is placed at `∞`):
`6t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6t - 2 - (d₁ + d₂)`. -/
theorem hemisphere_edge_count (t d₁ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    6 * t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6 * t - 2 - (d₁ + d₂) := by
  omega

/-- Exact algebraic equivalence with Lemma 3.2 of Alexandrov–Bogachev–Egorov–Vesnin (2023):
with `V = 3t` and `m = (d₁ - 3) + (d₂ - 3)` quasi-adjacent vertices,
`(V - 4 - m / 2) * (v₈ / 2) = (6t - 2 - (d₁ + d₂)) * G`. -/
theorem abev_lemma32_equiv (t d₁ d₂ : ℕ) :
    ((3 * (t : ℝ) - 4 - (((d₁ : ℝ) - 3) + ((d₂ : ℝ) - 3)) / 2) * (v8 / 2)) =
    ((6 * (t : ℝ) - 2 - ((d₁ : ℝ) + (d₂ : ℝ))) * catalanG) := by
  unfold v8
  ring

/-- **Atomic external geometric hypothesis** for Lemma 3 (`lem:nerve-bound`), combining the
published hyperbolic-geometry inputs not in Mathlib and the external geometric interpretation of
the combinatorial incidence set `hemisphereEdges σ diag vStar`:
1. Thurston hyperbolic Dehn filling + Agol–D. Thurston / FKP (2019, Thm. 4.3 & §3.1.2; Lackenby
   2004 appendix) decomposition of the fully augmented link complement into two copies of a
   right-angled ideal polyhedron `P(σ, diag)` (`vol < 2 * volP`), together with the external
   identification of its non-vertical edges with the combinatorial incidence set
   `hemisphereEdges σ diag vStar` (Lean does not construct the geometric polyhedron);
2. Milnor–Atkinson orthoscheme decomposition of `P(σ, diag)` coned from ideal vertex `vStar` at `∞`:
   `volP ≤ ∑ p ∈ hemisphereEdges σ diag vStar, (Λ (θ p) + Λ (π / 2 - θ p))`.
Zero edge-count arithmetic appears anywhere in this hypothesis; the combinatorial cardinality
`(hemisphereEdges σ diag vStar).card = 6t - 2 - (deg u + deg v)` is proved in pure-kernel Lean 4
(`hemisphereEdges_card`). -/
structure NervePolyhedronHyp {t : ℕ} (vol : ℝ) (σ : Equiv.Perm (Dart t))
    (diag : Fin t → Bool) (vStar : NerveEdgeId t) (Λ : ℝ → ℝ) : Prop where
  exists_polyhedron :
    ∃ (volP : ℝ) (θ : PolyEdge t → ℝ),
      vol < 2 * volP ∧
      (∀ p ∈ hemisphereEdges σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
      volP ≤ ∑ p ∈ hemisphereEdges σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p))

/-- Determinant threshold `B_t(D) = ⌊exp((6t - 2 - D) G / π)⌋`. -/
noncomputable def nerveThreshold (t D : ℕ) : ℕ :=
  Nat.floor (Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi))

/-- Exact shift identity `B_{t+1}(D + 6) = B_t(D)` (in particular `B_8(D + 6) = B_7(D)`). -/
theorem nerveThreshold_shift (t D : ℕ) :
    nerveThreshold (t + 1) (D + 6) = nerveThreshold t D := by
  unfold nerveThreshold
  have h : 6 * (t + 1) - 2 - (D + 6) = 6 * t - 2 - D := by omega
  rw [h]

/-- **Main Lemma 3 (`lem:nerve-bound`)**: For any nonseparable planar map `σ` on `t ≥ 2` edges,
diagonal choice `diag`, and nerve edge `vStar` with endpoint degree sum `D = deg u + deg v`, from
the atomic hyperbolic-geometry hypothesis `NervePolyhedronHyp` and Lobachevsky's derivative
`Λ'(u) = -log(2 sin u)` with `2 Λ(π/4) = G`, proves in pure-kernel Lean 4:
1. `(hemisphereEdges σ diag vStar).card = 6t - 2 - D`,
2. `vol < 2 * (6t - 2 - D) * G`, and
3. `det > B_t(D) → vol < 2π log det`. -/
theorem lem_nerve_bound {t : ℕ} (ht : 2 ≤ t) (vol : ℝ) (σ : Equiv.Perm (Dart t))
    (hσ : PlanarNonsep σ) (diag : Fin t → Bool) (vStar : NerveEdgeId t) (det : ℕ) (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hgeo : NervePolyhedronHyp vol σ diag vStar Λ) :
    let uv := nerveEdgeEndpoints σ diag vStar
    let D := nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2
    (hemisphereEdges σ diag vStar).card = 6 * t - 2 - D ∧
    vol < 2 * ((6 * t - 2 - D : ℕ) : ℝ) * catalanG ∧
    (nerveThreshold t D < det → vol < 2 * Real.pi * Real.log (det : ℝ)) := by
  dsimp only
  set uv := nerveEdgeEndpoints σ diag vStar
  set D := nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2
  have hcard : (hemisphereEdges σ diag vStar).card = 6 * t - 2 - D :=
    hemisphereEdges_card ht σ hσ diag vStar
  rcases hgeo.exists_polyhedron with ⟨volP, θ, hdehn, hangles, hortho⟩
  have hvolP : volP ≤ ((6 * t - 2 - D : ℕ) : ℝ) * catalanG := by
    calc
      volP ≤ ∑ p ∈ hemisphereEdges σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)) := hortho
      _ ≤ ∑ _p ∈ hemisphereEdges σ diag vStar, catalanG :=
            Finset.sum_le_sum fun p hp =>
              orthoscheme_sum_le_catalan Λ hderiv hpi4 _ (hangles p hp)
      _ = ((hemisphereEdges σ diag vStar).card : ℝ) * catalanG := by
            simp
      _ = ((6 * t - 2 - D : ℕ) : ℝ) * catalanG := by
            rw [hcard]
  have hvol : vol < 2 * ((6 * t - 2 - D : ℕ) : ℝ) * catalanG := by
    linarith
  refine ⟨hcard, hvol, fun hdet => ?_⟩
  have hfloor : Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi) < (det : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi))
    have hle : (nerveThreshold t D + 1 : ℕ) ≤ det := hdet
    have hcast : ((nerveThreshold t D : ℝ) + 1) ≤ (det : ℝ) := by exact_mod_cast hle
    exact lt_of_lt_of_le hlt hcast
  have hdet_pos : (0 : ℝ) < (det : ℝ) :=
    lt_trans (Real.exp_pos _) hfloor
  have hlog : ((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi < Real.log (det : ℝ) :=
    (Real.lt_log_iff_exp_lt hdet_pos).mpr hfloor
  have h2pi_log : 2 * ((6 * t - 2 - D : ℕ) : ℝ) * catalanG <
      2 * Real.pi * Real.log (det : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlog (show (0 : ℝ) < 2 * Real.pi by positivity)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsimp : 2 * Real.pi * (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi) =
        2 * ((6 * t - 2 - D : ℕ) : ℝ) * catalanG := by
      field_simp [hpi_ne]
    rwa [hsimp] at hmul
  exact lt_trans hvol h2pi_log

/-! ### 7. All 25 Exact Nerve Thresholds `B_t(D)` (`t ∈ {5, 6, 7, 8}`) and Certified Margins -/

/-- Exact integer floor and distance-to-nearest-integer certification for `exp(k * G / π)`
(`k > 0`) from a single cross-multiplied pure-`ℕ` inequality (instant kernel reduction!). -/
theorem nerveExp_floor_and_margin (k B gNum gDen : ℕ) (hk : 0 < k) (hgDen : 0 < gDen)
    (hlo : (B * gDen + gNum) * 10000000000 ^ k ≤ gDen * 13385151519 ^ k)
    (hhi : gDen * 6692575761 ^ k ≤ ((B + 1) * gDen - gNum) * 5000000000 ^ k)
    (hsub : gNum ≤ (B + 1) * gDen) :
    Nat.floor (Real.exp ((k : ℝ) * catalanG / Real.pi)) = B ∧
    (gNum : ℝ) / (gDen : ℝ) < Real.exp ((k : ℝ) * catalanG / Real.pi) - (B : ℝ) ∧
    (gNum : ℝ) / (gDen : ℝ) < ((B + 1 : ℕ) : ℝ) - Real.exp ((k : ℝ) * catalanG / Real.pi) := by
  have hexp_pow : Real.exp ((k : ℝ) * catalanG / Real.pi) =
      (Real.exp (catalanG / Real.pi)) ^ k := by
    rw [mul_div_assoc, ← Real.exp_nat_mul]
  have ⟨helo, hehi⟩ := exp_catalanG_div_pi_bounds
  have hsl : ((13385151519 : ℝ) / 10000000000) ^ k < (Real.exp (catalanG / Real.pi)) ^ k :=
    pow_lt_pow_left₀ helo (by positivity) (Nat.ne_of_gt hk)
  have hsh : (Real.exp (catalanG / Real.pi)) ^ k < ((6692575761 : ℝ) / 5000000000) ^ k :=
    pow_lt_pow_left₀ hehi (le_of_lt (Real.exp_pos _)) (Nat.ne_of_gt hk)
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := Nat.cast_pos.mpr hgDen
  have hloR : (B : ℝ) + (gNum : ℝ) / (gDen : ℝ) ≤ ((13385151519 : ℝ) / 10000000000) ^ k := by
    have h1 : ((B * gDen + gNum : ℕ) : ℝ) * (10000000000 : ℝ) ^ k ≤
        (gDen : ℝ) * (13385151519 : ℝ) ^ k := by exact_mod_cast hlo
    rw [div_pow]
    have hmul : ((B : ℝ) + (gNum : ℝ) / (gDen : ℝ)) * ((gDen : ℝ) * (10000000000 : ℝ) ^ k) =
        ((B * gDen + gNum : ℕ) : ℝ) * (10000000000 : ℝ) ^ k := by
      push_cast; field_simp [ne_of_gt hgDenR]
    have hrhs : ((13385151519 : ℝ) ^ k / (10000000000 : ℝ) ^ k) * ((gDen : ℝ) * (10000000000 : ℝ) ^ k) =
        (gDen : ℝ) * (13385151519 : ℝ) ^ k := by
      field_simp
    exact le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < (gDen : ℝ) * (10000000000 : ℝ) ^ k by positivity)
  have hhiR : ((6692575761 : ℝ) / 5000000000) ^ k ≤ ((B + 1 : ℕ) : ℝ) - (gNum : ℝ) / (gDen : ℝ) := by
    have h1 : (gDen : ℝ) * (6692575761 : ℝ) ^ k ≤
        (((B + 1) * gDen - gNum : ℕ) : ℝ) * (5000000000 : ℝ) ^ k := by exact_mod_cast hhi
    rw [Nat.cast_sub hsub] at h1
    rw [div_pow]
    have hlhs : ((6692575761 : ℝ) ^ k / (5000000000 : ℝ) ^ k) * ((gDen : ℝ) * (5000000000 : ℝ) ^ k) =
        (gDen : ℝ) * (6692575761 : ℝ) ^ k := by
      field_simp
    have hrhs : (((B + 1 : ℕ) : ℝ) - (gNum : ℝ) / (gDen : ℝ)) * ((gDen : ℝ) * (5000000000 : ℝ) ^ k) =
        ((((B + 1) * gDen : ℕ) : ℝ) - (gNum : ℝ)) * (5000000000 : ℝ) ^ k := by
      push_cast; field_simp [ne_of_gt hgDenR]
    exact le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < (gDen : ℝ) * (5000000000 : ℝ) ^ k by positivity)
  rw [hexp_pow]
  have hgap_lo : (gNum : ℝ) / (gDen : ℝ) < (Real.exp (catalanG / Real.pi)) ^ k - (B : ℝ) := by
    linarith
  have hgap_hi : (gNum : ℝ) / (gDen : ℝ) < ((B + 1 : ℕ) : ℝ) - (Real.exp (catalanG / Real.pi)) ^ k := by
    linarith
  have hfloor : Nat.floor ((Real.exp (catalanG / Real.pi)) ^ k) = B := by
    rw [Nat.floor_eq_iff (pow_nonneg (le_of_lt (Real.exp_pos _)) k)]
    have hgn : (0 : ℝ) ≤ (gNum : ℝ) / (gDen : ℝ) := by positivity
    push_cast at hgap_hi
    constructor <;> linarith
  exact ⟨hfloor, hgap_lo, hgap_hi⟩

/-- Exact floor-only wrapper for `nerveThreshold t D` when `6t - 2 - D = k > 0`. -/
theorem nerveThreshold_eq_of_cert (t D B gNum gDen : ℕ) (hk : 0 < 6 * t - 2 - D) (hgDen : 0 < gDen)
    (hlo : (B * gDen + gNum) * 10000000000 ^ (6 * t - 2 - D) ≤ gDen * 13385151519 ^ (6 * t - 2 - D))
    (hhi : gDen * 6692575761 ^ (6 * t - 2 - D) ≤ ((B + 1) * gDen - gNum) * 5000000000 ^ (6 * t - 2 - D))
    (hsub : gNum ≤ (B + 1) * gDen) :
    nerveThreshold t D = B ∧
    (gNum : ℝ) / (gDen : ℝ) < Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi) - (B : ℝ) ∧
    (gNum : ℝ) / (gDen : ℝ) < ((B + 1 : ℕ) : ℝ) - Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi) :=
  nerveExp_floor_and_margin (6 * t - 2 - D) B gNum gDen hk hgDen hlo hhi hsub

/-- All 4 exact nerve thresholds for `t = 5` (`D = 9..12`: `254, 190, 142, 106`). -/
theorem nerveThresholds_t5 :
    nerveThreshold 5 9 = 254 ∧
    nerveThreshold 5 10 = 190 ∧
    nerveThreshold 5 11 = 142 ∧
    nerveThreshold 5 12 = 106 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (nerveThreshold_eq_of_cert 5 9 254 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 5 10 190 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 5 11 142 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 5 12 106 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1

/-- All 5 exact nerve thresholds for `t = 6` (`D = 10..14`: `1093, 817, 610, 456, 340`). -/
theorem nerveThresholds_t6 :
    nerveThreshold 6 10 = 1093 ∧
    nerveThreshold 6 11 = 817 ∧
    nerveThreshold 6 12 = 610 ∧
    nerveThreshold 6 13 = 456 ∧
    nerveThreshold 6 14 = 340 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (nerveThreshold_eq_of_cert 6 10 1093 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 6 11 817 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 6 12 610 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 6 13 456 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1
  · exact (nerveThreshold_eq_of_cert 6 14 340 1 10 (by omega) (by omega) (by decide) (by decide) (by omega)).1

/-- All 7 exact nerve thresholds for `t = 7` (`D = 10..16`, Table 1 of the manuscript) together
with the certified integer-distance margin `> 0.1389` across every `D ∈ {10, ..., 16}`. -/
theorem nerveThresholds_t7_and_margin :
    nerveThreshold 7 10 = 6290 ∧
    nerveThreshold 7 11 = 4699 ∧
    nerveThreshold 7 12 = 3511 ∧
    nerveThreshold 7 13 = 2623 ∧
    nerveThreshold 7 14 = 1959 ∧
    nerveThreshold 7 15 = 1464 ∧
    nerveThreshold 7 16 = 1093 ∧
    (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16} : Finset ℕ),
      (1389 : ℝ) / 10000 <
        Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 7 D : ℝ) ∧
      (1389 : ℝ) / 10000 <
        ((nerveThreshold 7 D + 1 : ℕ) : ℝ) - Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi)) := by
  have h10 := nerveThreshold_eq_of_cert 7 10 6290 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h11 := nerveThreshold_eq_of_cert 7 11 4699 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h12 := nerveThreshold_eq_of_cert 7 12 3511 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h13 := nerveThreshold_eq_of_cert 7 13 2623 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h14 := nerveThreshold_eq_of_cert 7 14 1959 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h15 := nerveThreshold_eq_of_cert 7 15 1464 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h16 := nerveThreshold_eq_of_cert 7 16 1093 1389 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  refine ⟨h10.1, h11.1, h12.1, h13.1, h14.1, h15.1, h16.1, ?_⟩
  intro D hD
  simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h10.1]; simpa using h10.2
  · rw [h11.1]; simpa using h11.2
  · rw [h12.1]; simpa using h12.2
  · rw [h13.1]; simpa using h13.2
  · rw [h14.1]; simpa using h14.2
  · rw [h15.1]; simpa using h15.2
  · rw [h16.1]; simpa using h16.2

/-- All 9 exact nerve thresholds for `t = 8` (`D = 10..18`, Table 1 of the manuscript) together
with the certified integer-distance margin `> 0.0809` across every `D ∈ {10, ..., 18}`. -/
theorem nerveThresholds_t8_and_margin :
    nerveThreshold 8 10 = 36177 ∧
    nerveThreshold 8 11 = 27028 ∧
    nerveThreshold 8 12 = 20192 ∧
    nerveThreshold 8 13 = 15085 ∧
    nerveThreshold 8 14 = 11270 ∧
    nerveThreshold 8 15 = 8420 ∧
    nerveThreshold 8 16 = 6290 ∧
    nerveThreshold 8 17 = 4699 ∧
    nerveThreshold 8 18 = 3511 ∧
    (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ),
      (809 : ℝ) / 10000 <
        Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 8 D : ℝ) ∧
      (809 : ℝ) / 10000 <
        ((nerveThreshold 8 D + 1 : ℕ) : ℝ) - Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi)) := by
  have h10 := nerveThreshold_eq_of_cert 8 10 36177 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h11 := nerveThreshold_eq_of_cert 8 11 27028 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h12 := nerveThreshold_eq_of_cert 8 12 20192 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h13 := nerveThreshold_eq_of_cert 8 13 15085 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h14 := nerveThreshold_eq_of_cert 8 14 11270 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h15 := nerveThreshold_eq_of_cert 8 15 8420 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h16 := nerveThreshold_eq_of_cert 8 16 6290 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h17 := nerveThreshold_eq_of_cert 8 17 4699 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  have h18 := nerveThreshold_eq_of_cert 8 18 3511 809 10000 (by omega) (by omega) (by decide) (by decide) (by omega)
  refine ⟨h10.1, h11.1, h12.1, h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, ?_⟩
  intro D hD
  simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h10.1]; simpa using h10.2
  · rw [h11.1]; simpa using h11.2
  · rw [h12.1]; simpa using h12.2
  · rw [h13.1]; simpa using h13.2
  · rw [h14.1]; simpa using h14.2
  · rw [h15.1]; simpa using h15.2
  · rw [h16.1]; simpa using h16.2
  · rw [h17.1]; simpa using h17.2
  · rw [h18.1]; simpa using h18.2

end KnotVolume
