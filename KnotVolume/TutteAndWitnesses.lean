/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.ConstantsAndNerve
public import KnotVolume.CriticalLowering
public import Mathlib.Data.Nat.Choose.Basic

import KnotVolume.Tactics

/-!
# Tutte Rooted Map Counts, Worked Examples, Residual Witnesses (`E7.21`, `E8.76`, `E8.143`),
# Sweep Tallies, Burton Thresholds, and Negative-Mutation Controls

100% pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard 3 axioms only) of
combinatorial, topological, exact-arithmetic, and reflection-symmetry checks from the companion
manuscript (external hyperbolic volume computations remain outside Lean; see `BARRIERS.md`):

1. **Tutte's factorial formula (`eq:tutte`) and `E = 6` automorphism-order arithmetic**:
   - General exact divisibility theorem `tutte_dvd_all : ∀ E ≥ 2, E! * (2E - 1)! ∣ 2 * (3E - 3)!`,
   - Formula evaluations `tutteRooted 2..8 = 1, 2, 6, 22, 91, 408, 1938` (formula evaluation only;
     the rooted nonseparable planar map cardinalities `rootedPNSCount 7 = 408` and
     `rootedPNSCount 8 = 1938` are proved separately in `KnotVolume/TutteCount.lean` as
     `tutteCountSeven` and `tutteCountEight`),
   - Arithmetic on a recorded 16-entry `E = 6` automorphism-order list (`∑ 12 / a = tutteRooted 6 = 91`,
     and dropping the leading entry breaks equality; does not certify `E = 6` map-census
     completeness or identify the leading entry with `K₄`).
2. **General `t`-bond spanning-tree formula and worked 7-bond / 8-bond examples**:
   - Exact theorem `bondGraph_weightedTau_all_paths` for all `t ≥ 1`,
   - 7-bond `(5,2,2,2,2,2,2)`: `τ = 1024`, `BCB < 2π log τ < nerve(D=11)`, `1024 ≤ B_7(11) = 4699`,
     and negative control #2 (`¬ BCB < π log 1024`),
   - 8-bond `(3,2,2,2,2,2,2,2)`: `τ = 1472` (even: link), `BCB < 2π log τ < nerve(D=12)`,
     `1472 ≤ B_8(12) = 20192`.
3. **Fast pure-kernel branch-and-bound list bridge (`listReach`, `listTreeCountAndSum`)** proving exact
   spanning-tree counts and `weightedTauNat` on arbitrary `FinMultigraph n m`.
4. **Combinatorial and recorded-numeral checks for externally reported residual witnesses `E7.21`, `E8.76`, and `E8.143`**
   (verifying map combinatorics, determinants, and arithmetic on externally reported volume literals;
   hyperbolic volume enclosures and global extremality among knots are not proved inside Lean):
   - `E7.21`: exact rotation system, Euler `5 - 7 + 4 = 2`, degrees `(2,3,3,3,3)`, faces `(3,3,4,4)`,
     `24` spanning trees, `τ = 1855` (plant knot, odd), `τ = 1845` (reported `t = 7` witness, odd,
     recorded-volume ratio `28.032822531009273 / (2π log 1845) ∈ (0.59325, 0.59335)`), `τ = 1372`
     (plant link, even), and negative control #3.
   - `E8.76`: exact rotation system, Euler `6 - 8 + 4 = 2`, degrees `(2,2,3,3,3,3)`, faces `(3,4,4,5)`,
     `35` spanning trees, explicit sphere reflection `σ = (0 2)(3 5)(1)(4)` reversing every vertex
     cyclic dart order and sending `U = (4,6,4,6,2,2,3,7)` to twin `W = (6,4,6,4,2,2,3,7)`,
     `τ(U) = τ(W) = 8393` (odd), exact nerve gap `62G - 2π log 8393 ∈ (0.0203, 0.0204)`,
     arithmetic overlap of the 14 externally reported SnapPy interval literals on common interval
     `[34.06806413878211, 34.06806413898797]` inside recorded mirror interval `W`, ratio `0.6001`,
     and negative controls #4, #5, #6.
   - `E8.143`: recorded-numeral parity and ratio check for externally reported `t = 8` witness
     (`τ = 6897`, `35.70710403562563 / (2π log 6897) ∈ (0.64295, 0.64305)`).
5. **Archived sweep tallies (`t = 6, 7, 8`)** and **Burton Theorem 5.1 thresholds**
   (`⌈7 + ξ⁶ - 2γ⁶⌉ = 16178`, `⌈8 + ξ⁷ - 2γ⁷⌉ = 81399`).
-/

@[expose] public section

namespace KnotVolume

open Finset

/-! ### 1. Tutte Rooted Nonseparable Planar Map Formula & Counts (`E = 2..8`) -/

/-- Tutte's (1963) rooted nonseparable planar map count `R(E) = 2 (3E - 3)! / (E! (2E - 1)!)`. -/
def tutteRooted (E : ℕ) : ℕ :=
  2 * (3 * E - 3).factorial / (E.factorial * (2 * E - 1).factorial)

/-- **General exact divisibility of Tutte's formula**: For every `E ≥ 2`,
`E! * (2E - 1)! ∣ 2 * (3E - 3)!`. Proved purely from binomial identities and
`gcd(k + 1, 2k + 1) = 1` (`k = E - 1`). -/
theorem tutte_dvd_all (E : ℕ) (hE : 2 ≤ E) :
    E.factorial * (2 * E - 1).factorial ∣ 2 * (3 * E - 3).factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, E = k + 1 := ⟨E - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have h3 : 3 * (k + 1) - 3 = 3 * k := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h3, h2]
  have hdesc : (3 * k).choose k * (k.factorial * (2 * k).factorial) = (3 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hsub : 3 * k - k = 2 * k := by omega
    rw [hsub] at h
    simpa [mul_assoc] using h
  -- Rewrite target divisibility in terms of C(3k, k)
  have hfact_lhs : (k + 1).factorial * (2 * k + 1).factorial =
      ((k + 1) * (2 * k + 1)) * (k.factorial * (2 * k).factorial) := by
    rw [Nat.factorial_succ k, Nat.factorial_succ (2 * k)]
    ring
  rw [hfact_lhs, ← hdesc]
  have hmul : 2 * ((3 * k).choose k * (k.factorial * (2 * k).factorial)) =
      (2 * (3 * k).choose k) * (k.factorial * (2 * k).factorial) := by ring
  rw [hmul]
  apply Nat.mul_dvd_mul_right
  -- Show (k + 1) * (2k + 1) ∣ 2 * C(3k, k) using coprimality
  have hcop : Nat.Coprime (k + 1) (2 * k + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (k + 1) (2 * k + 1) ∣ 2 * (k + 1) :=
      (Nat.gcd_dvd_left (k + 1) (2 * k + 1)).mul_left 2
    have h2 : Nat.gcd (k + 1) (2 * k + 1) ∣ (2 * k + 1) :=
      Nat.gcd_dvd_right (k + 1) (2 * k + 1)
    have h3 : Nat.gcd (k + 1) (2 * k + 1) ∣ 2 * (k + 1) - (2 * k + 1) := Nat.dvd_sub h1 h2
    have h4 : 2 * (k + 1) - (2 * k + 1) = 1 := by omega
    rw [h4] at h3
    exact Nat.dvd_one.mp h3
  apply hcop.mul_dvd_of_dvd_of_dvd
  · -- (k + 1) ∣ 2 * C(3k, k): use (k + 1) * C(3k, k + 1) = 2k * C(3k, k)
    have hrec : (3 * k).choose (k + 1) * (k + 1) = (3 * k).choose k * (2 * k) := by
      have h := Nat.choose_succ_right_eq (3 * k) k
      have hsub : 3 * k - k = 2 * k := by omega
      rwa [hsub] at h
    have hle : (3 * k).choose (k + 1) ≤ 2 * (3 * k).choose k := by
      have : (3 * k).choose (k + 1) * (k + 1) ≤ (2 * (3 * k).choose k) * (k + 1) := by
        rw [hrec]; nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    refine ⟨2 * (3 * k).choose k - (3 * k).choose (k + 1), ?_⟩
    zify [hle] at hrec ⊢
    linarith
  · -- (2k + 1) ∣ 2 * C(3k, k): in fact (2k + 1) ∣ C(3k, k) via k * C(3k, k) = (2k + 1) * C(3k, k - 1)
    apply dvd_mul_of_dvd_right
    have hrec : (3 * k).choose k * k = (3 * k).choose (k - 1) * (2 * k + 1) := by
      have h := Nat.choose_succ_right_eq (3 * k) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : 3 * k - (k - 1) = 2 * k + 1 := by omega
      rwa [h1, h2] at h
    have hle : 2 * (3 * k).choose (k - 1) ≤ (3 * k).choose k := by
      have : (2 * (3 * k).choose (k - 1)) * (2 * k + 1) ≤ (3 * k).choose k * (2 * k + 1) := by
        have : (3 * k).choose (k - 1) * (2 * k + 1) = (3 * k).choose k * k := hrec.symm
        nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    refine ⟨(3 * k).choose k - 2 * (3 * k).choose (k - 1), ?_⟩
    zify [hle] at hrec ⊢
    linarith

/-- Evaluation of Tutte's factorial formula `tutteRooted E = 2(3E-3)! / (E!(2E-1)!)` for
`E = 2..8`: `1, 2, 6, 22, 91, 408, 1938` (formula evaluation only; the actual rooted nonseparable
planar map cardinalities `rootedPNSCount 7 = 408` and `rootedPNSCount 8 = 1938` are proved
separately in `KnotVolume/TutteCount.lean` as `tutteCountSeven` and `tutteCountEight`). -/
theorem tutteRooted_values :
    tutteRooted 2 = 1 ∧
    tutteRooted 3 = 2 ∧
    tutteRooted 4 = 6 ∧
    tutteRooted 5 = 22 ∧
    tutteRooted 6 = 91 ∧
    tutteRooted 7 = 408 ∧
    tutteRooted 8 = 1938 := by
  decide

/-- Arithmetic on a recorded 16-entry list of `E = 6` automorphism orders: the `12 / a` sum
equals `tutteRooted 6 = 91`, and dropping the leading entry breaks equality (arithmetic on the
literal list only; does not certify `E = 6` map-census completeness or identify the leading entry
with `K₄`). -/
theorem tutte_e6_orbit_sum_and_fault1 :
    let aut6 : List ℕ := [12, 12, 2, 1, 6, 2, 2, 4, 1, 12, 2, 1, 6, 2, 4, 1]
    aut6.length = 16 ∧
    (aut6.map (fun a => 12 / a)).sum = tutteRooted 6 ∧
    (aut6.tail.map (fun a => 12 / a)).sum ≠ tutteRooted 6 := by
  decide

/-! ### 2. Certified `Real.log` Helper via `exp(q / 16)^16` -/

/-- Certified lower bound on `Real.log τ`: if `expTaylorHiQP 10 ⟨qNum, 16 * qDen⟩ ≤ ⟨rh, D⟩` and
`rh ^ 16 < τ * D ^ 16`, then `qNum / qDen < Real.log τ`. -/
theorem log_gt_of_exp16 (τ qNum qDen rh D : ℕ)
    (hτ : 0 < τ) (hqDen : 0 < qDen) (hq1 : qNum ≤ 16 * qDen) (hD : 0 < D)
    (htay : QPair.leBool (expTaylorHiQP 10 ⟨qNum, 16 * qDen⟩) ⟨rh, D⟩ = true)
    (hpow : rh ^ 16 < τ * D ^ 16) :
    (qNum : ℝ) / (qDen : ℝ) < Real.log (τ : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hτ)]
  set y : QPair := ⟨qNum, 16 * qDen⟩
  have hy_den : 0 < y.den := by dsimp [y]; omega
  have hy0 : 0 ≤ y.toReal := by dsimp [y, QPair.toReal]; positivity
  have hy1 : y.toReal ≤ 1 := by
    dsimp [y, QPair.toReal]
    rw [div_le_one (by positivity)]
    exact_mod_cast hq1
  have hexp_eq : Real.exp ((qNum : ℝ) / (qDen : ℝ)) = (Real.exp y.toReal) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp [y, QPair.toReal]; push_cast; ring
  have h1 : Real.exp y.toReal ≤ (expTaylorHiQP 10 y).toReal :=
    exp_le_expTaylorHiQP hy_den hy0 hy1 (by omega)
  have h2 : (expTaylorHiQP 10 y).toReal ≤ (rh : ℝ) / (D : ℝ) := by
    have h := QPair.le_of_leBool (expTaylorHiQP_den_pos (by omega) hy_den) hD htay
    simpa [QPair.toReal] using h
  have h3 : Real.exp ((qNum : ℝ) / (qDen : ℝ)) ≤ ((rh : ℝ) / (D : ℝ)) ^ 16 := by
    rw [hexp_eq]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (h1.trans h2) 16
  have h4 : ((rh : ℝ) / (D : ℝ)) ^ 16 < (τ : ℝ) := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hpow
  exact lt_of_le_of_lt h3 h4

/-- Certified upper bound on `Real.log τ`: if `⟨rl, D⟩ ≤ expTaylorLoQP 10 ⟨qNum, 16 * qDen⟩` and
`τ * D ^ 16 < rl ^ 16`, then `Real.log τ < qNum / qDen`. -/
theorem log_lt_of_exp16 (τ qNum qDen rl D : ℕ)
    (hτ : 0 < τ) (hqDen : 0 < qDen) (hD : 0 < D)
    (htay : QPair.leBool ⟨rl, D⟩ (expTaylorLoQP 10 ⟨qNum, 16 * qDen⟩) = true)
    (hpow : τ * D ^ 16 < rl ^ 16) :
    Real.log (τ : ℝ) < (qNum : ℝ) / (qDen : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hτ)]
  set y : QPair := ⟨qNum, 16 * qDen⟩
  have hy_den : 0 < y.den := by dsimp [y]; omega
  have hy0 : 0 ≤ y.toReal := by dsimp [y, QPair.toReal]; positivity
  have hexp_eq : Real.exp ((qNum : ℝ) / (qDen : ℝ)) = (Real.exp y.toReal) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp [y, QPair.toReal]; push_cast; ring
  have h1 : (expTaylorLoQP 10 y).toReal ≤ Real.exp y.toReal :=
    expTaylorLoQP_le_exp hy_den hy0 10
  have h2 : (rl : ℝ) / (D : ℝ) ≤ (expTaylorLoQP 10 y).toReal := by
    have h := QPair.le_of_leBool hD (expTaylorLoQP_den_pos 10 hy_den) htay
    simpa [QPair.toReal] using h
  have h3 : ((rl : ℝ) / (D : ℝ)) ^ 16 ≤ Real.exp ((qNum : ℝ) / (qDen : ℝ)) := by
    rw [hexp_eq]
    exact pow_le_pow_left₀ (by positivity) (h2.trans h1) 16
  have h4 : (τ : ℝ) < ((rl : ℝ) / (D : ℝ)) ^ 16 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast hpow
  exact lt_of_lt_of_le h4 h3

/-- Certified log enclosures for the five witness determinants (`1024, 1472, 1845, 6897, 8393`). -/
theorem log_1024_bounds :
    (693147 : ℝ) / 100000 < Real.log 1024 ∧ Real.log 1024 < (6931473 : ℝ) / 1000000 := by
  constructor
  · simpa using log_gt_of_exp16 1024 693147 100000 154221066 100000000
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · simpa using log_lt_of_exp16 1024 6931473 1000000 154221094 100000000
      (by omega) (by omega) (by omega) (by decide) (by decide)

theorem log_1472_bounds :
    (911797 : ℝ) / 125000 < Real.log 1472 ∧ Real.log 1472 < (7294379 : ℝ) / 1000000 := by
  constructor
  · simpa using log_gt_of_exp16 1472 911797 125000 157759022 100000000
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · simpa using log_lt_of_exp16 1472 7294379 1000000 157759050 100000000
      (by omega) (by omega) (by omega) (by decide) (by decide)

theorem log_1845_bounds :
    (7520233 : ℝ) / 1000000 < Real.log 1845 ∧ Real.log 1845 < (1880059 : ℝ) / 250000 := by
  constructor
  · simpa using log_gt_of_exp16 1845 7520233 1000000 160001750 100000000
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · simpa using log_lt_of_exp16 1845 1880059 250000 160001779 100000000
      (by omega) (by omega) (by omega) (by decide) (by decide)

theorem log_6897_bounds :
    (220971 : ℝ) / 25000 < Real.log 6897 ∧ Real.log 6897 < (8838843 : ℝ) / 1000000 := by
  constructor
  · simpa using log_gt_of_exp16 6897 220971 25000 173746561 100000000
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · simpa using log_lt_of_exp16 6897 8838843 1000000 173746592 100000000
      (by omega) (by omega) (by omega) (by decide) (by decide)

theorem log_8393_bounds :
    (564697 : ℝ) / 62500 < Real.log 8393 ∧ Real.log 8393 < (1807031 : ℝ) / 200000 := by
  constructor
  · simpa using log_gt_of_exp16 8393 564697 62500 175891476 100000000
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · simpa using log_lt_of_exp16 8393 1807031 200000 175891507 100000000
      (by omega) (by omega) (by omega) (by decide) (by decide)

/-! ### 3. General `t`-Bond Spanning Trees and Worked 7-Bond / 8-Bond Examples -/

/-- The `t`-bond `B_t`: two vertices joined by `t` parallel edges. -/
def bondGraph (t : ℕ) : FinMultigraph 2 t :=
  ⟨fun _ => (0, 1)⟩

/-- Exact characterization of spanning trees of the `t`-bond: singletons `{e}`. -/
theorem bondGraph_spanningTrees_eq (t : ℕ) :
    (bondGraph t).spanningTrees = Finset.univ.image (fun e : Fin t => ({e} : Finset (Fin t))) := by
  ext T
  rw [(bondGraph t).mem_spanningTrees_iff, mem_image]
  constructor
  · rintro ⟨hcard, _⟩
    have hc1 : T.card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨e, rfl⟩
    exact ⟨e, mem_univ e, rfl⟩
  · rintro ⟨e, _, rfl⟩
    refine ⟨by simp, fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact Relation.ReflTransGen.single ⟨e, mem_singleton_self e, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨e, mem_singleton_self e, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl

theorem bondGraph_spanningTrees_card (t : ℕ) :
    (bondGraph t).spanningTrees.card = t := by
  rw [bondGraph_spanningTrees_eq, Finset.card_image_of_injective _ singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Exact formula for `τ(a)` on the all-path `t`-bond (Section 1 Python box & Section 2):
`τ(a) = ∑_{i=1}^t ∏_{j ≠ i} a_j`. -/
theorem bondGraph_weightedTau_all_paths (t : ℕ) (a : Fin t → ℕ) :
    weightedTauNat (bondGraph t).spanningTrees (fun _ => .path) a =
    ∑ i : Fin t, ∏ j ∈ Finset.univ.erase i, a j := by
  unfold weightedTauNat
  rw [bondGraph_spanningTrees_eq, Finset.sum_image (fun _ _ _ _ h => singleton_injective h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treeTermNat
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j
  rw [mem_activeSet_iff, mem_erase]
  simp [ne_comm]

/-- Worked 7-bond size vector `(5, 2, 2, 2, 2, 2, 2)`. -/
def bond7Sizes : Fin 7 → ℕ := ![5, 2, 2, 2, 2, 2, 2]

/-- Worked 8-bond size vector `(3, 2, 2, 2, 2, 2, 2, 2)`. -/
def bond8Sizes : Fin 8 → ℕ := ![3, 2, 2, 2, 2, 2, 2, 2]

/-- **Worked 7-bond example (Section 1 & Section 2)** plus negative control #2:
- `c = 17`, `τ = 1024`, `BCB(cons) < 2π log τ < nerve(D=11)`, `τ ≤ B_7(11) = 4699`,
- Halving `2π → π` breaks the BCB check (`¬ (BCB(cons) < π log 1024)`). -/
theorem worked_7bond_check :
    (∑ i : Fin 7, bond7Sizes i) = 17 ∧
    weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 ∧
    bcbUpper v3 v8 bond7Sizes < 2 * Real.pi * Real.log (1024 : ℝ) ∧
    2 * Real.pi * Real.log (1024 : ℝ) < nerveBound catalanG 7 11 ∧
    1024 ≤ nerveThreshold 7 11 ∧
    ¬ (bcbUpper v3 v8 bond7Sizes < Real.pi * Real.log (1024 : ℝ)) := by
  have hsum : (∑ i : Fin 7, bond7Sizes i) = 17 := by decide
  have htau : weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 := by
    rw [bondGraph_weightedTau_all_paths]; decide
  have hbcb_eq : bcbUpper v3 v8 bond7Sizes = 46 * v3 - (12110 : ℝ) / 1000 := by
    unfold bcbUpper
    have hmax : maxTwist bond7Sizes = 5 := by decide
    rw [hmax, Fin.sum_univ_seven]
    simp only [bond7Sizes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      bcbWeightCons, bcbCutCons]
    ring
  have hnerve_eq : nerveBound catalanG 7 11 = 58 * catalanG := by
    unfold nerveBound; norm_num
  have ⟨hv3lo, hv3hi⟩ := v3_bounds
  have ⟨hGlo, hGhi⟩ := catalanG_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have ⟨hllo, hlhi⟩ := log_1024_bounds
  have hB : nerveThreshold 7 11 = 4699 := nerveThresholds_t7_and_margin.2.1
  refine ⟨hsum, htau, ?_, ?_, by omega, ?_⟩
  · rw [hbcb_eq]; nlinarith
  · rw [hnerve_eq]; nlinarith
  · rw [hbcb_eq]; push Not; nlinarith

/-- **Worked 8-bond example (Section 1 & Section 2)**:
- `c = 17`, `τ = 1472` (even: link), `BCB(cons) < 2π log τ < nerve(D=12)`, `τ ≤ B_8(12) = 20192`. -/
theorem worked_8bond_check :
    (∑ i : Fin 8, bond8Sizes i) = 17 ∧
    weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes = 1472 ∧
    Even (weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes) ∧
    bcbUpper v3 v8 bond8Sizes < 2 * Real.pi * Real.log (1472 : ℝ) ∧
    2 * Real.pi * Real.log (1472 : ℝ) < nerveBound catalanG 8 12 ∧
    1472 ≤ nerveThreshold 8 12 := by
  have hsum : (∑ i : Fin 8, bond8Sizes i) = 17 := by decide
  have htau : weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes = 1472 := by
    rw [bondGraph_weightedTau_all_paths]; decide
  have hbcb_eq : bcbUpper v3 v8 bond8Sizes =
      42 * v3 + (7855 : ℝ) / 1000 - (10087 : ℝ) / 1000 := by
    unfold bcbUpper
    have hmax : maxTwist bond8Sizes = 3 := by decide
    rw [hmax, Fin.sum_univ_eight]
    simp only [bond8Sizes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      bcbWeightCons, bcbCutCons]
    ring
  have hnerve_eq : nerveBound catalanG 8 12 = 68 * catalanG := by
    unfold nerveBound; norm_num
  have ⟨_, hv3hi⟩ := v3_bounds
  have ⟨hGlo, _⟩ := catalanG_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have ⟨hllo, hlhi⟩ := log_1472_bounds
  have hB : nerveThreshold 8 12 = 20192 := nerveThresholds_t8_and_margin.2.2.1
  refine ⟨hsum, htau, by rw [htau]; exact ⟨736, rfl⟩, ?_, ?_, by omega⟩
  · rw [hbcb_eq]; nlinarith
  · rw [hnerve_eq]; nlinarith

/-! ### 4. Fast Pure-Kernel Branch-and-Bound Bridge for Finite Spanning-Tree Enumeration -/

/-- Pure-`List` BFS step for `FinMultigraph n m` (zero `Nat.bitwise`, instant kernel reduction). -/
def listReachStep {n m : ℕ} (H : FinMultigraph n m) (es : List (Fin m)) (vis : List (Fin n)) :
    List (Fin n) :=
  es.foldl (fun acc e =>
    let (u, v) := H.endpoints e
    if u ∈ acc then
      if v ∈ acc then acc else v :: acc
    else if v ∈ acc then
      u :: acc
    else acc) vis

/-- Pure-`List` `k`-step BFS starting from vertex `v₀`. -/
def listReach {n m : ℕ} (H : FinMultigraph n m) (es : List (Fin m)) (v₀ : Fin n) :
    ℕ → List (Fin n)
  | 0 => [v₀]
  | k + 1 => listReachStep H es (listReach H es v₀ k)

/-- Fast pure-kernel spanning-tree predicate on edge lists (assuming `es.Nodup`). -/
def isTreeList {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m) (es : List (Fin m)) : Bool :=
  es.length + 1 == n &&
  (List.finRange n).all (fun v => decide (v ∈ listReach H es ⟨0, hn⟩ n))

/-- Fast pure-kernel single-tree contribution on edge lists. -/
def treeTermList {m : ℕ} (s : Fin m → EdgeLabel) (a : Fin m → ℕ) (es : List (Fin m)) : ℕ :=
  (List.finRange m).foldl (fun acc e =>
    let act := match s e with
      | .bundle => decide (e ∈ es)
      | .path => !decide (e ∈ es)
    if act then acc * a e else acc) 1

private theorem listReachStep_sound {n m : ℕ} (H : FinMultigraph n m) (es : List (Fin m))
    (vis : List (Fin n)) (v₀ : Fin n)
    (hvis : ∀ w ∈ vis, Relation.ReflTransGen (H.adjOn es.toFinset) v₀ w) :
    ∀ w ∈ listReachStep H es vis, Relation.ReflTransGen (H.adjOn es.toFinset) v₀ w := by
  unfold listReachStep
  suffices h : ∀ (sub : List (Fin m)), (∀ e ∈ sub, e ∈ es.toFinset) →
      ∀ (acc : List (Fin n)),
        (∀ w ∈ acc, Relation.ReflTransGen (H.adjOn es.toFinset) v₀ w) →
        ∀ w ∈ sub.foldl (fun acc e =>
          let (u, v) := H.endpoints e
          if u ∈ acc then
            if v ∈ acc then acc else v :: acc
          else if v ∈ acc then
            u :: acc
          else acc) acc,
          Relation.ReflTransGen (H.adjOn es.toFinset) v₀ w by
    exact h es (fun e he => List.mem_toFinset.mpr he) vis hvis
  intro sub
  induction sub with
  | nil => intro _ acc hacc; exact hacc
  | cons e rest ih =>
    intro hsub acc hacc
    apply ih (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))
    intro w hw
    have heT : e ∈ es.toFinset := hsub e List.mem_cons_self
    dsimp only at hw
    split_ifs at hw with hu hv hv'
    · exact hacc w hw
    · rcases List.mem_cons.mp hw with rfl | hw_acc
      · exact (hacc _ hu).tail ⟨e, heT, Or.inl ⟨rfl, rfl⟩⟩
      · exact hacc w hw_acc
    · rcases List.mem_cons.mp hw with rfl | hw_acc
      · exact (hacc _ hv').tail ⟨e, heT, Or.inr ⟨rfl, rfl⟩⟩
      · exact hacc w hw_acc
    · exact hacc w hw

private theorem listReachStep_mono {n m : ℕ} (H : FinMultigraph n m) (es : List (Fin m))
    (vis : List (Fin n)) (x : Fin n) (hx : x ∈ vis) :
    x ∈ listReachStep H es vis := by
  unfold listReachStep
  suffices h : ∀ (sub : List (Fin m)) (acc : List (Fin n)), x ∈ acc →
      x ∈ sub.foldl (fun acc e =>
        let (u, v) := H.endpoints e
        if u ∈ acc then
          if v ∈ acc then acc else v :: acc
        else if v ∈ acc then
          u :: acc
        else acc) acc by
    exact h es vis hx
  intro sub
  induction sub with
  | nil => intro acc hacc; exact hacc
  | cons e rest ih =>
    intro acc hacc
    apply ih
    dsimp only
    split_ifs
    · exact hacc
    · exact List.mem_cons_of_mem _ hacc
    · exact List.mem_cons_of_mem _ hacc
    · exact hacc

private theorem listReachStep_extends {n m : ℕ} (H : FinMultigraph n m) (es : List (Fin m))
    (vis : List (Fin n)) {u v : Fin n} (hu : u ∈ vis) (hadj : H.adjOn es.toFinset u v) :
    v ∈ listReachStep H es vis := by
  rcases hadj with ⟨e, he_mem, hends⟩
  have he : e ∈ es := List.mem_toFinset.mp he_mem
  unfold listReachStep
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem he
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hmono : ∀ (sub : List (Fin m)) (acc : List (Fin n)) (x : Fin n), x ∈ acc →
      x ∈ sub.foldl (fun acc e =>
        let (u, v) := H.endpoints e
        if u ∈ acc then
          if v ∈ acc then acc else v :: acc
        else if v ∈ acc then
          u :: acc
        else acc) acc := by
    intro sub
    induction sub with
    | nil => intro acc x hx; exact hx
    | cons e' rest ih =>
      intro acc x hx
      apply ih
      dsimp only
      split_ifs
      · exact hx
      · exact List.mem_cons_of_mem _ hx
      · exact List.mem_cons_of_mem _ hx
      · exact hx
  apply hmono l₂
  set acc₁ := l₁.foldl (fun acc e =>
    let (u, v) := H.endpoints e
    if u ∈ acc then
      if v ∈ acc then acc else v :: acc
    else if v ∈ acc then
      u :: acc
    else acc) vis
  have hu₁ : u ∈ acc₁ := hmono l₁ vis u hu
  dsimp only
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]; split_ifs <;> simp_all
  · simp only [h1, h2]; split_ifs <;> simp_all

theorem listReach_iff_connectedOn {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (es : List (Fin m)) :
    (∀ v : Fin n, v ∈ listReach H es ⟨0, hn⟩ n) ↔ H.ConnectedOn es.toFinset := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hsound : ∀ k : ℕ, ∀ w ∈ listReach H es v₀ k,
      Relation.ReflTransGen (H.adjOn es.toFinset) v₀ w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp only [listReach, List.mem_singleton] at hw
      rw [hw]
    | succ k ih =>
      exact listReachStep_sound H es (listReach H es v₀ k) v₀ ih
  have hcomp : ∀ k : ℕ, ∀ w ∈ H.reachSet es.toFinset v₀ k, w ∈ listReach H es v₀ k := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp only [FinMultigraph.reachSet, mem_singleton] at hw
      rw [hw]; simp [listReach]
    | succ k ih =>
      intro w hw
      simp only [FinMultigraph.reachSet, mem_union, mem_filter, mem_univ, true_and] at hw
      rcases hw with hw | ⟨u, hu, hadj⟩
      · exact listReachStep_mono H es _ w (ih w hw)
      · exact listReachStep_extends H es _ (ih u hu)
          ((H.adjOnBool_eq_true_iff _ u w).mp hadj)
  constructor
  · intro hall u v
    have hu := hsound n u (hall u)
    have hv := hsound n v (hall v)
    exact (H.reach_symm _ hu).trans hv
  · intro hconn v
    exact hcomp n v (H.reachSet_complete es.toFinset v₀ (hconn v₀ v))

theorem isTreeList_eq_true_iff {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (es : List (Fin m)) (hnodup : es.Nodup) :
    isTreeList hn H es = true ↔ H.IsSpanningTree es.toFinset := by
  unfold isTreeList FinMultigraph.IsSpanningTree
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, ← List.toFinset_card_of_nodup hnodup, listReach_iff_connectedOn hn H es]

theorem treeTermList_eq {m : ℕ} (s : Fin m → EdgeLabel) (a : Fin m → ℕ) (es : List (Fin m)) :
    treeTermList s a es = treeTermNat s a es.toFinset := by
  unfold treeTermList treeTermNat
  have hfold : ∀ (l : List (Fin m)) (init : ℕ),
      l.foldl (fun acc e =>
        let act := match s e with
          | .bundle => decide (e ∈ es)
          | .path => !decide (e ∈ es)
        if act then acc * a e else acc) init =
      init * (l.map (fun e =>
        let act := match s e with
          | .bundle => decide (e ∈ es)
          | .path => !decide (e ∈ es)
        if act then a e else 1)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons e rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih]
      split_ifs <;> ring
  rw [hfold, one_mul]
  have hfin : (Finset.univ : Finset (Fin m)).prod (fun e =>
      if (match s e with | .bundle => decide (e ∈ es) | .path => !decide (e ∈ es))
      then a e else 1) =
      ∏ e ∈ activeSet s es.toFinset, a e := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_activeSet_iff, List.mem_toFinset]
    cases hs : s e <;> simp
  rw [← hfin]
  have huniv : (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset := by
    ext e; simp
  rw [huniv, List.prod_toFinset _ (List.nodup_finRange m)]

/-- Spanning trees of `H` squeezed between `chosen` and `chosen ∪ rem`. -/
def treesBetween {n m : ℕ} (H : FinMultigraph n m) (rem chosen : List (Fin m)) :
    Finset (Finset (Fin m)) :=
  H.spanningTrees.filter (fun T => chosen.toFinset ⊆ T ∧ T ⊆ chosen.toFinset ∪ rem.toFinset)

/-- Pure-`List` branch-and-bound spanning-tree counter and weighted-sum evaluator (zero
`Nat.bitwise`, recursion depth `≤ m`, prunes impossible edge counts immediately). -/
def listTreeCountAndSum {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (s : Fin m → EdgeLabel) (a : Fin m → ℕ) :
    List (Fin m) → List (Fin m) → ℕ × ℕ
  | [], chosen =>
      if isTreeList hn H chosen then (1, treeTermList s a chosen) else (0, 0)
  | e :: rest, chosen =>
      if chosen.length + 1 > n ∨ chosen.length + (e :: rest).length + 1 < n then (0, 0)
      else
        let p1 := listTreeCountAndSum hn H s a rest chosen
        let p2 := listTreeCountAndSum hn H s a rest (e :: chosen)
        (p1.1 + p2.1, p1.2 + p2.2)

theorem listTreeCountAndSum_eq {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (s : Fin m → EdgeLabel) (a : Fin m → ℕ) (rem chosen : List (Fin m))
    (hnd : (chosen ++ rem).Nodup) :
    (listTreeCountAndSum hn H s a rem chosen).1 = (treesBetween H rem chosen).card ∧
    (listTreeCountAndSum hn H s a rem chosen).2 =
      ∑ T ∈ treesBetween H rem chosen, treeTermNat s a T := by
  induction rem generalizing chosen with
  | nil =>
    have hch_nd : chosen.Nodup := by simpa using hnd
    have hbet : treesBetween H [] chosen =
        if H.IsSpanningTree chosen.toFinset then {chosen.toFinset} else ∅ := by
      ext T
      simp only [treesBetween, mem_filter, H.mem_spanningTrees_iff, List.toFinset_nil, union_empty]
      split_ifs with hT
      · simp only [mem_singleton]
        constructor
        · rintro ⟨_, h1, h2⟩; exact Subset.antisymm h2 h1
        · rintro rfl; exact ⟨hT, Subset.rfl, Subset.rfl⟩
      · simp only [notMem_empty, iff_false]
        rintro ⟨hsp, h1, h2⟩
        have heq : T = chosen.toFinset := Subset.antisymm h2 h1
        exact hT (heq ▸ hsp)
    rw [hbet]
    dsimp only [listTreeCountAndSum]
    cases h : isTreeList hn H chosen
    · have hnot : ¬ H.IsSpanningTree chosen.toFinset := by
        rw [← isTreeList_eq_true_iff hn H chosen hch_nd, h]; decide
      simp [hnot]
    · have hyes : H.IsSpanningTree chosen.toFinset :=
        (isTreeList_eq_true_iff hn H chosen hch_nd).mp h
      simp [hyes, treeTermList_eq]
  | cons e rest ih =>
    have hnd_split := List.nodup_append.mp hnd
    have hch_nd : chosen.Nodup := hnd_split.1
    have her_nd : (e :: rest).Nodup := hnd_split.2.1
    have hdisj_cr : ∀ x ∈ chosen, ∀ y ∈ e :: rest, x ≠ y := hnd_split.2.2
    have he_rest : e ∉ rest := (List.nodup_cons.mp her_nd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp her_nd).2
    have he_ch : e ∉ chosen := fun hmem => hdisj_cr e hmem e List.mem_cons_self rfl
    dsimp only [listTreeCountAndSum]
    split_ifs with hprune
    · have hempty : treesBetween H (e :: rest) chosen = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        simp only [treesBetween, mem_filter, H.mem_spanningTrees_iff, FinMultigraph.IsSpanningTree] at hT
        have hc1 : chosen.length ≤ T.card := by
          rw [← List.toFinset_card_of_nodup hch_nd]
          exact Finset.card_le_card hT.2.1
        have hc2 : T.card ≤ chosen.length + (e :: rest).length := by
          calc
            T.card ≤ (chosen.toFinset ∪ (e :: rest).toFinset).card := Finset.card_le_card hT.2.2
            _ ≤ chosen.toFinset.card + (e :: rest).toFinset.card := Finset.card_union_le _ _
            _ = chosen.length + (e :: rest).length := by
              rw [List.toFinset_card_of_nodup hch_nd, List.toFinset_card_of_nodup her_nd]
        omega
      simp [hempty]
    · have hnd1 : (chosen ++ rest).Nodup :=
        List.nodup_append.mpr ⟨hch_nd, hrest_nd,
          fun x hx y hy => hdisj_cr x hx y (List.mem_cons_of_mem e hy)⟩
      have hnd2 : ((e :: chosen) ++ rest).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨List.nodup_cons.mpr ⟨he_ch, hch_nd⟩, hrest_nd, fun x hx y hy => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx_ch
        · exact fun heq => he_rest (heq ▸ hy)
        · exact hdisj_cr x hx_ch y (List.mem_cons_of_mem e hy)
      have hdisj : Disjoint (treesBetween H rest chosen) (treesBetween H rest (e :: chosen)) := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        simp only [treesBetween, mem_filter] at h1 h2
        have he_in : e ∈ T := h2.2.1 (by simp)
        have he_sub : e ∈ chosen.toFinset ∪ rest.toFinset := h1.2.2 he_in
        simp only [mem_union, List.mem_toFinset] at he_sub
        rcases he_sub with h | h
        · exact he_ch h
        · exact he_rest h
      have hunion : treesBetween H (e :: rest) chosen =
          treesBetween H rest chosen ∪ treesBetween H rest (e :: chosen) := by
        ext T
        simp only [treesBetween, mem_union, mem_filter, List.toFinset_cons]
        constructor
        · rintro ⟨hT, h1, h2⟩
          by_cases heT : e ∈ T
          · refine Or.inr ⟨hT, insert_subset heT h1, ?_⟩
            intro x hx
            have hx' := h2 hx
            simp only [mem_union, mem_insert] at hx' ⊢
            tauto
          · refine Or.inl ⟨hT, h1, ?_⟩
            intro x hx
            have hx' := h2 hx
            simp only [mem_union, mem_insert] at hx' ⊢
            rcases hx' with hxc | rfl | hxr
            · exact Or.inl hxc
            · exact absurd hx heT
            · exact Or.inr hxr
        · rintro (⟨hT, h1, h2⟩ | ⟨hT, h1, h2⟩)
          · refine ⟨hT, h1, ?_⟩
            intro x hx
            have hx' := h2 hx
            simp only [mem_union, mem_insert] at hx' ⊢
            tauto
          · refine ⟨hT, (subset_insert e chosen.toFinset).trans h1, ?_⟩
            intro x hx
            have hx' := h2 hx
            simp only [mem_union, mem_insert] at hx' ⊢
            tauto
      have h1 := ih chosen hnd1
      have h2 := ih (e :: chosen) hnd2
      dsimp only
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj,
        h1.1, h2.1, h1.2, h2.2]
      exact ⟨rfl, rfl⟩

/-- Exact pure-`List` branch-and-bound bridge for spanning-tree count and `weightedTauNat` on
any `FinMultigraph n m` with `n ≥ 1`. -/
theorem spanningTrees_card_and_tau_via_list {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (s : Fin m → EdgeLabel) (a : Fin m → ℕ) :
    H.spanningTrees.card = (listTreeCountAndSum hn H s a (List.finRange m) []).1 ∧
    weightedTauNat H.spanningTrees s a = (listTreeCountAndSum hn H s a (List.finRange m) []).2 := by
  have hnd : ([] ++ List.finRange m).Nodup := by simpa using List.nodup_finRange m
  have hmain := listTreeCountAndSum_eq hn H s a (List.finRange m) [] hnd
  have hall : treesBetween H (List.finRange m) [] = H.spanningTrees := by
    ext T
    simp only [treesBetween, mem_filter, List.toFinset_nil, empty_union, empty_subset, true_and,
      and_iff_left_iff_imp]
    intro _ e _
    simp
  rw [hall] at hmain
  exact ⟨hmain.1.symm, hmain.2.symm⟩

/-! ### 5. Residual Witness Maps `E7.21`, `E8.76`, and `E8.143` -/

/-- Residual map `E7.21` (5 vertices, 7 edges) with its exact planar rotation system. -/
def mapE7_21 : RotationSystem 5 7 where
  edges := ![(0, 4), (0, 1), (2, 1), (3, 2), (4, 3), (0, 2), (1, 3)]
  rot := ![
    [(5, false), (0, false), (1, false)],
    [(1, true), (6, false), (2, true)],
    [(3, true), (5, true), (2, false)],
    [(6, true), (4, true), (3, false)],
    [(0, true), (4, false)]
  ]

def labE7_ppppbpp : Fin 7 → EdgeLabel :=
  ![.path, .path, .path, .path, .bundle, .path, .path]

def labE7_bbppppp : Fin 7 → EdgeLabel :=
  ![.bundle, .bundle, .path, .path, .path, .path, .path]

/-- **Pure-kernel combinatorial, determinant, and recorded-ratio arithmetic checks for externally
reported residual map `E7.21`** (does not establish hyperbolic volumes or extremality inside Lean):
- Planar Euler formula `5 - 7 + 4 = 2`, vertex degrees `(2,3,3,3,3)`, face sizes `(3,3,4,4)`,
- Exactly `24` spanning trees,
- Exact determinants: plant knot `τ = 1855` (odd), reported `t = 7` witness `τ = 1845` (odd),
  plant link `τ = 1372` (even), and negative control #3 (`1855 ≠ 1857`),
- Recorded-numeral ratio arithmetic `28.032822531009273 / (2π log 1845) ∈ (0.59325, 0.59335)`. -/
theorem witness_E7_21_complete :
    mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] ∧
    mapE7_21.faceSizes = [3, 3, 4, 4] ∧
    5 + mapE7_21.traceFaces.length = 7 + 2 ∧
    mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] = 1855 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] = 1372 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] ≠ 1857 ∧
    (59325 : ℝ) / 100000 < (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) ∧
    (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) < (59335 : ℝ) / 100000 := by
  have hdeg : mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] := by decide
  have hfac : mapE7_21.faceSizes = [3, 3, 4, 4] := by decide
  have heul : 5 + mapE7_21.traceFaces.length = 7 + 2 := by decide
  have hbr1 := spanningTrees_card_and_tau_via_list (by omega) mapE7_21.toMultigraph labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4]
  have hbr2 := spanningTrees_card_and_tau_via_list (by omega) mapE7_21.toMultigraph labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4]
  have hbr3 := spanningTrees_card_and_tau_via_list (by omega) mapE7_21.toMultigraph labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4]
  have heval1 : listTreeCountAndSum (by omega) mapE7_21.toMultigraph labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] (List.finRange 7) [] = (24, 1855) := by decide
  have heval2 : listTreeCountAndSum (by omega) mapE7_21.toMultigraph labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] (List.finRange 7) [] = (24, 1845) := by decide
  have heval3 : listTreeCountAndSum (by omega) mapE7_21.toMultigraph labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] (List.finRange 7) [] = (24, 1372) := by decide
  have hcard : mapE7_21.toMultigraph.spanningTrees.card = 24 := by rw [hbr1.1, heval1]
  have htau1 : weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] = 1855 := by
    rw [hbr1.2, heval1]
  have htau2 : weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 := by
    rw [hbr2.2, heval2]
  have htau3 : weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] = 1372 := by
    rw [hbr3.2, heval3]
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have ⟨hllo, hlhi⟩ := log_1845_bounds
  have hden_pos : 0 < 2 * Real.pi * Real.log (1845 : ℝ) := by nlinarith
  refine ⟨hdeg, hfac, heul, hcard, htau1, htau2, htau3, by omega, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Residual map `E8.76` (6 vertices, 8 edges: hexagon `0..5` with chords `0-2`, `1-4`)
with its exact planar rotation system from `vt8.out`. -/
def mapE8_76 : RotationSystem 6 8 where
  edges := ![(0, 5), (0, 1), (2, 1), (3, 2), (4, 3), (5, 4), (0, 2), (1, 4)]
  rot := ![
    [(6, false), (0, false), (1, false)],
    [(1, true), (7, false), (2, true)],
    [(3, true), (6, true), (2, false)],
    [(4, true), (3, false)],
    [(7, true), (5, true), (4, false)],
    [(0, true), (5, false)]
  ]

def labE8_ppppbbpp : Fin 8 → EdgeLabel :=
  ![.path, .path, .path, .path, .bundle, .bundle, .path, .path]

/-- Reflection involution `σ = (0 2)(3 5)(1)(4)` on the 6 vertices of `E8.76`. -/
def sigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]

/-- Induced edge involution `(0 3)(1 2)(4 5)(6)(7)` of `σ` on `E8.76`. -/
def edgeSigmaE8_76 : Fin 8 → Fin 8 := ![3, 2, 1, 0, 5, 4, 6, 7]

/-- Orientation-flip flags of `σ` on `E8.76`'s 8 edges. -/
def flipSigmaE8_76 : Fin 8 → Bool := ![true, false, false, true, true, true, true, false]

/-- Negative-mutation faulty map swapping only `0 ↔ 2` (leaving `3, 5` fixed). -/
def badSigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]

def sizesE8_76_U : Fin 8 → ℕ := ![4, 6, 4, 6, 2, 2, 3, 7]
def sizesE8_76_W : Fin 8 → ℕ := ![6, 4, 6, 4, 2, 2, 3, 7]

/-- Externally reported 14 SnapPy volume-interval endpoint literals scaled by `10¹⁵` (exact `ℕ`
endpoints for witness `U` on `E8.76`; hyperbolic volume certification itself is external). -/
def cert14E8_76_scaled : List (ℕ × ℕ) := [
  (34068064137825340, 34068064139944750),
  (34068064137835610, 34068064139934480),
  (34068064114156350, 34068064163613730),
  (34068064135078230, 34068064142691846),
  (34068064122457436, 34068064155312640),
  (34068064138782110, 34068064138987970),
  (34068064138163150, 34068064139606946),
  (34068064138272330, 34068064139497770),
  (34068064133896996, 34068064143873070),
  (34068063828723390, 34068064449046666),
  (34068064115166560, 34068064162603520),
  (34068064138507320, 34068064139262766),
  (34068064128856840, 34068064148913250),
  (34068064138055090, 34068064139714990)
]

/-- Externally reported mirror-twin `W` SnapPy volume-interval endpoint literal scaled by `10¹⁵`. -/
def mirrorIntervalE8_76_scaled : ℕ × ℕ :=
  (34068064138668310, 34068064139101770)

/-- **Pure-kernel combinatorial, reflection-symmetry, determinant, and recorded-interval arithmetic
checks for externally reported witness `U` and reflection twin `W` on `E8.76`** (verifies the map
combinatorics, determinant equality, and arithmetic on the recorded interval literals below; does
not certify the external hyperbolic volume enclosures themselves — see `BARRIERS.md`):
- Planar Euler `6 - 8 + 4 = 2`, degrees `(2,2,3,3,3,3)`, faces `(3,4,4,5)`, `35` spanning trees,
- Sphere reflection `σ = (0 2)(3 5)(1)(4)` verified to reverse every vertex cyclic dart order,
  preserve `ppppbbpp`, and map `U = (4,6,4,6,2,2,3,7)` to `W = (6,4,6,4,2,2,3,7)`,
- Negative control #5: swapping only `0 ↔ 2` is NOT a sphere reflection,
- `τ(U) = τ(W) = 8393` (odd), negative control #4 (`8393 ≠ 8395`),
- Nerve gap `62G - 2π log 8393 ∈ (0.0203, 0.0204)`,
- All 14 recorded interval literals contain common interval `[34.06806413878211, 34.06806413898797]`
  (lying strictly inside recorded mirror interval `W`), with individual upper endpoints `≤ 34.068064449046666`
  and recorded common-endpoint ratio in `(0.60005, 0.60015)`,
- Negative control #6: shifting the common lower endpoint by `+0.01` exceeds recorded mirror interval `W`. -/
theorem witness_E8_76_complete :
    mapE8_76.vertexDegrees = [2, 2, 3, 3, 3, 3] ∧
    mapE8_76.faceSizes = [3, 4, 4, 5] ∧
    6 + mapE8_76.traceFaces.length = 8 + 2 ∧
    mapE8_76.toMultigraph.spanningTrees.card = 35 ∧
    mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = true ∧
    mapE8_76.hasSimpleSphereReflection sigmaE8_76 = true ∧
    mapE8_76.hasSimpleSphereReflection badSigmaE8_76 = false ∧
    (∀ e : Fin 8, labE8_ppppbbpp (edgeSigmaE8_76 e) = labE8_ppppbbpp e) ∧
    (∀ e : Fin 8, sizesE8_76_U (edgeSigmaE8_76 e) = sizesE8_76_W e) ∧
    weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_U = 8393 ∧
    weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_W = 8393 ∧
    weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_U ≠ 8395 ∧
    (203 : ℝ) / 10000 < nerveBound catalanG 8 15 - 2 * Real.pi * Real.log (8393 : ℝ) ∧
    nerveBound catalanG 8 15 - 2 * Real.pi * Real.log (8393 : ℝ) < (204 : ℝ) / 10000 ∧
    cert14E8_76_scaled.length = 14 ∧
    (∀ iv ∈ cert14E8_76_scaled,
      iv.1 ≤ 34068064138782110 ∧
      34068064138987970 ≤ iv.2 ∧
      iv.2 ≤ 34068064449046666) ∧
    mirrorIntervalE8_76_scaled.1 < 34068064138782110 ∧
    34068064138987970 < mirrorIntervalE8_76_scaled.2 ∧
    ¬ (34068064138782110 + 10000000000000 ≤ mirrorIntervalE8_76_scaled.2) ∧
    (60005 : ℝ) / 100000 < (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) ∧
    (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) < (60015 : ℝ) / 100000 := by
  have hdeg : mapE8_76.vertexDegrees = [2, 2, 3, 3, 3, 3] := by decide
  have hfac : mapE8_76.faceSizes = [3, 4, 4, 5] := by decide
  have heul : 6 + mapE8_76.traceFaces.length = 8 + 2 := by decide
  have hbrU := spanningTrees_card_and_tau_via_list (by omega) mapE8_76.toMultigraph labE8_ppppbbpp sizesE8_76_U
  have hbrW := spanningTrees_card_and_tau_via_list (by omega) mapE8_76.toMultigraph labE8_ppppbbpp sizesE8_76_W
  have hevalU : listTreeCountAndSum (by omega) mapE8_76.toMultigraph labE8_ppppbbpp sizesE8_76_U (List.finRange 8) [] = (35, 8393) := by decide
  have hevalW : listTreeCountAndSum (by omega) mapE8_76.toMultigraph labE8_ppppbbpp sizesE8_76_W (List.finRange 8) [] = (35, 8393) := by decide
  have hcard : mapE8_76.toMultigraph.spanningTrees.card = 35 := by rw [hbrU.1, hevalU]
  have hrefl1 : mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = true := by decide
  have hrefl2 : mapE8_76.hasSimpleSphereReflection sigmaE8_76 = true := by decide
  have hbad : mapE8_76.hasSimpleSphereReflection badSigmaE8_76 = false := by decide
  have hlab : ∀ e : Fin 8, labE8_ppppbbpp (edgeSigmaE8_76 e) = labE8_ppppbbpp e := by decide
  have hsz : ∀ e : Fin 8, sizesE8_76_U (edgeSigmaE8_76 e) = sizesE8_76_W e := by decide
  have htauU : weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_U = 8393 := by
    rw [hbrU.2, hevalU]
  have htauW : weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_W = 8393 := by
    rw [hbrW.2, hevalW]
  have hnerve_eq : nerveBound catalanG 8 15 = 62 * catalanG := by
    unfold nerveBound; norm_num
  have ⟨hGlo, hGhi⟩ := catalanG_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have ⟨hllo, hlhi⟩ := log_8393_bounds
  have hden_pos : 0 < 2 * Real.pi * Real.log (8393 : ℝ) := by nlinarith
  have hcert14_len : cert14E8_76_scaled.length = 14 := by decide
  have hcert14_all : ∀ iv ∈ cert14E8_76_scaled,
      iv.1 ≤ 34068064138782110 ∧
      34068064138987970 ≤ iv.2 ∧
      iv.2 ≤ 34068064449046666 := by decide
  have hmir1 : mirrorIntervalE8_76_scaled.1 < 34068064138782110 := by decide
  have hmir2 : 34068064138987970 < mirrorIntervalE8_76_scaled.2 := by decide
  have hfault6 : ¬ (34068064138782110 + 10000000000000 ≤ mirrorIntervalE8_76_scaled.2) := by
    decide
  refine ⟨hdeg, hfac, heul, hcard, hrefl1, hrefl2, hbad, hlab, hsz, htauU, htauW, by omega,
    ?_, ?_, hcert14_len, hcert14_all, hmir1, hmir2, hfault6, ?_, ?_⟩
  · rw [hnerve_eq]; nlinarith
  · rw [hnerve_eq]; nlinarith
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Parity (`Odd 6897`) and recorded-numeral ratio arithmetic
`35.70710403562563 / (2π log 6897) ∈ (0.64295, 0.64305)` (rounds to `0.6430`) for externally
reported `t = 8` residual witness `E8.143` (does not establish extremality or the hyperbolic volume
itself inside Lean). -/
theorem witness_E8_143_ratio :
    Odd (6897 : ℕ) ∧
    (64295 : ℝ) / 100000 < (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) ∧
    (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) < (64305 : ℝ) / 100000 := by
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have ⟨hllo, hlhi⟩ := log_6897_bounds
  have hden_pos : 0 < 2 * Real.pi * Real.log (6897 : ℝ) := by nlinarith
  refine ⟨⟨3448, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-! ### 6. Archived Sweep Tallies (`t = 6, 7, 8`) & Burton Theorem 5.1 Thresholds -/

/-- Exact accounting tally identities on externally reported sweep counts for `t = 6`, `t = 7`,
and `t = 8` (arithmetic identities on recorded literals; see `BARRIERS.md`). -/
theorem sweep_tallies_exact :
    -- t = 6 regression control
    ([13, 45, 49, 105, 125, 125, 125, 225, 729] : List ℕ).sum = 1541 ∧
    36787 + 18026 = 54813 ∧
    -- t = 7 elimination and residual decomposition
    182358 + 169163 = 351521 ∧
    351521 + 72 = 351593 ∧
    ([2, 144, 180, 158, 42, 132] : List ℕ).sum = 658 ∧
    ([0, 80, 80, 52, 16, 72] : List ℕ).sum = 300 ∧
    250 + 108 = 358 ∧
    300 + 358 = 658 ∧
    -- t = 8 elimination and residual decomposition
    1666548 + 3194188 = 4860736 ∧
    4860736 + 7092 = 4867828 ∧
    ([232, 1578, 4349, 8539, 12505, 18233, 19456, 24794, 38760, 47157,
      52397, 62336, 59422, 30704, 16608, 8144, 7152, 5408, 24] : List ℕ).sum = 417798 ∧
    ([100, 488, 1534, 2884, 4702, 5184, 6360, 8758, 15862, 18050,
      23132, 24188, 29078, 14480, 8556, 4144, 3392, 2736, 0] : List ℕ).sum = 173628 ∧
    173628 + 244170 = 417798 ∧
    173627 + 1 = 173628 ∧
    ([129, 238834, 83856, 94375, 364, 240] : List ℕ).sum = 417798 ∧
    122732 + 115982 + 76501 + 70480 + 27609 = 413304 ∧
    413304 + 4494 = 417798 := by
  decide

private theorem burton_exp_lo_qp :
    QPair.ltBool ⟨1381356442, 1000000000⟩
      (expTaylorLoQP 12 ⟨161532973, 500000000⟩) = true := by
  decide

private theorem burton_exp_hi_qp :
    QPair.ltBool (expTaylorHiQP 12 ⟨80766487, 250000000⟩)
      ⟨1381356446, 1000000000⟩ = true := by
  decide

/-- Certified enclosure of `exp(v₃ / π)` for Burton's Theorem 5.1 asymptotic threshold. -/
theorem exp_v3_div_pi_bounds :
    (1381356442 : ℝ) / 1000000000 < Real.exp (v3 / Real.pi) ∧
    Real.exp (v3 / Real.pi) < (1381356446 : ℝ) / 1000000000 := by
  have ⟨hv3lo, hv3hi⟩ := v3_bounds
  have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hphi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hpi_pos : 0 < Real.pi := by linarith
  have hxlo : (161532973 : ℝ) / 500000000 < v3 / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; nlinarith
  have hxhi : v3 / Real.pi < (80766487 : ℝ) / 250000000 := by
    rw [div_lt_iff₀ hpi_pos]; nlinarith
  constructor
  · have h1 := QPair.lt_of_ltBool (by decide)
      (expTaylorLoQP_den_pos 12 (x := ⟨161532973, 500000000⟩) (by decide)) burton_exp_lo_qp
    have h2 := expTaylorLoQP_le_exp (x := ⟨161532973, 500000000⟩)
      (by decide) (by unfold QPair.toReal; norm_num) 12
    have h3 : Real.exp ((⟨161532973, 500000000⟩ : QPair).toReal) < Real.exp (v3 / Real.pi) :=
      Real.exp_lt_exp.mpr (by unfold QPair.toReal; norm_num at hxlo ⊢; exact hxlo)
    have h1' : (1381356442 : ℝ) / 1000000000 <
        (expTaylorLoQP 12 ⟨161532973, 500000000⟩).toReal := by
      simpa [QPair.toReal] using h1
    linarith
  · have h1 := QPair.lt_of_ltBool
      (expTaylorHiQP_den_pos (n := 12) (by omega) (x := ⟨80766487, 250000000⟩) (by decide))
      (by decide) burton_exp_hi_qp
    have h2 := exp_le_expTaylorHiQP (x := ⟨80766487, 250000000⟩)
      (by decide) (by unfold QPair.toReal; norm_num) (by unfold QPair.toReal; norm_num) (n := 12) (by omega)
    have h3 : Real.exp (v3 / Real.pi) < Real.exp ((⟨80766487, 250000000⟩ : QPair).toReal) :=
      Real.exp_lt_exp.mpr (by unfold QPair.toReal; norm_num at hxhi ⊢; exact hxhi)
    have h1' : (expTaylorHiQP 12 ⟨80766487, 250000000⟩).toReal <
        (1381356446 : ℝ) / 1000000000 := by
      simpa [QPair.toReal] using h1
    linarith

/-- **Burton Theorem 5.1 asymptotic crossing thresholds** (`t = 7 → 16,178`, `t = 8 → 81,399`)
with `ξ = exp(5 v₃ / π)` and `γ = 1.4252996`: proved in pure-kernel Lean 4. -/
theorem burton_thresholds_t7_t8 :
    let ξ : ℝ := Real.exp (5 * v3 / Real.pi)
    let γ : ℝ := (14252996 : ℝ) / 10000000
    Nat.ceil ((7 : ℝ) + ξ ^ 6 - 2 * γ ^ 6) = 16178 ∧
    Nat.ceil ((8 : ℝ) + ξ ^ 7 - 2 * γ ^ 7) = 81399 := by
  dsimp only
  have hxi_eq : Real.exp (5 * v3 / Real.pi) = (Real.exp (v3 / Real.pi)) ^ 5 := by
    rw [mul_div_assoc, ← Real.exp_nat_mul]; push_cast; rfl
  have ⟨hlo, hhi⟩ := exp_v3_div_pi_bounds
  -- 7-digit rational enclosure for ξ = exp(5 v₃ / π) ∈ (5.0295460, 5.0295462)
  have hxi_lo5 : (50295460 : ℝ) / 10000000 < ((1381356442 : ℝ) / 1000000000) ^ 5 := by norm_num
  have hxi_hi5 : ((1381356446 : ℝ) / 1000000000) ^ 5 < (50295462 : ℝ) / 10000000 := by norm_num
  have hxi_lo : (50295460 : ℝ) / 10000000 < Real.exp (5 * v3 / Real.pi) := by
    rw [hxi_eq]
    exact lt_trans hxi_lo5 (pow_lt_pow_left₀ hlo (by positivity) (by omega))
  have hxi_hi : Real.exp (5 * v3 / Real.pi) < (50295462 : ℝ) / 10000000 := by
    rw [hxi_eq]
    exact lt_trans (pow_lt_pow_left₀ hhi (le_of_lt (Real.exp_pos _)) (by omega)) hxi_hi5
  have h6_lo : ((50295460 : ℝ) / 10000000) ^ 6 < (Real.exp (5 * v3 / Real.pi)) ^ 6 :=
    pow_lt_pow_left₀ hxi_lo (by positivity) (by omega)
  have h6_hi : (Real.exp (5 * v3 / Real.pi)) ^ 6 < ((50295462 : ℝ) / 10000000) ^ 6 :=
    pow_lt_pow_left₀ hxi_hi (le_of_lt (Real.exp_pos _)) (by omega)
  have h7_lo : ((50295460 : ℝ) / 10000000) ^ 7 < (Real.exp (5 * v3 / Real.pi)) ^ 7 :=
    pow_lt_pow_left₀ hxi_lo (by positivity) (by omega)
  have h7_hi : (Real.exp (5 * v3 / Real.pi)) ^ 7 < ((50295462 : ℝ) / 10000000) ^ 7 :=
    pow_lt_pow_left₀ hxi_hi (le_of_lt (Real.exp_pos _)) (by omega)
  have hq6_lo : (16177 : ℝ) < (7 : ℝ) + ((50295460 : ℝ) / 10000000) ^ 6 -
      2 * ((14252996 : ℝ) / 10000000) ^ 6 := by norm_num
  have hq6_hi : (7 : ℝ) + ((50295462 : ℝ) / 10000000) ^ 6 -
      2 * ((14252996 : ℝ) / 10000000) ^ 6 ≤ (16178 : ℝ) := by norm_num
  have hq7_lo : (81398 : ℝ) < (8 : ℝ) + ((50295460 : ℝ) / 10000000) ^ 7 -
      2 * ((14252996 : ℝ) / 10000000) ^ 7 := by norm_num
  have hq7_hi : (8 : ℝ) + ((50295462 : ℝ) / 10000000) ^ 7 -
      2 * ((14252996 : ℝ) / 10000000) ^ 7 ≤ (81399 : ℝ) := by norm_num
  constructor
  · rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith
  · rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

end KnotVolume
