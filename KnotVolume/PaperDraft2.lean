/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.MainTheorems
public import KnotVolume.HeadlineSpec

import KnotVolume.Tactics

/-!
# Headline Alignment Bundles for `KnotVolume`

Pure-kernel alignment theorems for `KnotVolume`:
- `paper_lem2_tau_bounds` (Lemma 4, `lem:tau-bounds`, 100% unconditional)
- `paper_lem3_critical_lowering` (Lemma 5, `lem:critical-lowering`, 100% unconditional)
- `paper_prop3_kernel_checks` (Proposition 9, `prop:kernel-checks`, 100% unconditional)
- `paper_thm1_tj7_conditional` (legacy configuration-level `t = 7` conditional assembly)
- `paper_thm2_tj8_conditional` / `paper_thm2_tj8_unconditional_census` (Theorem 2, `thm:tj8`,
  conditional knot-inequality assembly assuming diagram-realization and hyperbolic-geometry
  premises, external terminal-expansion `h_terminal` narrowed to the 717-part / 7,092-cell
  survivor table of `Sweep.survivorParts8` / `Sweep.survivorCellGroups8`, and external volume
  enclosures on `Residual8`, composing pure-kernel `prop_t8_first_stage` — and, in the
  unconditional-census wrapper, `tutteCountEight` — inside Lean 4)
-/

@[expose] public section

namespace KnotVolume

open Finset

/-- **Lemma 4 (Draft 2 Lemma 2; `lem:tau-bounds`, 100% unconditional pure-kernel)**:
Bound A, Bound B, rearrangement placement minimization (and Bound A placement corollary),
plus exact integer `N`-th and `p_k`-th root forms on any connected nonempty finite multigraph `H`. -/
theorem paper_lem2_tau_bounds {n t : ℕ} (hn : 0 < n) (H : FinMultigraph n t)
    (hconn : H.ConnectedOn Finset.univ)
    (s : Fin t → EdgeLabel) (S₁ : Finset (Fin t)) :
    (∀ a : Fin t → ℝ, (∀ e ∈ S₁, a e = 1) → (∀ e ∈ S₁ᶜ, 0 < a e) →
      boundAReal H.spanningTrees s S₁ᶜ a ≤ weightedTauReal H.spanningTrees s a ∧
      boundBReal H.spanningTrees s S₁ᶜ a ≤ weightedTauReal H.spanningTrees s a ∧
      (∀ β : Fin t → ℝ, AntivaryOn β a ((S₁ᶜ : Finset (Fin t)) : Set (Fin t)) →
        ∀ σ : Equiv.Perm (Fin t), {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset (Fin t)) : Set (Fin t)) →
          ∏ e ∈ S₁ᶜ, (a e) ^ (β e) ≤ ∏ e ∈ S₁ᶜ, (a (σ e)) ^ (β e)) ∧
      (AntivaryOn (fun e => (edgeActiveCount H.spanningTrees s e : ℝ) / (H.spanningTrees.card : ℝ)) a
          ((S₁ᶜ : Finset (Fin t)) : Set (Fin t)) →
        ∀ σ : Equiv.Perm (Fin t), {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset (Fin t)) : Set (Fin t)) →
          boundAReal H.spanningTrees s S₁ᶜ a ≤ weightedTauReal H.spanningTrees s (a ∘ σ))) ∧
    (∀ (a : Fin t → ℕ) (r : ℕ), (∀ e ∈ S₁, a e = 1) →
      r ^ H.spanningTrees.card ≤ ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount H.spanningTrees s e) →
      H.spanningTrees.card * r ≤ weightedTauNat H.spanningTrees s a) ∧
    (∀ (a : Fin t → ℕ) (r : ℕ → ℕ), (∀ e ∈ S₁, a e = 1) →
      (∀ k ∈ H.spanningTrees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
        (r k) ^ (activeCountClass H.spanningTrees s S₁ᶜ k).card ≤
        ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount (activeCountClass H.spanningTrees s S₁ᶜ k) s e)) →
      ∑ k ∈ H.spanningTrees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
        (activeCountClass H.spanningTrees s S₁ᶜ k).card * r k ≤
        weightedTauNat H.spanningTrees s a) := by
  have hne : H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := H.exists_spanningTree hn hconn
    exact ⟨T, (H.mem_spanningTrees_iff T).mpr hT⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a hS₁ hF_pos
    have hlem := lem_tau_bounds H.spanningTrees hne s S₁ a hS₁ hF_pos
    exact ⟨hlem.1, hlem.2.1, hlem.2.2,
      fun hanti σ hσ => boundA_min_placement_le_tau H.spanningTrees hne s S₁ a hS₁ hF_pos hanti σ hσ⟩
  · intro a r hS₁ hroot
    exact boundA_nat_root_le_tau H.spanningTrees hne s S₁ a r hS₁ hroot
  · intro a r hS₁ hroot
    exact boundB_nat_root_le_tau H.spanningTrees s S₁ a r hS₁ hroot

/-- **Lemma 5 (Draft 2 Lemma 3; `lem:critical-lowering`, 100% unconditional pure-kernel)**:
Multi-affinity of `τ(a)` (with positive linear coefficient `≥ 1` whenever all coordinates are `≥ 1`)
and strict linear monotonicity on any connected, loopless, bridgeless multigraph `H`; Adams BCB
saturation for twist sizes `≥ 5` (`bcbPrinted ≤ bcbUpper`); critical-cell lowering at `c_min = 17`
decrementing only entries `≥ 6` while preserving part/BCB and not increasing `τ` or `2π log τ`;
and explicit crossing-increment cutoff plus finite termination of upward expansion. -/
theorem paper_lem3_critical_lowering {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (hnb : H.HasNoBridges)
    (s : Fin m → EdgeLabel) (S₁ : Finset (Fin m)) (v3 v8 : ℝ) :
    (∀ (a : Fin m → ℕ) (e : Fin m) (x : ℕ),
      weightedTauNat H.spanningTrees s (Function.update a e x) =
      coeffActiveNat H.spanningTrees s a e * x + coeffInactiveNat H.spanningTrees s a e) ∧
    (∀ (a : Fin m → ℕ) (e : Fin m), (∀ j, 1 ≤ a j) →
      1 ≤ coeffActiveNat H.spanningTrees s a e) ∧
    (∀ a b : Fin m → ℕ, (∀ e, 1 ≤ a e) → (∀ e, a e ≤ b e) →
      weightedTauNat H.spanningTrees s a + ∑ e : Fin m, (b e - a e) ≤
        weightedTauNat H.spanningTrees s b) ∧
    (∀ a b : Fin m → ℕ, (∀ e, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) →
      bcbUpper v3 v8 b = bcbUpper v3 v8 a ∧
      bcbPrinted v3 v8 b = bcbPrinted v3 v8 a) ∧
    (∀ a : Fin m → ℕ, bcbPrinted v3 v8 a ≤ bcbUpper v3 v8 a) ∧
    (∀ a : Fin m → ℕ, MatchesPart S₁ a → 17 ≤ ∑ e : Fin m, a e →
      ∃ a₀ : Fin m → ℕ,
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ a e) ∧
        (∀ e, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) ∧
        weightedTauNat H.spanningTrees s a₀ ≤ weightedTauNat H.spanningTrees s a ∧
        2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a₀ : ℝ) ≤
          2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ∧
        bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a ∧
        bcbPrinted v3 v8 a₀ = bcbPrinted v3 v8 a) ∧
    (∀ a₀ : Fin m → ℕ, MatchesPart S₁ a₀ → ∀ B : ℝ,
      (∀ a : Fin m → ℕ, (∀ e, a₀ e ≤ a e) →
        Nat.ceil (Real.exp (B / (2 * Real.pi))) + 1 ≤ ∑ e : Fin m, (a e - a₀ e) →
        B < 2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ)) ∧
      Set.Finite {a : Fin m → ℕ | (∀ e, a₀ e ≤ a e) ∧
        2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ≤ B}) := by
  have hne : H.spanningTrees.Nonempty := by
    obtain ⟨T, hT⟩ := H.exists_spanningTree hn hconn
    exact ⟨T, (H.mem_spanningTrees_iff T).mpr hT⟩
  have hact : ∀ e : Fin m, ∃ T ∈ H.spanningTrees, e ∈ activeSet s T :=
    fun e => H.exists_tree_active hn hconn hloop hnb s e
  refine ⟨fun a e x => weightedTauNat_update_eq H.spanningTrees s a e x,
    fun a e ha => coeffActiveNat_pos H.spanningTrees s a e (hact e) ha,
    fun _ _ ha hle => H.weightedTauNat_add_diff_le hn hconn hloop hnb s ha hle,
    fun a b hmod => ⟨bcbUpper_eq_of_ge_five_mod v3 v8 a b hmod,
      bcbPrinted_eq_of_ge_five_mod v3 v8 a b hmod⟩,
    fun a => bcbPrinted_le_bcbUpper v3 v8 a, ?_, ?_⟩
  · intro a hpart hc
    obtain ⟨a₀, hcrit₀, hle₀, hmod₀⟩ := critical_cell_lowering 17 S₁ a hpart hc
    obtain ⟨htau, hbcbU, hlog⟩ :=
      vol_det_lift_from_lowered H.spanningTrees hne s v3 v8 hcrit₀.1.pos hle₀ hmod₀
    have hbcbP : bcbPrinted v3 v8 a₀ = bcbPrinted v3 v8 a := by
      apply bcbPrinted_eq_of_ge_five_mod
      intro e
      rcases hmod₀ e with heq | ⟨h5, hlt⟩
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, h5⟩
    exact ⟨a₀, hcrit₀, hle₀, hmod₀, htau, hlog, hbcbU, hbcbP⟩
  · intro a₀ hpart₀ B
    exact ⟨upward_expansion_bound H.spanningTrees hne s hact a₀ hpart₀.pos B,
      upward_expansion_finite H.spanningTrees hne s hact a₀ hpart₀.pos B⟩

/-- **Proposition 9 (Draft 2 Proposition 3; `prop:kernel-checks`, 100% unconditional pure-kernel)**:
Complete pure-kernel verification of:
1. Orthoscheme calculus maximization `Λ(θ) + Λ(π/2 - θ) ≤ G`, hemisphere edge count
   `6t - 2 - (d₁ + d₂)` on the admissible domain `2 ≤ d₁, 2 ≤ d₂, d₁ + d₂ ≤ 6t - 2`,
   ABEV Lemma 3.2 algebraic equivalence, conditional nerve implication, and shift identity;
2. Certified enclosures for `G`, `v₈ = 4G`, `v₃` (Dirichlet series), `exp(G/π)`, and
   `exp(v₃/π)`, and all 25 exact nerve thresholds `B_t(D)` for `t ∈ {5, 6, 7, 8}` with
   integer-distance margins `> 0.1389` (`t = 7`) and `> 0.0809` (`t = 8`);
3. General divisibility (`∀ E ≥ 2`) and formula evaluation of Tutte's factorial expression
   `tutteRooted 2..8 = 1, 2, 6, 22, 91, 408, 1938` (separate from the compared map-cardinality
   theorems `tutteCountSeven` and `tutteCountEight`, which prove `rootedPNSCount 7 = 408` and
   `rootedPNSCount 8 = 1938`), plus arithmetic on a recorded 16-entry list of `E = 6`
   automorphism orders whose `12 / a` sum equals `tutteRooted 6 = 91` and breaks equality upon
   dropping the leading entry (arithmetic on the literal list only; does not certify `E = 6`
   map-census completeness or identify the leading entry with `K₄`);
4. General `t`-bond formula and worked 7-bond (`τ = 1,024`, negative control #2) and 8-bond
   (`τ = 1,472`, even) checks;
5. Exact residual witness maps `E7.21` (`24` trees, `τ = 1855, 1845, 1372`, recorded ratio
   `0.5933`, negative control #3), `E8.76` (`35` trees, certified rotation-system involution
   `σ = (0 2)(3 5)(1)(4)`, `τ(U) = τ(W) = 8393`, nerve gap `(0.0203, 0.0204)`, exact 14-interval
   common intersection `[34068064138782110, 34068064138987970]` with attained endpoints lying
   strictly inside mirror interval `W` and largest individual upper endpoint `34068064449046666`
   exceeding `W`'s upper endpoint `34068064139101770`, ratio `0.6001`, negative controls #4–#6),
   and recorded `E8.143` numeral/ratio arithmetic (`Odd 6897`, ratio in `(0.64295, 0.64305)`);
6. 17 arithmetic identities on recorded sweep tallies (`t = 6, 7, 8`), Burton Theorem 5.1
   thresholds (`16,178`, `81,399`) proved directly for Burton's exact algebraic root
   `γ > 0, γ^5 = (γ + 1)^2`, and satisfiability of the configuration-dependent
   `TwistReducedConfig` premises on pointed models. The tally identities check the arithmetic
   of the recorded counts only; the sweep's formal guarantee is the coverage statement of
   `prop_t7_reduction` / `prop_t8_first_stage`, not an exact classification of survivors.
   For every `Λ` satisfying only the normalization `2 * Λ (π / 4) = catalanG`, the last conjunct
   asserts two separately quantified existence claims: there exists a carrier type with its own
   invariant maps, representation relation into `TwistReducedConfig 7`, residual data, and
   distinguished point satisfying the `t = 7` configuration-dependent premises (representation,
   volume-bound, sweep, and residual clauses) of `paper_thm1_tj7_conditional` with the stated
   `t = 7` numerical invariants at the distinguished point, and separately there exists a carrier
   type with its own invariant maps, representation relation into `TwistReducedConfig 8` (including
   `linkComponentCount cfg.toTaitDatum = 1`), residual data, and distinguished point satisfying the
   corresponding `t = 8` configuration-dependent premises with the stated `t = 8` numerical
   invariants at its distinguished point. Neither clause supplies the analytic derivative law
   `HasDerivAt Λ (-log (2 sin u)) u` required by the assembly theorems (which can fail for an
   arbitrary normalized `Λ` such as a constant function; see `KnotVolume/RelabelInv.lean`,
   `lobachevskyFn`, `lobachevskyFn_deriv`, and `lobachevskyFn_pi4` for a concrete `Λ` satisfying
   both analytic requirements). The statement exposes only these two separate existence claims: it
   does not assert that either carrier is finite or a singleton, nor that the representing
   configurations are the `E7.21` / `E8.76` maps. (The proof builds each witness on `Unit` from
   `E7.21` and `E8.76` respectively with their recorded volume upper endpoints, but those are
   properties of the proof term, not of the compared statement.) `TwistReducedConfig` is a weaker
   combinatorial record that does not itself enforce `twistReduced = true`, so these bundles are
   not the premise lists of the headline knot theorems `thm_tj7` and `paper_thm2_tj8_conditional`,
   which separately require `h_twist_reduced`. -/
theorem paper_prop3_kernel_checks :
    (∀ (Λ : ℝ → ℝ),
      (∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) →
      2 * Λ (Real.pi / 4) = catalanG →
      (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), Λ θ + Λ (Real.pi / 2 - θ) ≤ catalanG) ∧
      (∀ (t : ℕ), 2 ≤ t → ∀ (vol : ℝ) (σ : Equiv.Perm (Dart t)), PlanarNonsep σ →
        ∀ (diag : Fin t → Bool) (vStar : NerveEdgeId t) (det : ℕ),
          NervePolyhedronHyp vol σ diag vStar Λ →
          let uv := nerveEdgeEndpoints σ diag vStar
          let D := nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2
          (hemisphereEdges σ diag vStar).card = 6 * t - 2 - D ∧
          vol < 2 * ((6 * t - 2 - D : ℕ) : ℝ) * catalanG ∧
          (nerveThreshold t D < det → vol < 2 * Real.pi * Real.log (det : ℝ)))) ∧
    (∀ t d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ → d₁ + d₂ ≤ 6 * t - 2 →
      6 * t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6 * t - 2 - (d₁ + d₂)) ∧
    (∀ t d₁ d₂ : ℕ,
      ((3 * (t : ℝ) - 4 - (((d₁ : ℝ) - 3) + ((d₂ : ℝ) - 3)) / 2) * (v8 / 2)) =
      ((6 * (t : ℝ) - 2 - ((d₁ : ℝ) + (d₂ : ℝ))) * catalanG)) ∧
    (∀ t D : ℕ, nerveThreshold (t + 1) (D + 6) = nerveThreshold t D) ∧
    ((45798279707 : ℝ) / 50000000000 < catalanG ∧ catalanG < (91596559421 : ℝ) / 100000000000) ∧
    ((45798279707 : ℝ) / 12500000000 < v8 ∧ v8 < (91596559421 : ℝ) / 25000000000) ∧
    ((202988321 : ℝ) / 200000000 < v3 ∧ v3 < (1014941607 : ℝ) / 1000000000) ∧
    ((13385151519 : ℝ) / 10000000000 < Real.exp (catalanG / Real.pi) ∧
      Real.exp (catalanG / Real.pi) < (6692575761 : ℝ) / 5000000000) ∧
    ((1381356442 : ℝ) / 1000000000 < Real.exp (v3 / Real.pi) ∧
      Real.exp (v3 / Real.pi) < (1381356446 : ℝ) / 1000000000) ∧
    (nerveThreshold 5 9 = 254 ∧ nerveThreshold 5 10 = 190 ∧
      nerveThreshold 5 11 = 142 ∧ nerveThreshold 5 12 = 106) ∧
    (nerveThreshold 6 10 = 1093 ∧ nerveThreshold 6 11 = 817 ∧ nerveThreshold 6 12 = 610 ∧
      nerveThreshold 6 13 = 456 ∧ nerveThreshold 6 14 = 340) ∧
    (nerveThreshold 7 10 = 6290 ∧ nerveThreshold 7 11 = 4699 ∧ nerveThreshold 7 12 = 3511 ∧
      nerveThreshold 7 13 = 2623 ∧ nerveThreshold 7 14 = 1959 ∧ nerveThreshold 7 15 = 1464 ∧
      nerveThreshold 7 16 = 1093 ∧
      (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16} : Finset ℕ),
        (1389 : ℝ) / 10000 <
          Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 7 D : ℝ) ∧
        (1389 : ℝ) / 10000 <
          ((nerveThreshold 7 D + 1 : ℕ) : ℝ) - Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi))) ∧
    (nerveThreshold 8 10 = 36177 ∧ nerveThreshold 8 11 = 27028 ∧ nerveThreshold 8 12 = 20192 ∧
      nerveThreshold 8 13 = 15085 ∧ nerveThreshold 8 14 = 11270 ∧ nerveThreshold 8 15 = 8420 ∧
      nerveThreshold 8 16 = 6290 ∧ nerveThreshold 8 17 = 4699 ∧ nerveThreshold 8 18 = 3511 ∧
      (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ),
        (809 : ℝ) / 10000 <
          Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 8 D : ℝ) ∧
        (809 : ℝ) / 10000 <
          ((nerveThreshold 8 D + 1 : ℕ) : ℝ) - Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi))) ∧
    (∀ E : ℕ, 2 ≤ E → E.factorial * (2 * E - 1).factorial ∣ 2 * (3 * E - 3).factorial) ∧
    (tutteRooted 2 = 1 ∧ tutteRooted 3 = 2 ∧ tutteRooted 4 = 6 ∧ tutteRooted 5 = 22 ∧
      tutteRooted 6 = 91 ∧ tutteRooted 7 = 408 ∧ tutteRooted 8 = 1938) ∧
    (let aut6 : List ℕ := [12, 12, 2, 1, 6, 2, 2, 4, 1, 12, 2, 1, 6, 2, 4, 1];
      aut6.length = 16 ∧
      (aut6.map (fun a => 12 / a)).sum = tutteRooted 6 ∧
      (aut6.tail.map (fun a => 12 / a)).sum ≠ tutteRooted 6) ∧
    (∀ (t : ℕ) (a : Fin t → ℕ),
      weightedTauNat (bondGraph t).spanningTrees (fun _ => .path) a =
      ∑ i : Fin t, ∏ j ∈ Finset.univ.erase i, a j) ∧
    ((∑ i : Fin 7, bond7Sizes i) = 17 ∧
      weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 ∧
      bcbUpper v3 v8 bond7Sizes < 2 * Real.pi * Real.log (1024 : ℝ) ∧
      2 * Real.pi * Real.log (1024 : ℝ) < nerveBound catalanG 7 11 ∧
      1024 ≤ nerveThreshold 7 11 ∧
      ¬ (bcbUpper v3 v8 bond7Sizes < Real.pi * Real.log (1024 : ℝ))) ∧
    ((∑ i : Fin 8, bond8Sizes i) = 17 ∧
      weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes = 1472 ∧
      Even (weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes) ∧
      bcbUpper v3 v8 bond8Sizes < 2 * Real.pi * Real.log (1472 : ℝ) ∧
      2 * Real.pi * Real.log (1472 : ℝ) < nerveBound catalanG 8 12 ∧
      1472 ≤ nerveThreshold 8 12) ∧
    (mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] ∧
      mapE7_21.faceSizes = [3, 3, 4, 4] ∧
      5 + mapE7_21.traceFaces.length = 7 + 2 ∧
      mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
      weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] = 1855 ∧
      weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
      weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] = 1372 ∧
      weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] ≠ 1857 ∧
      (59325 : ℝ) / 100000 < (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) ∧
      (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) < (59335 : ℝ) / 100000) ∧
    (mapE8_76.vertexDegrees = [2, 2, 3, 3, 3, 3] ∧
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
      (∃ iv ∈ cert14E8_76_scaled, iv.1 = 34068064138782110) ∧
      (∃ iv ∈ cert14E8_76_scaled, iv.2 = 34068064138987970) ∧
      (∃ iv ∈ cert14E8_76_scaled, iv.2 = 34068064449046666) ∧
      mirrorIntervalE8_76_scaled.1 < 34068064138782110 ∧
      34068064138987970 < mirrorIntervalE8_76_scaled.2 ∧
      ¬ (34068064138782110 + 10000000000000 ≤ mirrorIntervalE8_76_scaled.2) ∧
      (60005 : ℝ) / 100000 < (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) ∧
      (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) < (60015 : ℝ) / 100000) ∧
    (Odd (6897 : ℕ) ∧
      (64295 : ℝ) / 100000 < (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) ∧
      (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) < (64305 : ℝ) / 100000) ∧
    (([13, 45, 49, 105, 125, 125, 125, 225, 729] : List ℕ).sum = 1541 ∧
      36787 + 18026 = 54813 ∧
      182358 + 169163 = 351521 ∧
      351521 + 72 = 351593 ∧
      ([2, 144, 180, 158, 42, 132] : List ℕ).sum = 658 ∧
      ([0, 80, 80, 52, 16, 72] : List ℕ).sum = 300 ∧
      250 + 108 = 358 ∧
      300 + 358 = 658 ∧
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
      413304 + 4494 = 417798) ∧
    (∀ γ : ℝ, 0 < γ → γ ^ 5 = (γ + 1) ^ 2 →
      let ξ : ℝ := Real.exp (5 * v3 / Real.pi);
      (14252995 : ℝ) / 10000000 < γ ∧ γ < (14252997 : ℝ) / 10000000 ∧
      Nat.ceil ((7 : ℝ) + ξ ^ 6 - 2 * γ ^ 6) = 16178 ∧
      Nat.ceil ((8 : ℝ) + ξ ^ 7 - 2 * γ ^ 7) = 81399) ∧
    (∀ (Λ : ℝ → ℝ), 2 * Λ (Real.pi / 4) = catalanG →
      (∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
        (Represents : Knot → TwistReducedConfig 7 → Prop)
        (Residual7 : Set (TwistReducedConfig 7)) (certVolHi : TwistReducedConfig 7 → ℝ)
        (K₀ : Knot),
        twistNumber K₀ = 7 ∧ crossingNumber K₀ = 23 ∧ det K₀ = 1845 ∧
        vol K₀ = (28032822531009273 : ℝ) / 1000000000000000 ∧
        (∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K →
          ∃ cfg : TwistReducedConfig 7,
            Represents K cfg ∧ cfg.crossings = crossingNumber K ∧
            det K = cfg.tau ∧ Odd cfg.tau) ∧
        (∀ (K : Knot) (cfg : TwistReducedConfig 7), Represents K cfg →
          NervePolyhedronHyp (vol K) cfg.σ cfg.diag cfg.nerveEdge Λ ∧
          vol K < bcbUpper v3 v8 cfg.sizes) ∧
        (∀ cfg : TwistReducedConfig 7, (∃ K : Knot, Represents K cfg) →
          17 ≤ cfg.crossings → Odd cfg.tau →
          ∀ a₀ : Fin 7 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ →
            (∀ e, a₀ e ≤ cfg.sizes e) →
            (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
            CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual7) ∧
        (∀ (K : Knot) (cfg : TwistReducedConfig 7), Represents K cfg → cfg ∈ Residual7 →
          vol K ≤ certVolHi cfg) ∧
        (∀ cfg : TwistReducedConfig 7, cfg ∈ Residual7 →
          certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ))) ∧
      (∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
        (Represents : Knot → TwistReducedConfig 8 → Prop)
        (Residual8 : Set (TwistReducedConfig 8)) (certVolHi : TwistReducedConfig 8 → ℝ)
        (K₀ : Knot),
        twistNumber K₀ = 8 ∧ crossingNumber K₀ = 34 ∧ det K₀ = 8393 ∧
        vol K₀ = (3406806413898797 : ℝ) / 100000000000000 ∧
        (∀ K : Knot, twistNumber K = 8 → 17 ≤ crossingNumber K →
          ∃ cfg : TwistReducedConfig 8,
            Represents K cfg ∧ cfg.crossings = crossingNumber K ∧
            det K = cfg.tau ∧ linkComponentCount cfg.toTaitDatum = 1) ∧
        (∀ (K : Knot) (cfg : TwistReducedConfig 8), Represents K cfg →
          NervePolyhedronHyp (vol K) cfg.σ cfg.diag cfg.nerveEdge Λ ∧
          vol K < bcbUpper v3 v8 cfg.sizes) ∧
        (∀ cfg : TwistReducedConfig 8, (∃ K : Knot, Represents K cfg) →
          17 ≤ cfg.crossings → Odd cfg.tau →
          ∀ a₀ : Fin 8 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ →
            (∀ e, a₀ e ≤ cfg.sizes e) →
            (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
            CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual8) ∧
        (∀ (K : Knot) (cfg : TwistReducedConfig 8), Represents K cfg → cfg ∈ Residual8 →
          vol K ≤ certVolHi cfg) ∧
        (∀ cfg : TwistReducedConfig 8, cfg ∈ Residual8 →
          certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ)))) := by
  refine ⟨fun Λ hderiv hpi4 => ⟨orthoscheme_sum_le_catalan Λ hderiv hpi4,
      fun _ ht vol σ hσ diag vStar det hgeo =>
        lem_nerve_bound ht vol σ hσ diag vStar det Λ hderiv hpi4 hgeo⟩,
    fun t d₁ d₂ hd₁ hd₂ _ => hemisphere_edge_count t d₁ d₂ hd₁ hd₂,
    abev_lemma32_equiv,
    nerveThreshold_shift,
    catalanG_bounds,
    v8_bounds,
    v3_bounds,
    exp_catalanG_div_pi_bounds,
    exp_v3_div_pi_bounds,
    nerveThresholds_t5,
    nerveThresholds_t6,
    nerveThresholds_t7_and_margin,
    nerveThresholds_t8_and_margin,
    tutte_dvd_all,
    tutteRooted_values,
    tutte_e6_orbit_sum_and_fault1,
    bondGraph_weightedTau_all_paths,
    worked_7bond_check,
    worked_8bond_check,
    witness_E7_21_complete,
    ?_,
    witness_E8_143_ratio,
    sweep_tallies_exact,
    ?_,
    ?_⟩
  · -- E8.76 complete + exact endpoint attainment on the 14 listed intervals
    rcases witness_E8_76_complete with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      ?_, ?_, ?_, h17, h18, h19, h20, h21⟩
    · exact ⟨(34068064138782110, 34068064138987970), by decide, rfl⟩
    · exact ⟨(34068064138782110, 34068064138987970), by decide, rfl⟩
    · exact ⟨(34068063828723390, 34068064449046666), by decide, rfl⟩
  · -- Burton exact algebraic root γ > 0, γ^5 = (γ + 1)^2
    intro γ hγ_pos hγ_eq
    dsimp only
    have hg_lo : (14252995 : ℝ) / 10000000 < γ := by
      by_contra hle
      push Not at hle
      have hrat : γ / (γ + 1) ≤ ((14252995 : ℝ) / 10000000) / ((14252995 : ℝ) / 10000000 + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have hrat2 : (γ / (γ + 1)) ^ 2 ≤ (((14252995 : ℝ) / 10000000) / ((14252995 : ℝ) / 10000000 + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      have hpow3 : γ ^ 3 ≤ ((14252995 : ℝ) / 10000000) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hγ_pos) hle 3
      have hprod : (γ / (γ + 1)) ^ 2 * γ ^ 3 ≤
          (((14252995 : ℝ) / 10000000) / ((14252995 : ℝ) / 10000000 + 1)) ^ 2 *
            ((14252995 : ℝ) / 10000000) ^ 3 :=
        mul_le_mul hrat2 hpow3 (by positivity) (by positivity)
      have hone : (γ / (γ + 1)) ^ 2 * γ ^ 3 = 1 := by
        rw [div_pow, div_mul_eq_mul_div, ← pow_add, show 2 + 3 = 5 from rfl, hγ_eq,
          div_self (by positivity)]
      have hlt : (((14252995 : ℝ) / 10000000) / ((14252995 : ℝ) / 10000000 + 1)) ^ 2 *
          ((14252995 : ℝ) / 10000000) ^ 3 < 1 := by norm_num
      linarith
    have hg_hi : γ < (14252997 : ℝ) / 10000000 := by
      by_contra hge
      push Not at hge
      have hrat : ((14252997 : ℝ) / 10000000) / ((14252997 : ℝ) / 10000000 + 1) ≤ γ / (γ + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have hrat2 : (((14252997 : ℝ) / 10000000) / ((14252997 : ℝ) / 10000000 + 1)) ^ 2 ≤ (γ / (γ + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      have hpow3 : ((14252997 : ℝ) / 10000000) ^ 3 ≤ γ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hge 3
      have hprod : (((14252997 : ℝ) / 10000000) / ((14252997 : ℝ) / 10000000 + 1)) ^ 2 *
            ((14252997 : ℝ) / 10000000) ^ 3 ≤
          (γ / (γ + 1)) ^ 2 * γ ^ 3 :=
        mul_le_mul hrat2 hpow3 (by positivity) (by positivity)
      have hone : (γ / (γ + 1)) ^ 2 * γ ^ 3 = 1 := by
        rw [div_pow, div_mul_eq_mul_div, ← pow_add, show 2 + 3 = 5 from rfl, hγ_eq,
          div_self (by positivity)]
      have hgt : (1 : ℝ) < (((14252997 : ℝ) / 10000000) / ((14252997 : ℝ) / 10000000 + 1)) ^ 2 *
          ((14252997 : ℝ) / 10000000) ^ 3 := by norm_num
      linarith
    have hxi_eq : Real.exp (5 * v3 / Real.pi) = (Real.exp (v3 / Real.pi)) ^ 5 := by
      rw [mul_div_assoc, ← Real.exp_nat_mul]; push_cast; rfl
    have ⟨hlo, hhi⟩ := exp_v3_div_pi_bounds
    have hxi_lo5 : (50295460 : ℝ) / 10000000 < ((1381356442 : ℝ) / 1000000000) ^ 5 := by norm_num
    have hxi_hi5 : ((1381356446 : ℝ) / 1000000000) ^ 5 < (50295462 : ℝ) / 10000000 := by norm_num
    have hxi_lo : (50295460 : ℝ) / 10000000 < Real.exp (5 * v3 / Real.pi) := by
      rw [hxi_eq]; exact lt_trans hxi_lo5 (pow_lt_pow_left₀ hlo (by positivity) (by omega))
    have hxi_hi : Real.exp (5 * v3 / Real.pi) < (50295462 : ℝ) / 10000000 := by
      rw [hxi_eq]; exact lt_trans (pow_lt_pow_left₀ hhi (le_of_lt (Real.exp_pos _)) (by omega)) hxi_hi5
    have h6_lo : ((50295460 : ℝ) / 10000000) ^ 6 < (Real.exp (5 * v3 / Real.pi)) ^ 6 :=
      pow_lt_pow_left₀ hxi_lo (by positivity) (by omega)
    have h6_hi : (Real.exp (5 * v3 / Real.pi)) ^ 6 < ((50295462 : ℝ) / 10000000) ^ 6 :=
      pow_lt_pow_left₀ hxi_hi (le_of_lt (Real.exp_pos _)) (by omega)
    have h7_lo : ((50295460 : ℝ) / 10000000) ^ 7 < (Real.exp (5 * v3 / Real.pi)) ^ 7 :=
      pow_lt_pow_left₀ hxi_lo (by positivity) (by omega)
    have h7_hi : (Real.exp (5 * v3 / Real.pi)) ^ 7 < ((50295462 : ℝ) / 10000000) ^ 7 :=
      pow_lt_pow_left₀ hxi_hi (le_of_lt (Real.exp_pos _)) (by omega)
    have hg6_lo : ((14252995 : ℝ) / 10000000) ^ 6 < γ ^ 6 :=
      pow_lt_pow_left₀ hg_lo (by positivity) (by omega)
    have hg6_hi : γ ^ 6 < ((14252997 : ℝ) / 10000000) ^ 6 :=
      pow_lt_pow_left₀ hg_hi (le_of_lt hγ_pos) (by omega)
    have hg7_lo : ((14252995 : ℝ) / 10000000) ^ 7 < γ ^ 7 :=
      pow_lt_pow_left₀ hg_lo (by positivity) (by omega)
    have hg7_hi : γ ^ 7 < ((14252997 : ℝ) / 10000000) ^ 7 :=
      pow_lt_pow_left₀ hg_hi (le_of_lt hγ_pos) (by omega)
    have hq6_lo : (16177 : ℝ) < (7 : ℝ) + ((50295460 : ℝ) / 10000000) ^ 6 -
        2 * ((14252997 : ℝ) / 10000000) ^ 6 := by norm_num
    have hq6_hi : (7 : ℝ) + ((50295462 : ℝ) / 10000000) ^ 6 -
        2 * ((14252995 : ℝ) / 10000000) ^ 6 ≤ (16178 : ℝ) := by norm_num
    have hq7_lo : (81398 : ℝ) < (8 : ℝ) + ((50295460 : ℝ) / 10000000) ^ 7 -
        2 * ((14252997 : ℝ) / 10000000) ^ 7 := by norm_num
    have hq7_hi : (8 : ℝ) + ((50295462 : ℝ) / 10000000) ^ 7 -
        2 * ((14252995 : ℝ) / 10000000) ^ 7 ≤ (81399 : ℝ) := by norm_num
    refine ⟨hg_lo, hg_hi, ?_, ?_⟩
    · rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
    · rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
  · -- Simultaneous global satisfiability models for Theorems 1 (E7.21) and 2 (E8.76)
    intro Λ hpi4
    constructor
    · have h7 := external_hypotheses_nonvacuous Λ hpi4
      have hcross7 : configE7_21_closest.crossings = 23 := by
        unfold TwistReducedConfig.crossings configE7_21_closest; decide
      have htau7 : configE7_21_closest.tau = 1845 := witness_E7_21_complete.2.2.2.2.2.1
      refine ⟨Unit, fun _ => 7, fun _ => 23, fun _ => 1845,
        fun _ => (28032822531009273 : ℝ) / 1000000000000000,
        fun _ cfg => cfg = configE7_21_closest,
        {configE7_21_closest},
        fun _ => (28032822531009273 : ℝ) / 1000000000000000,
        (), rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _
        exact ⟨configE7_21_closest, rfl, hcross7, htau7.symm, htau7.symm ▸ ⟨922, rfl⟩⟩
      · intro _ cfg hrep
        subst hrep
        exact ⟨h7.2.1.nerve_polyhedron, h7.2.1.adams_bcb⟩
      · intro cfg hrep _ _ _ _ _ _
        rcases hrep with ⟨_, hcfg⟩
        exact Or.inr (Or.inr hcfg)
      · intro _ _ _ _
        exact le_rfl
      · intro cfg hmem
        have hcfg : cfg = configE7_21_closest := hmem
        subst hcfg
        rw [htau7]
        exact h7.2.2
    · have hstep : ∀ (T : Finset (Fin 8)) (e : Fin 8) (a b : Fin 6), e ∈ T →
          ((mapE8_76.toMultigraph.endpoints e).1 = a ∧ (mapE8_76.toMultigraph.endpoints e).2 = b) ∨
          ((mapE8_76.toMultigraph.endpoints e).1 = b ∧ (mapE8_76.toMultigraph.endpoints e).2 = a) →
          Relation.ReflTransGen (mapE8_76.toMultigraph.adjOn T) a b :=
        fun T e a b he h => Relation.ReflTransGen.single ⟨e, he, h⟩
      have hconn_of_zero : ∀ T : Finset (Fin 8),
          (∀ x : Fin 6, Relation.ReflTransGen (mapE8_76.toMultigraph.adjOn T) x 0) →
          mapE8_76.toMultigraph.ConnectedOn T :=
        fun T h0 u v => (h0 u).trans (mapE8_76.toMultigraph.reach_symm T (h0 v))
      let T1 : Finset (Fin 8) := {1, 2, 3, 4, 5}
      let T2 : Finset (Fin 8) := {0, 3, 5, 6, 7}
      let T3 : Finset (Fin 8) := {0, 1, 2, 4, 7}
      have hT1 : mapE8_76.toMultigraph.ConnectedOn T1 := by
        apply hconn_of_zero; intro x
        have h10 := hstep T1 1 1 0 (by decide) (by decide)
        have h21 := hstep T1 2 2 1 (by decide) (by decide)
        have h32 := hstep T1 3 3 2 (by decide) (by decide)
        have h43 := hstep T1 4 4 3 (by decide) (by decide)
        have h54 := hstep T1 5 5 4 (by decide) (by decide)
        fin_cases x
        · exact .refl
        · exact h10
        · exact h21.trans h10
        · exact h32.trans (h21.trans h10)
        · exact h43.trans (h32.trans (h21.trans h10))
        · exact h54.trans (h43.trans (h32.trans (h21.trans h10)))
      have hT2 : mapE8_76.toMultigraph.ConnectedOn T2 := by
        apply hconn_of_zero; intro x
        have h50 := hstep T2 0 5 0 (by decide) (by decide)
        have h45 := hstep T2 5 4 5 (by decide) (by decide)
        have h14 := hstep T2 7 1 4 (by decide) (by decide)
        have h20 := hstep T2 6 2 0 (by decide) (by decide)
        have h32 := hstep T2 3 3 2 (by decide) (by decide)
        fin_cases x
        · exact .refl
        · exact h14.trans (h45.trans h50)
        · exact h20
        · exact h32.trans h20
        · exact h45.trans h50
        · exact h50
      have hT3 : mapE8_76.toMultigraph.ConnectedOn T3 := by
        apply hconn_of_zero; intro x
        have h50 := hstep T3 0 5 0 (by decide) (by decide)
        have h10 := hstep T3 1 1 0 (by decide) (by decide)
        have h21 := hstep T3 2 2 1 (by decide) (by decide)
        have h41 := hstep T3 7 4 1 (by decide) (by decide)
        have h34 := hstep T3 4 3 4 (by decide) (by decide)
        fin_cases x
        · exact .refl
        · exact h10
        · exact h21.trans h10
        · exact h34.trans (h41.trans h10)
        · exact h41.trans h10
        · exact h50
      let cfg8 : TwistReducedConfig 8 := {
        nVerts := 6
        nVerts_pos := by omega
        H := mapE8_76.toMultigraph
        connected := mapE8_76.toMultigraph.connectedOn_mono (by decide) hT1
        loopless := fun e => by fin_cases e <;> decide
        bridgeless := fun e => by
          fin_cases e
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT1
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT2
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT2
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT3
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT2
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT3
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT1
          · exact mapE8_76.toMultigraph.connectedOn_mono (by decide) hT1
        σ := permE8_76
        planar := by unfold PlanarNonsep; decide +kernel
        trees_eq := spanningTrees_eq_mapTrees_of_iso mapE8_76.toMultigraph permE8_76
          ![0, 3, 4, 6, 8, 1]
          (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        lab := labE8_ppppbbpp
        S₁ := ∅
        sizes := sizesE8_76_U
        matchesPart := ⟨by simp, by intro e _; fin_cases e <;> decide⟩
        diag := fun e => decide (labE8_ppppbbpp e = .bundle)
        compatDiag := fun _ _ => rfl
        nerveEdge := .inr 0
      }
      have hcross8 : cfg8.crossings = 34 := by
        unfold TwistReducedConfig.crossings; dsimp only [cfg8, sizesE8_76_U]; decide
      have htau8 : cfg8.tau = 8393 := witness_E8_76_complete.2.2.2.2.2.2.2.2.2.1
      have ⟨hGlo, _⟩ := catalanG_bounds
      have ⟨hv3lo, _⟩ := v3_bounds
      have ⟨hllo8, _⟩ := log_8393_bounds
      have hplo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
      have hcard31 : (hemisphereEdges cfg8.σ cfg8.diag cfg8.nerveEdge).card = 31 := by
        have h := hemisphereEdges_card (by omega) cfg8.σ cfg8.planar cfg8.diag cfg8.nerveEdge
        have hd : nerveDeg cfg8.σ cfg8.diag (nerveEdgeEndpoints cfg8.σ cfg8.diag cfg8.nerveEdge).1 +
            nerveDeg cfg8.σ cfg8.diag (nerveEdgeEndpoints cfg8.σ cfg8.diag cfg8.nerveEdge).2 = 15 := by
          dsimp only [cfg8]; decide +kernel
        omega
      have hnerve8 : NervePolyhedronHyp ((3406806413898797 : ℝ) / 100000000000000)
          cfg8.σ cfg8.diag cfg8.nerveEdge Λ := {
        exists_polyhedron := ⟨31 * catalanG, fun _ => Real.pi / 4, by linarith,
          fun _ _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          by
            have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
            simp only [hsub, ← two_mul, hpi4, Finset.sum_const, nsmul_eq_mul, hcard31]
            norm_num⟩
      }
      have hbcb8 : ((3406806413898797 : ℝ) / 100000000000000) < bcbUpper v3 v8 cfg8.sizes := by
        have hmax8 : maxTwist sizesE8_76_U = 7 := by unfold sizesE8_76_U; decide
        have hbcb_eq : bcbUpper v3 v8 cfg8.sizes =
            42 * v3 + (7855 : ℝ) / 1000 + 2 * ((92376 : ℝ) / 10000) - (12110 : ℝ) / 1000 := by
          dsimp only [cfg8, bcbUpper]
          rw [hmax8, Fin.sum_univ_eight]
          simp only [sizesE8_76_U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            bcbWeightCons, bcbCutCons]
          ring
        rw [hbcb_eq]
        linarith
      have hlt8 : ((3406806413898797 : ℝ) / 100000000000000) < 2 * Real.pi * Real.log (8393 : ℝ) := by
        have hprod : (2 : ℝ) * 3.14159265358979323846 * ((564697 : ℝ) / 62500) <
            2 * Real.pi * Real.log (8393 : ℝ) := by
          have h1 : (2 : ℝ) * 3.14159265358979323846 < 2 * Real.pi := by linarith
          exact mul_lt_mul'' h1 hllo8 (by positivity) (by positivity)
        linarith
      refine ⟨Unit, fun _ => 8, fun _ => 34, fun _ => 8393,
        fun _ => (3406806413898797 : ℝ) / 100000000000000,
        fun _ cfg => cfg = cfg8,
        {cfg8},
        fun _ => (3406806413898797 : ℝ) / 100000000000000,
        (), rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _
        have hodd8 : Odd cfg8.tau := htau8.symm ▸ ⟨4196, rfl⟩
        have hknot8 : linkComponentCount cfg8.toTaitDatum = 1 :=
          (odd_tau_iff_linkComponentCount_eq_one (by omega) cfg8.toTaitDatum cfg8.planar).mp
            (cfg8.toTaitDatum_tau.symm ▸ hodd8)
        exact ⟨cfg8, rfl, hcross8, htau8.symm, hknot8⟩
      · intro _ cfg hrep
        subst hrep
        exact ⟨hnerve8, hbcb8⟩
      · intro cfg hrep _ _ _ _ _ _
        rcases hrep with ⟨_, hcfg⟩
        exact Or.inr (Or.inr hcfg)
      · intro _ _ _ _
        exact le_rfl
      · intro cfg hmem
        have hcfg : cfg = cfg8 := hmem
        subst hcfg
        rw [htau8]
        exact hlt8

/-- **Draft 2 Theorem 1 (`thm:tj7`, `lean_plus_cert`)**:
On any abstract carrier `Knot` with invariant maps `(twistNumber, crossingNumber, det, vol)` and
representation relation `Represents : Knot → TwistReducedConfig 7 → Prop`, every `K : Knot` with
`twistNumber K = 7` and `17 ≤ crossingNumber K` satisfies `vol K < 2π log (det K)`, given:
1. Lobachevsky's function `Λ` with `Λ'(u) = -log(2 sin u)` on `(0, π/2)` and `2Λ(π/4) = G`;
2. Atlas representation (`hatlas`: Menasco + Lackenby 2004 + FKP 2008 + Stoimenow 2007);
3. Published volume bounds on represented pairs (`hbds`: FKP 2019 + Lackenby 2004 + Atkinson 2009 /
   ABEV 2023 + Adams 2017 Thm. 3.1);
4. Elimination sweep coverage on represented configurations (`hsweep`);
5. External SnapPy volume enclosure soundness on represented residual pairs (`hsnappy_enclose`)
   separated from the numerical upper-end comparison on `certVolHi` (`hsnappy_bound`).
Satisfiability of the configuration-dependent premises (for any `Λ` with `2 * Λ (π / 4) = G`;
see `KnotVolume/RelabelInv.lean` for `lobachevskyFn` satisfying both analytic requirements) on a
pointed model (no finiteness or specific-configuration claim) is proved in
`paper_prop3_kernel_checks`. -/
theorem paper_thm1_tj7_conditional {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ)
    (vol : Knot → ℝ)
    (Represents : Knot → TwistReducedConfig 7 → Prop)
    (Λ : ℝ → ℝ)
    (Residual7 : Set (TwistReducedConfig 7))
    (certVolHi : TwistReducedConfig 7 → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K →
      ∃ cfg : TwistReducedConfig 7,
        Represents K cfg ∧ cfg.crossings = crossingNumber K ∧
        det K = cfg.tau ∧ Odd cfg.tau)
    (hbds : ∀ (K : Knot) (cfg : TwistReducedConfig 7),
      Represents K cfg →
      NervePolyhedronHyp (vol K) cfg.σ cfg.diag cfg.nerveEdge Λ ∧
      vol K < bcbUpper v3 v8 cfg.sizes)
    (hsweep : ∀ cfg : TwistReducedConfig 7,
      (∃ K : Knot, Represents K cfg) →
      17 ≤ cfg.crossings → Odd cfg.tau →
      ∀ a₀ : Fin 7 → ℕ,
        IsCriticalCell 17 cfg.S₁ a₀ →
        (∀ e, a₀ e ≤ cfg.sizes e) →
        (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
        CriticalCellDecidedByBounds cfg a₀ ∨
        RowDecidedInExpansion cfg ∨
        cfg ∈ Residual7)
    (hsnappy_enclose : ∀ (K : Knot) (cfg : TwistReducedConfig 7),
      Represents K cfg → cfg ∈ Residual7 → vol K ≤ certVolHi cfg)
    (hsnappy_bound : ∀ cfg : TwistReducedConfig 7,
      cfg ∈ Residual7 → certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ)) :
    ∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  intro K ht hc
  obtain ⟨cfg, hrep, hcross, hdet, hodd⟩ := hatlas K ht hc
  let Krec : AlternatingHyperbolicKnot :=
    ⟨twistNumber K, crossingNumber K, vol K, det K, hdet.symm ▸ hodd⟩
  have hbds' : PublishedVolumeBoundsHyp 7 Λ Krec cfg :=
    let h := hbds K cfg hrep
    ⟨h.1, h.2⟩
  have hcfg_c : 17 ≤ cfg.crossings := hcross.symm ▸ hc
  obtain ⟨a₀, hcrit₀, hle₀, hmod₀⟩ :=
    critical_cell_lowering 17 cfg.S₁ cfg.sizes cfg.matchesPart hcfg_c
  rcases hsweep cfg ⟨K, hrep⟩ hcfg_c hodd a₀ hcrit₀ hle₀ hmod₀ with hcell | hrow | hres
  · exact vol_det_of_criticalCellDecided Λ hderiv hpi4 Krec cfg hdet hbds'
      a₀ hcrit₀ hle₀ hmod₀ hcell
  · exact vol_det_of_rowDecided Λ hderiv hpi4 Krec cfg hdet hbds' hrow
  · have h1 := hsnappy_enclose K cfg hrep hres
    have h2 := hsnappy_bound cfg hres
    rw [hdet]
    exact lt_of_le_of_lt h1 h2

/-- **Conditional Theorem 2 (`thm:tj8`, pure-kernel first-stage composition + narrowed terminal
certificate)**: Conditional on the disclosed diagram-realization premises
(`h_diagram`..`h_mirror_cross`), hyperbolic-geometry premises (`h_dehn`, `h_decomp`, atomic
orthoscheme bound `h_ortho` over `hemisphereEdges`, Adams's bigon-chain bound `h_adams`),
Tutte's 8-edge global rooted-map count `TutteCountEight`, the external terminal-expansion
premise `h_terminal` narrowed to the recorded 717-part / 7,092-cell survivor table
(`Sweep.survivorParts8` / `Sweep.survivorCellGroups8`), and the separated external SnapPy
volume-enclosure (`hsnappy_enclose`) and upper-end comparison (`hsnappy_bound`) premises on
`Residual8`, every `K` with `twistNumber K = 8` and `17 ≤ crossingNumber K` satisfies
`vol K < 2π log (det K)`. Inside the Lean 4 kernel, `prop_t8_first_stage` transports any realized
8-edge Tait datum to one of the 62 canonical class maps (`Sweep.rep8Tables`) via `h_relabel`,
`h_dual`, and `h_mirror`, derives `Odd X'.tau` from `linkComponentCount X' = 1` via
`odd_tau_iff_linkComponentCount_eq_one`, and discharges the nerve-bound and Adams bigon-chain
branches outside the recorded survivor table. -/
theorem paper_thm2_tj8_conditional {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
    (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
    (Residual8 : Set (TaitDatum 8)) (certVolHi : TaitDatum 8 → ℝ)
    (h_terminal : ∀ K X, Realizes K X → ∀ i < 62,
      MatchesRepTable8 i X.σ ∧ 17 ≤ X.crossings ∧ Odd X.tau →
      ∀ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧
          (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
        ∀ p ∈ Sweep.survivorParts8,
          p.1 = i ∧
          p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
          ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) →
            (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
              ∃ vStar : NerveEdgeId 8,
                let uv := nerveEdgeEndpoints X.σ diag vStar
                let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
                (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
                nerveThreshold 8 D < X.tau) ∨
            bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
            X ∈ Residual8)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (h_diagram : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
    (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ)
    (h_size_pos : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
    (h_one_bundle : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
    (h_twist_reduced : ∀ K X, Realizes K X →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
    (h_crossings : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
    (h_det : ∀ K X, Realizes K X → det K = X.tau)
    (h_knot : ∀ K X, Realizes K X → linkComponentCount X = 1)
    (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
    (h_dual : ∀ K X, Realizes K X → Realizes K X.dual)
    (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
    (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K)
    (h_mirror_det : ∀ K, det (mirrorKnot K) = det K)
    (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
    (h_dehn : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
    (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
      augVol K X diag = 2 * polyVol K X diag)
    (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag →
      ∀ vStar : NerveEdgeId 8,
        ∃ θ : PolyEdge 8 → ℝ,
          (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
          polyVol K X diag ≤
            ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
    (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
    (h_tutte : TutteCountEight)
    (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X)
    (hsnappy_bound : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)) :
    ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  intro K ht hc
  obtain ⟨X, hX⟩ := h_diagram K ht
  obtain ⟨⟨i, hi, op, hop, f, hf, σ', hσ', hconj⟩, hstage2⟩ :=
    prop_t8_first_stage h_tutte X.σ (h_planar K X hX)
  have hX₁ : Realizes K (X.relabel f) := h_relabel K X f hf hX
  have hσ₁ : (X.relabel f).σ = classOp op σ' := hconj
  have htrans : ∃ K₂ X₂, Realizes K₂ X₂ ∧ X₂.σ = σ' ∧ vol K₂ = vol K ∧
      det K₂ = det K ∧ crossingNumber K₂ = crossingNumber K := by
    interval_cases op
    · exact ⟨K, X.relabel f, hX₁, hσ₁, rfl, rfl, rfl⟩
    · refine ⟨K, (X.relabel f).dual, h_dual K (X.relabel f) hX₁, ?_, rfl, rfl, rfl⟩
      show dualPerm (X.relabel f).σ = σ'
      rw [hσ₁]
      exact dualPerm_dualPerm σ'
    · refine ⟨mirrorKnot K, (X.relabel f).mirror, h_mirror K (X.relabel f) hX₁, ?_,
        h_mirror_vol K, h_mirror_det K, h_mirror_cross K⟩
      show mirrorPerm (X.relabel f).σ = σ'
      rw [hσ₁]
      exact mirrorPerm_mirrorPerm σ'
    · refine ⟨mirrorKnot K, (X.relabel f).mirror.dual,
        h_dual _ _ (h_mirror K (X.relabel f) hX₁), ?_,
        h_mirror_vol K, h_mirror_det K, h_mirror_cross K⟩
      show dualPerm (mirrorPerm (X.relabel f).σ) = σ'
      rw [hσ₁]
      show dualPerm (mirrorPerm (mirrorPerm (dualPerm σ'))) = σ'
      rw [mirrorPerm_mirrorPerm, dualPerm_dualPerm]
  obtain ⟨K₂, X₂, hX₂, hσ₂eq, hvol, hdet, hcn⟩ := htrans
  rw [← hvol, ← hdet]
  have hσ₂ : MatchesRepTable8 i X₂.σ := by
    rw [hσ₂eq]
    exact hσ'
  have hc₂ : 17 ≤ X₂.crossings := by
    rw [← h_crossings K₂ X₂ hX₂, hcn]
    exact hc
  have hdet₂ : det K₂ = X₂.tau := h_det K₂ X₂ hX₂
  have hplanar₂ : PlanarNonsep X₂.σ := h_planar K₂ X₂ hX₂
  have hodd₂ : Odd X₂.tau :=
    (odd_tau_iff_linkComponentCount_eq_one (by omega) X₂ hplanar₂).2 (h_knot K₂ X₂ hX₂)
  have h_nerve_elim :
      (∃ diag : Fin 8 → Bool, CompatibleDiag X₂ diag ∧
        ∃ vStar : NerveEdgeId 8,
          let uv := nerveEdgeEndpoints X₂.σ diag vStar
          let D := nerveDeg X₂.σ diag uv.1 + nerveDeg X₂.σ diag uv.2
          (hemisphereEdges X₂.σ diag vStar).card = 6 * 8 - 2 - D ∧
          nerveThreshold 8 D < X₂.tau) →
      vol K₂ < 2 * Real.pi * Real.log (det K₂ : ℝ) := by
    rintro ⟨diag, hdiag, vStar, _, hnt⟩
    have hgeo : NervePolyhedronHyp (vol K₂) X₂.σ diag vStar Λ := by
      obtain ⟨θ, hθ, hP⟩ := h_ortho K₂ X₂ diag hX₂ hdiag vStar
      refine ⟨polyVol K₂ X₂ diag, θ, ?_, hθ, hP⟩
      rw [← h_decomp K₂ X₂ diag hX₂ hdiag]
      exact h_dehn K₂ X₂ diag hX₂ hdiag
    have hnerve := lem_nerve_bound (by omega) (vol K₂) X₂.σ hplanar₂ diag vStar (det K₂) Λ
      hderiv hpi4 hgeo
    exact hnerve.2.2 (by rw [hdet₂]; exact hnt)
  rcases hstage2 i hi X₂ hσ₂ (h_size_pos K₂ X₂ hX₂) (h_one_bundle K₂ X₂ hX₂)
      (h_twist_reduced K₂ X₂ hX₂) hc₂ with hN | hB | hS
  · exact h_nerve_elim hN
  · rw [hdet₂]
    exact (h_adams K₂ X₂ hX₂).trans hB
  · obtain ⟨a₀, hcrit, hle, hmod, p, hp_mem, hp1, hp2, hp3, cell, hcell_mem, hperm⟩ := hS
    rcases h_terminal K₂ X₂ hX₂ i hi ⟨hσ₂, hc₂, hodd₂⟩ a₀ ⟨hcrit, hle, hmod⟩ p hp_mem
        ⟨hp1, hp2, hp3⟩ cell hcell_mem hperm with hN' | hB' | hres
    · exact h_nerve_elim hN'
    · rw [hdet₂]
      exact (h_adams K₂ X₂ hX₂).trans hB'
    · rw [hdet₂]
      exact lt_of_le_of_lt (hsnappy_enclose K₂ X₂ hX₂ hres) (hsnappy_bound X₂ hres)

/-- **Conditional Theorem 2 (`thm:tj8`) with unconditional 8-edge rooted-map census**:
Discharges `TutteCountEight` inside the Lean 4 kernel via `tutteCountEight`; assuming the
disclosed diagram-realization and hyperbolic-geometry premises (`h_diagram`..`h_adams`), the
external terminal-expansion premise `h_terminal` on the recorded 717-part / 7,092-cell survivor
table, and the separated external volume-enclosure (`hsnappy_enclose`) and upper-end comparison
(`hsnappy_bound`) premises on `Residual8`, derives `vol K < 2π log (det K)` for every `K` with
`twistNumber K = 8` and `17 ≤ crossingNumber K`. -/
theorem paper_thm2_tj8_unconditional_census {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
    (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
    (Residual8 : Set (TaitDatum 8)) (certVolHi : TaitDatum 8 → ℝ)
    (h_terminal : ∀ K X, Realizes K X → ∀ i < 62,
      MatchesRepTable8 i X.σ ∧ 17 ≤ X.crossings ∧ Odd X.tau →
      ∀ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧
          (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
        ∀ p ∈ Sweep.survivorParts8,
          p.1 = i ∧
          p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) →
          ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) →
            (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
              ∃ vStar : NerveEdgeId 8,
                let uv := nerveEdgeEndpoints X.σ diag vStar
                let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
                (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧ nerveThreshold 8 D < X.tau) ∨
            bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨ X ∈ Residual8)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (h_diagram : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X)
    (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ)
    (h_size_pos : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e)
    (h_one_bundle : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle)
    (h_twist_reduced : ∀ K X, Realizes K X →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true)
    (h_crossings : ∀ K X, Realizes K X → crossingNumber K = X.crossings)
    (h_det : ∀ K X, Realizes K X → det K = X.tau)
    (h_knot : ∀ K X, Realizes K X → linkComponentCount X = 1)
    (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f))
    (h_dual : ∀ K X, Realizes K X → Realizes K X.dual)
    (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror)
    (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K)
    (h_mirror_det : ∀ K, det (mirrorKnot K) = det K)
    (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K)
    (h_dehn : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag)
    (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag → augVol K X diag = 2 * polyVol K X diag)
    (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag → ∀ vStar : NerveEdgeId 8,
      ∃ θ : PolyEdge 8 → ℝ,
        (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
        polyVol K X diag ≤ ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
    (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
    (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X)
    (hsnappy_bound : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)) :
    ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) :=
  paper_thm2_tj8_conditional twistNumber crossingNumber det vol Realizes mirrorKnot augVol polyVol
    Λ Residual8 certVolHi h_terminal hderiv hpi4 h_diagram h_planar h_size_pos h_one_bundle
    h_twist_reduced h_crossings h_det h_knot h_relabel h_dual h_mirror h_mirror_vol h_mirror_det
    h_mirror_cross h_dehn h_decomp h_ortho h_adams tutteCountEight hsnappy_enclose hsnappy_bound

end KnotVolume
