/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.PlaneMaps

import KnotVolume.Tactics

/-!
# Combinatorial Nerve Polyhedron, Hemisphere Edge Count, Twist-Reduced Admissibility, and Determinant Parity

Pure-kernel combinatorial foundations on rotation systems `σ : Equiv.Perm (Dart E)`:

1. **Permutation orbit theory** (`permOrbitCount`, `permOrbitCount_mul_swap`): multiplying any
   permutation by a transposition `(x y)` splits one orbit into two when `x, y` share an orbit
   and merges two orbits into one otherwise.
2. **Nonseparable planar map structure** (`PlanarNonsep σ`, `2 ≤ E`): proves that `σ` has no
   loops, no degree-1 vertices, no 1-gon faces, and no bridges (dual loops: `faceOf σ (e, F) ≠
   faceOf σ (e, T)`).
3. **Exact combinatorial hemisphere-edge incidence count** (`hemisphereEdges_card`): defines the
   finite combinatorial incidence set `hemisphereEdges σ diag vStar ⊆ PolyEdge E` from
   `PlanarNonsep σ` (interpreted externally as the non-vertical edges of the `6E`-edge
   right-angled ideal polyhedron `P(σ, diag)` coned from ideal vertex `vStar`; Lean neither
   constructs the geometric polyhedron nor proves the geometric edge correspondence), and proves
   `(hemisphereEdges σ diag vStar).card = 6 * E - 2 - (nerveDeg σ diag u + nerveDeg σ diag v)`
   together with `2 ≤ d₁`, `2 ≤ d₂`, and `d₁ + d₂ ≤ 6 * E - 2`.
4. **Twist-reduced admissibility** (`admissible_of_twistReduced`): proves `Admissible X`
   (including `forcedMerge = false` and `∀ e, minimumSize ≤ X.size`) from `PlanarNonsep X.σ`,
   `1 ≤ X.size e`, single-crossing bundle convention, and Lackenby's twist-reducedness
   (`twistReduced = true`).
5. **Determinant parity from medial link components** (`odd_tau_iff_linkComponentCount_eq_one`):
   proves `Odd X.tau ↔ linkComponentCount X = 1` for every planar Tait datum `X` via the
   deletion–contraction parity recursion on `EdgeState` and the spanning-tree characterization
   of single-cycle boundary walks on genus-0 maps.
-/

@[expose] public section

namespace KnotVolume

open Finset

/-! ### 1. Permutation Orbit Theory and Transposition Splitting -/

section PermOrbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two elements lie in the same orbit of a permutation `π` if one is a natural iterate of the
other. -/
def SameOrbit (π : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℕ, π^[k] x = y

omit [DecidableEq α] in
theorem perm_iter_lt_card_gen (π : Equiv.Perm α) (x : α) (k : ℕ) :
    ∃ m < Fintype.card α, π^[m] x = π^[k] x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < Fintype.card α
    · exact ⟨k, hk, rfl⟩
    · have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card α + 1) => π^[r.val] x) hlt
      wlog hlt' : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      have hper : π^[j.val - i.val] x = x := by
        have hcomp : π^[i.val] (π^[j.val - i.val] x) = π^[i.val] x := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt')]
          exact heq.symm
        exact (π.bijective.iterate i.val).injective hcomp
      have hkle : j.val - i.val ≤ k := by omega
      have hred : π^[k - (j.val - i.val)] x = π^[k] x := by
        calc π^[k - (j.val - i.val)] x
            = π^[k - (j.val - i.val)] (π^[j.val - i.val] x) := by rw [hper]
          _ = π^[k] x := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkle]
      obtain ⟨m, hm, hmeq⟩ := ih (k - (j.val - i.val)) (by omega)
      exact ⟨m, hm, hmeq.trans hred⟩

omit [DecidableEq α] in
theorem perm_exists_pos_period (π : Equiv.Perm α) (x : α) :
    ∃ p > 0, π^[p] x = x := by
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card α + 1) => π^[r.val] x) hlt
  by_cases h : i.val < j.val
  · refine ⟨j.val - i.val, by omega, ?_⟩
    exact (π.bijective.iterate i.val).injective (by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt h)]; exact heq.symm)
  · refine ⟨i.val - j.val, by omega, ?_⟩
    exact (π.bijective.iterate j.val).injective (by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]; exact heq)

omit [Fintype α] [DecidableEq α] in
theorem sameOrbit_refl (π : Equiv.Perm α) (x : α) : SameOrbit π x x := ⟨0, rfl⟩

omit [DecidableEq α] in
theorem sameOrbit_symm {π : Equiv.Perm α} {x y : α} (h : SameOrbit π x y) : SameOrbit π y x := by
  rcases h with ⟨k, hk⟩
  obtain ⟨p, hp, hpx⟩ := perm_exists_pos_period π x
  have hmul : ∀ q, π^[q * p] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpx, ih]
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith)]
  exact hmul (k + 1)

omit [Fintype α] [DecidableEq α] in
theorem sameOrbit_trans {π : Equiv.Perm α} {x y z : α}
    (h1 : SameOrbit π x y) (h2 : SameOrbit π y z) : SameOrbit π x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

/-- Setoid partitioning `α` into the orbits of `π`. -/
def permOrbitSetoid (π : Equiv.Perm α) : Setoid α where
  r := SameOrbit π
  iseqv := ⟨sameOrbit_refl π, sameOrbit_symm, sameOrbit_trans⟩

/-- Number of orbits (cycles) of a permutation `π` on a finite type `α`. -/
noncomputable def permOrbitCount (π : Equiv.Perm α) : ℕ :=
  letI := Classical.decRel (permOrbitSetoid π).r
  Fintype.card (Quotient (permOrbitSetoid π))

omit [DecidableEq α] in
theorem permOrbitCount_eq_card_quotient (π : Equiv.Perm α)
    [DecidableRel (permOrbitSetoid π).r] :
    permOrbitCount π = Fintype.card (Quotient (permOrbitSetoid π)) := by
  unfold permOrbitCount
  convert rfl

private theorem card_subtype_ne_add_one {β : Type*} [Fintype β] [DecidableEq β] (b : β) :
    Fintype.card {x : β // x ≠ b} + 1 = Fintype.card β := by
  let eq1 : {x : β // x ≠ b} ⊕ Unit ≃ β :=
    { toFun := Sum.elim Subtype.val (fun _ => b)
      invFun := fun x => if h : x = b then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := fun s => by cases s with | inl x => simp [x.2] | inr _ => simp
      right_inv := fun x => by by_cases h : x = b <;> simp [h] }
  simpa [Fintype.card_sum] using Fintype.card_congr eq1

omit [DecidableEq α] in
theorem permOrbitCount_conj (f π : Equiv.Perm α) :
    permOrbitCount (f * π * f⁻¹) = permOrbitCount π := by
  classical
  have hiter : ∀ k x, (f * π * f⁻¹)^[k] (f x) = f (π^[k] x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.Perm.mul_apply]
  have hiff : ∀ x y, SameOrbit (f * π * f⁻¹) (f x) (f y) ↔ SameOrbit π x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, f.injective (by rw [← hiter]; exact hk)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hiter, hk]⟩
  let e : Quotient (permOrbitSetoid π) ≃ Quotient (permOrbitSetoid (f * π * f⁻¹)) :=
    { toFun := Quotient.lift (fun x => Quotient.mk (permOrbitSetoid (f * π * f⁻¹)) (f x))
        (fun x y h => Quotient.sound ((hiff x y).2 h))
      invFun := Quotient.lift (fun x => Quotient.mk (permOrbitSetoid π) (f⁻¹ x))
        (fun x y h => Quotient.sound ((hiff (f⁻¹ x) (f⁻¹ y)).1 (by
          change SameOrbit (f * π * f⁻¹) x y at h
          simpa using h)))
      left_inv := fun q => Quotient.inductionOn q fun x => by simp
      right_inv := fun q => Quotient.inductionOn q fun x => by simp }
  rw [permOrbitCount_eq_card_quotient, permOrbitCount_eq_card_quotient]
  exact (Fintype.card_congr e).symm

omit [DecidableEq α] in
theorem permOrbitCount_mul_comm (π₁ π₂ : Equiv.Perm α) :
    permOrbitCount (π₁ * π₂) = permOrbitCount (π₂ * π₁) := by
  have h : π₁ * π₂ = π₁ * (π₂ * π₁) * π₁⁻¹ := by group
  rw [h, permOrbitCount_conj]

omit [Fintype α] in
private theorem iterate_mul_swap_of_avoid {π : Equiv.Perm α} {x y : α} :
    ∀ (k : ℕ) (z : α), (∀ j < k, π^[j] z ≠ x ∧ π^[j] z ≠ y) →
      (π * Equiv.swap x y)^[k] z = π^[k] z
  | 0, _, _ => rfl
  | k + 1, z, hav => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h0 : z ≠ x ∧ z ≠ y := hav 0 (Nat.zero_lt_succ k)
    have hstep : (π * Equiv.swap x y) z = π z := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0.1 h0.2]
    rw [hstep]
    exact iterate_mul_swap_of_avoid k (π z) fun j hj => by
      simpa [Function.iterate_succ_apply] using hav (j + 1) (Nat.succ_lt_succ hj)

/-- Multiplying a permutation `π` on the right by a transposition `(x y)` of two distinct elements
in the same orbit splits that orbit into two, increasing the orbit count by `1`. -/
theorem permOrbitCount_mul_swap_of_same (π : Equiv.Perm α) {x y : α}
    (hxy : SameOrbit π x y) (hne : x ≠ y) :
    permOrbitCount (π * Equiv.swap x y) = permOrbitCount π + 1 := by
  classical
  set π' := π * Equiv.swap x y
  -- Minimal positive steps from x to y and from y to x under π
  have hex_xy : ∃ k, 0 < k ∧ π^[k] x = y := by
    rcases hxy with ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk hne
    | succ k => exact ⟨k + 1, Nat.zero_lt_succ k, hk⟩
  have hex_yx : ∃ k, 0 < k ∧ π^[k] y = x := by
    rcases sameOrbit_symm hxy with ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk hne.symm
    | succ k => exact ⟨k + 1, Nat.zero_lt_succ k, hk⟩
  set a := Nat.find hex_xy
  set b := Nat.find hex_yx
  have ha_pos : 0 < a := (Nat.find_spec hex_xy).1
  have ha_eq : π^[a] x = y := (Nat.find_spec hex_xy).2
  have hb_pos : 0 < b := (Nat.find_spec hex_yx).1
  have hb_eq : π^[b] y = x := (Nat.find_spec hex_yx).2
  -- Intermediate points in (0, a) from x avoid both x and y
  have hmid_x : ∀ j, 0 < j → j < a → π^[j] x ≠ x ∧ π^[j] x ≠ y := by
    intro j hjpos hja
    refine ⟨fun heq => ?_, fun heq => Nat.find_min hex_xy hja ⟨hjpos, heq⟩⟩
    have hred : π^[a - j] x = y := by
      have h1 : π^[a - j] (π^[j] x) = π^[a] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hja)]
      rw [heq] at h1; exact h1.trans ha_eq
    exact Nat.find_min hex_xy (by omega : a - j < a) ⟨by omega, hred⟩
  have hmid_y : ∀ j, 0 < j → j < b → π^[j] y ≠ x ∧ π^[j] y ≠ y := by
    intro j hjpos hjb
    refine ⟨fun heq => Nat.find_min hex_yx hjb ⟨hjpos, heq⟩, fun heq => ?_⟩
    have hred : π^[b - j] y = x := by
      have h1 : π^[b - j] (π^[j] y) = π^[b] y := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjb)]
      rw [heq] at h1; exact h1.trans hb_eq
    exact Nat.find_min hex_yx (by omega : b - j < b) ⟨by omega, hred⟩
  -- Explicit π'-iterates of x (period b) and y (period a)
  have hpx_step : ∀ j < b, π'^[j + 1] x = π^[j + 1] y := by
    intro j hjb
    rw [Function.iterate_succ_apply]
    have h0 : π' x = π y := by simp [π', Equiv.Perm.mul_apply]
    rw [h0, iterate_mul_swap_of_avoid j (π y) (fun i hi => by
      have := hmid_y (i + 1) (Nat.zero_lt_succ i) (by omega)
      simpa [Function.iterate_succ_apply] using this)]
    rw [← Function.iterate_succ_apply]
  have hpy_step : ∀ j < a, π'^[j + 1] y = π^[j + 1] x := by
    intro j hja
    rw [Function.iterate_succ_apply]
    have h0 : π' y = π x := by simp [π', Equiv.Perm.mul_apply]
    rw [h0, iterate_mul_swap_of_avoid j (π x) (fun i hi => by
      have := hmid_x (i + 1) (Nat.zero_lt_succ i) (by omega)
      simpa [Function.iterate_succ_apply] using this)]
    rw [← Function.iterate_succ_apply]
  have hpx_per : π'^[b] x = x := by
    have := hpx_step (b - 1) (by omega)
    rw [Nat.sub_add_cancel hb_pos] at this
    exact this.trans hb_eq
  have hpy_per : π'^[a] y = y := by
    have := hpy_step (a - 1) (by omega)
    rw [Nat.sub_add_cancel ha_pos] at this
    exact this.trans ha_eq
  -- Every π'-iterate of x is either x or π^[j] y for 0 < j < b
  have hpx_mem : ∀ k, π'^[k] x = x ∨ ∃ j, 0 < j ∧ j < b ∧ π'^[k] x = π^[j] y := by
    intro k
    have hmod : π'^[k] x = π'^[k % b] x := by
      have hmul : ∀ q, π'^[q * b] x = x := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpx_per, ih]
      conv_lhs => rw [← Nat.div_add_mod k b, add_comm, Function.iterate_add_apply, mul_comm]
      rw [hmul (k / b)]
    rw [hmod]
    have hlt : k % b < b := Nat.mod_lt k hb_pos
    cases hrem : k % b with
    | zero => exact Or.inl rfl
    | succ j =>
      by_cases hjb : j + 1 < b
      · exact Or.inr ⟨j + 1, Nat.zero_lt_succ j, hjb, hpx_step j (by omega)⟩
      · have heq : j + 1 = b := by omega
        rw [heq]; exact Or.inl hpx_per
  -- x and y are NOT in the same π'-orbit
  have hnot_same : ¬ SameOrbit π' x y := by
    rintro ⟨k, hk⟩
    rcases hpx_mem k with h | ⟨j, hjpos, hjb, hj⟩
    · exact hne (h.symm.trans hk)
    · exact (hmid_y j hjpos hjb).2 (hj.symm.trans hk)
  -- Every π'-step preserves SameOrbit π
  have hstep_same : ∀ z, SameOrbit π z (π' z) := by
    intro z
    by_cases hzx : z = x
    · subst hzx; refine sameOrbit_trans hxy ⟨1, ?_⟩; simp [π', Equiv.Perm.mul_apply]
    · by_cases hzy : z = y
      · subst hzy; refine sameOrbit_trans (sameOrbit_symm hxy) ⟨1, ?_⟩; simp [π', Equiv.Perm.mul_apply]
      · exact ⟨1, by simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]⟩
  have hsame_imp : ∀ u v, SameOrbit π' u v → SameOrbit π u v := by
    intro u v ⟨k, hk⟩
    subst hk
    induction k with
    | zero => exact sameOrbit_refl π u
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sameOrbit_trans ih (hstep_same _)
  -- Any z in Orb_π(x) lies in Orb_{π'}(x) or Orb_{π'}(y)
  have hsplit : ∀ z, SameOrbit π x z → SameOrbit π' x z ∨ SameOrbit π' y z := by
    intro z hxz
    have hper_x : π^[a + b] x = x := by
      rw [add_comm, Function.iterate_add_apply, ha_eq, hb_eq]
    rcases hxz with ⟨k, rfl⟩
    have hmod : π^[k] x = π^[k % (a + b)] x := by
      have hmul : ∀ q, π^[q * (a + b)] x = x := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper_x, ih]
      conv_lhs => rw [← Nat.div_add_mod k (a + b), add_comm, Function.iterate_add_apply, mul_comm]
      rw [hmul (k / (a + b))]
    rw [hmod]
    set r := k % (a + b)
    have hr : r < a + b := Nat.mod_lt k (by omega)
    by_cases hr0 : r = 0
    · rw [hr0]; exact Or.inl (sameOrbit_refl π' x)
    · by_cases hra : r < a
      · right; refine ⟨r, ?_⟩
        have := hpy_step (r - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      · by_cases hreq : r = a
        · rw [hreq, ha_eq]; exact Or.inr (sameOrbit_refl π' y)
        · left; refine ⟨r - a, ?_⟩
          have := hpx_step (r - a - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at this
          rw [this, ← ha_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  -- Outside Orb_π(x), SameOrbit π u v → SameOrbit π' u v
  have hsame_out : ∀ u v, ¬ SameOrbit π x u → SameOrbit π u v → SameOrbit π' u v := by
    intro u v hnot ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [iterate_mul_swap_of_avoid k u (fun j _ => ⟨fun hx => hnot (sameOrbit_symm ⟨j, hx⟩),
      fun hy => hnot (sameOrbit_trans hxy (sameOrbit_symm ⟨j, hy⟩))⟩), hk]
  -- Bijection between {q : Quotient π' // q ≠ [y]_{π'}} and Quotient π
  let qy : Quotient (permOrbitSetoid π') := Quotient.mk (permOrbitSetoid π') y
  let qx : Quotient (permOrbitSetoid π') := Quotient.mk (permOrbitSetoid π') x
  have hqxy : qx ≠ qy := fun h => hnot_same (Quotient.exact h)
  let proj : Quotient (permOrbitSetoid π') → Quotient (permOrbitSetoid π) :=
    Quotient.lift (fun z => Quotient.mk (permOrbitSetoid π) z)
      (fun u v (h : SameOrbit π' u v) => Quotient.sound (hsame_imp u v h))
  let inv : Quotient (permOrbitSetoid π) → {q : Quotient (permOrbitSetoid π') // q ≠ qy} :=
    Quotient.lift
      (fun z => if h : SameOrbit π x z then ⟨qx, hqxy⟩
        else ⟨Quotient.mk (permOrbitSetoid π') z,
          fun heq => h (sameOrbit_trans hxy (sameOrbit_symm (hsame_imp _ _ (Quotient.exact heq))))⟩)
      (fun u v huv => by
        apply Subtype.ext
        by_cases hu : SameOrbit π x u
        · have hv : SameOrbit π x v := sameOrbit_trans hu huv
          simp [hu, hv]
        · have hv : ¬ SameOrbit π x v := fun h => hu (sameOrbit_trans h (sameOrbit_symm huv))
          simp only [hu, hv, ↓reduceDIte]
          exact Quotient.sound (hsame_out u v hu huv))
  have hinv_pos : ∀ z, SameOrbit π x z → (inv (Quotient.mk (permOrbitSetoid π) z)).1 = qx :=
    fun z h => by
      change (if h' : SameOrbit π x z then (⟨qx, hqxy⟩ : {q // q ≠ qy}) else _).1 = qx
      simp only [h, ↓reduceDIte]
  have hinv_neg : ∀ z, ¬ SameOrbit π x z →
      (inv (Quotient.mk (permOrbitSetoid π) z)).1 = Quotient.mk (permOrbitSetoid π') z :=
    fun z h => by
      change (if h' : SameOrbit π x z then (⟨qx, hqxy⟩ : {q // q ≠ qy}) else _).1 = _
      simp only [h, ↓reduceDIte]
  let e : {q : Quotient (permOrbitSetoid π') // q ≠ qy} ≃ Quotient (permOrbitSetoid π) :=
    { toFun := fun q => proj q.1
      invFun := inv
      left_inv := fun ⟨q, hq⟩ => by
        refine Quotient.inductionOn q (fun z hz => ?_) hq
        apply Subtype.ext
        show (inv (proj (Quotient.mk (permOrbitSetoid π') z))).1 = Quotient.mk (permOrbitSetoid π') z
        have hp : proj (Quotient.mk (permOrbitSetoid π') z) = Quotient.mk (permOrbitSetoid π) z := rfl
        rw [hp]
        by_cases hxz : SameOrbit π x z
        · rw [hinv_pos z hxz]
          rcases hsplit z hxz with h1 | h2
          · exact Quotient.sound h1
          · exact absurd (Quotient.sound (sameOrbit_symm h2)) hz
        · rw [hinv_neg z hxz]
      right_inv := fun q => Quotient.inductionOn q fun z => by
        show proj (inv (Quotient.mk (permOrbitSetoid π) z)).1 = Quotient.mk (permOrbitSetoid π) z
        by_cases hxz : SameOrbit π x z
        · rw [hinv_pos z hxz]; exact Quotient.sound hxz
        · rw [hinv_neg z hxz]; rfl }
  rw [permOrbitCount_eq_card_quotient, permOrbitCount_eq_card_quotient]
  have hcard_sub : Fintype.card {q : Quotient (permOrbitSetoid π') // q ≠ qy} + 1 =
      Fintype.card (Quotient (permOrbitSetoid π')) := card_subtype_ne_add_one qy
  rw [← hcard_sub, Fintype.card_congr e]

/-- Multiplying a permutation `π` on the right by a transposition `(x y)` of two elements in
different orbits merges those two orbits, decreasing the orbit count by `1`. -/
theorem permOrbitCount_mul_swap_of_not_same (π : Equiv.Perm α) {x y : α}
    (hnot : ¬ SameOrbit π x y) :
    permOrbitCount (π * Equiv.swap x y) + 1 = permOrbitCount π := by
  have hne : x ≠ y := fun h => hnot (h ▸ sameOrbit_refl π x)
  set π' := π * Equiv.swap x y
  have hsame' : SameOrbit π' x y := by
    obtain ⟨p, hp, hpy⟩ := perm_exists_pos_period π y
    have hex : ∃ k, 0 < k ∧ π^[k] y = y := ⟨p, hp, hpy⟩
    set b := Nat.find hex
    have hb_pos : 0 < b := (Nat.find_spec hex).1
    have hb_eq : π^[b] y = y := (Nat.find_spec hex).2
    refine ⟨b, ?_⟩
    cases hb : b with
    | zero => rw [hb] at hb_pos; omega
    | succ m =>
      rw [Function.iterate_succ_apply]
      have h0 : π' x = π y := by simp [π', Equiv.Perm.mul_apply]
      rw [h0, iterate_mul_swap_of_avoid m (π y) (fun i hi => by
        refine ⟨fun hx => hnot (sameOrbit_symm ⟨i + 1, by simpa [Function.iterate_succ_apply] using hx⟩),
          fun hy => Nat.find_min hex (by omega : i + 1 < b)
            ⟨Nat.zero_lt_succ i, by simpa [Function.iterate_succ_apply] using hy⟩⟩)]
      rw [← Function.iterate_succ_apply]
      change (⇑π)^[m + 1] y = y
      rw [← hb]
      exact hb_eq
  have hback : π' * Equiv.swap x y = π := by
    simp [π', mul_assoc]
  have h := permOrbitCount_mul_swap_of_same π' hsame' hne
  rw [hback] at h
  exact h.symm

theorem permOrbitCount_mul_swap_le (π : Equiv.Perm α) (x y : α) :
    permOrbitCount (π * Equiv.swap x y) ≤ permOrbitCount π + 1 := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : π * Equiv.swap x x = π := by rw [Equiv.swap_self]; exact mul_one π
    rw [h1]; omega
  · by_cases hs : SameOrbit π x y
    · rw [permOrbitCount_mul_swap_of_same π hs hxy]
    · have := permOrbitCount_mul_swap_of_not_same π hs; omega

end PermOrbits

/-! ### 2. Linking Computable Orbit Labels to `permOrbitCount` -/

section ComputableOrbits

variable {E : ℕ}

private theorem orbitMinAux_le' (g : Dart E → Dart E) :
    ∀ (n : ℕ) (d : Dart E) (acc : ℕ), orbitMinAux g n d acc ≤ acc
  | 0, _, _ => le_rfl
  | n + 1, d, acc => (orbitMinAux_le' g n (g d) (min acc (dartCode d))).trans (min_le_left _ _)

private theorem orbitMinAux_le_iter' (g : Dart E → Dart E) :
    ∀ (n k : ℕ) (d : Dart E) (acc : ℕ), k < n →
      orbitMinAux g n d acc ≤ dartCode (g^[k] d)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, d, acc, _ =>
      (orbitMinAux_le' g n (g d) (min acc (dartCode d))).trans (min_le_right _ _)
  | n + 1, k + 1, d, acc, hk => by
      have h := orbitMinAux_le_iter' g n k (g d) (min acc (dartCode d)) (Nat.lt_of_succ_lt_succ hk)
      show orbitMinAux g n (g d) (min acc (dartCode d)) ≤ dartCode (g^[k + 1] d)
      simpa [Function.iterate_succ_apply] using h

private theorem orbitMinAux_mem' (g : Dart E → Dart E) :
    ∀ (n : ℕ) (d : Dart E) (acc : ℕ),
      orbitMinAux g n d acc = acc ∨ ∃ k < n, orbitMinAux g n d acc = dartCode (g^[k] d)
  | 0, _, _ => Or.inl rfl
  | n + 1, d, acc => by
      rcases orbitMinAux_mem' g n (g d) (min acc (dartCode d)) with h | ⟨k, hk, h⟩
      · rcases min_choice acc (dartCode d) with hm | hm
        · exact Or.inl (h.trans hm)
        · exact Or.inr ⟨0, Nat.zero_lt_succ n, h.trans hm⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by
          show orbitMinAux g n (g d) (min acc (dartCode d)) = dartCode (g^[k + 1] d)
          simpa [Function.iterate_succ_apply] using h⟩

theorem card_dart_eq : Fintype.card (Dart E) = 2 * E := by
  simp [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem orbitLabel_eq_iff_sameOrbit (g : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    orbitLabel g d₁ = orbitLabel g d₂ ↔ SameOrbit g d₁ d₂ := by
  have hle_all : ∀ a k, orbitLabel g a ≤ dartCode (g^[k] a) := by
    intro a k
    obtain ⟨m, hm, hmeq⟩ := perm_iter_lt_card_gen g a k
    rw [card_dart_eq] at hm
    rw [← hmeq]
    exact orbitMinAux_le_iter' g (2 * E) m a (dartCode a) hm
  have hex : ∀ a, ∃ k, orbitLabel g a = dartCode (g^[k] a) := by
    intro a
    rcases orbitMinAux_mem' g (2 * E) a (dartCode a) with h | ⟨k, _, h⟩
    · exact ⟨0, h⟩
    · exact ⟨k, h⟩
  constructor
  · intro heq
    obtain ⟨k₁, hk₁⟩ := hex d₁
    obtain ⟨k₂, hk₂⟩ := hex d₂
    have hdt : g^[k₁] d₁ = g^[k₂] d₂ := dartCode_injective (by omega)
    exact sameOrbit_trans ⟨k₁, hdt⟩ (sameOrbit_symm ⟨k₂, rfl⟩)
  · intro hs
    have hsym := sameOrbit_symm hs
    rcases hs with ⟨k, hk⟩
    rcases hsym with ⟨m, hm⟩
    apply le_antisymm
    · obtain ⟨k₂, hk₂⟩ := hex d₂
      rw [hk₂, ← hk, ← Function.iterate_add_apply]
      exact hle_all d₁ (k₂ + k)
    · obtain ⟨k₁, hk₁⟩ := hex d₁
      rw [hk₁, ← hm, ← Function.iterate_add_apply]
      exact hle_all d₂ (k₁ + m)

theorem vertexOf_eq_iff_sameOrbit (σ : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    vertexOf σ d₁ = vertexOf σ d₂ ↔ SameOrbit σ d₁ d₂ :=
  orbitLabel_eq_iff_sameOrbit σ d₁ d₂

theorem faceOf_eq_iff_sameOrbit (σ : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    faceOf σ d₁ = faceOf σ d₂ ↔ SameOrbit (facePerm σ) d₁ d₂ :=
  orbitLabel_eq_iff_sameOrbit (facePerm σ) d₁ d₂

theorem dartCode_lt_two_mul (d : Dart E) : dartCode d < 2 * E := by
  rcases d with ⟨e, b⟩
  unfold dartCode
  cases b
  · simp
  · simp; omega

theorem vertexOf_lt_two_mul (σ : Equiv.Perm (Dart E)) (d : Dart E) : vertexOf σ d < 2 * E :=
  lt_of_le_of_lt (orbitMinAux_le' (⇑σ) (2 * E) d (dartCode d)) (dartCode_lt_two_mul d)

theorem faceOf_lt_two_mul (σ : Equiv.Perm (Dart E)) (d : Dart E) : faceOf σ d < 2 * E :=
  lt_of_le_of_lt (orbitMinAux_le' (⇑(facePerm σ)) (2 * E) d (dartCode d)) (dartCode_lt_two_mul d)

theorem vertexOf_ne_faceNode (σ : Equiv.Perm (Dart E)) (d₁ d₂ : Dart E) :
    vertexOf σ d₁ ≠ faceNode E (faceOf σ d₂) := by
  have h1 := vertexOf_lt_two_mul σ d₁
  unfold faceNode; omega

theorem allDarts_nodup' : (allDarts E).Nodup := by
  unfold allDarts
  refine List.nodup_flatMap.2 ⟨fun _ _ => by simp, ?_⟩
  refine (List.nodup_finRange E).pairwise_of_forall_ne (fun e₁ _ e₂ _ hne d hd1 hd2 => ?_)
  simp at hd1 hd2
  rcases hd1 with rfl | rfl <;> rcases hd2 with h | h <;> exact hne (congrArg Prod.fst h)

theorem list_filter_allDarts_length (p : Dart E → Bool) :
    ((allDarts E).filter p).length = (Finset.univ.filter fun d : Dart E => p d = true).card := by
  rw [← List.toFinset_card_of_nodup (allDarts_nodup'.filter p)]
  congr 1; ext d; simp [mem_allDarts]

theorem orbitLabel_filter_eq_permOrbitCount (g : Equiv.Perm (Dart E)) :
    ((allDarts E).filter fun d => orbitLabel g d == dartCode d).length = permOrbitCount g := by
  classical
  rw [list_filter_allDarts_length]
  rw [permOrbitCount_eq_card_quotient]
  have hex_min : ∀ d : Dart E, ∃ d₀ : Dart E, SameOrbit g d d₀ ∧ orbitLabel g d₀ = dartCode d₀ := by
    intro d
    rcases orbitMinAux_mem' g (2 * E) d (dartCode d) with hm | ⟨k, _, hm⟩
    · exact ⟨d, sameOrbit_refl g d, hm⟩
    · refine ⟨g^[k] d, ⟨k, rfl⟩, ?_⟩
      have heq : orbitLabel g (g^[k] d) = orbitLabel g d :=
        (orbitLabel_eq_iff_sameOrbit g (g^[k] d) d).2 (sameOrbit_symm ⟨k, rfl⟩)
      exact heq.trans hm
  let S := Finset.univ.filter fun d : Dart E => (orbitLabel g d == dartCode d) = true
  have huniq : ∀ d₁ d₂ : Dart E, d₁ ∈ S → d₂ ∈ S → SameOrbit g d₁ d₂ → d₁ = d₂ := by
    intro d₁ d₂ h1 h2 hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at h1 h2
    have heq := (orbitLabel_eq_iff_sameOrbit g d₁ d₂).2 hs
    exact dartCode_injective (by omega)
  let e : S ≃ Quotient (permOrbitSetoid g) :=
    { toFun := fun x => Quotient.mk (permOrbitSetoid g) x.1
      invFun := Quotient.lift (fun d =>
          let d₀ := Classical.choose (hex_min d)
          ⟨d₀, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
            exact (Classical.choose_spec (hex_min d)).2⟩)
        (fun d₁ d₂ hs => by
          apply Subtype.ext
          have h1 := Classical.choose_spec (hex_min d₁)
          have h2 := Classical.choose_spec (hex_min d₂)
          exact huniq _ _
            (by simp [S, h1.2]) (by simp [S, h2.2])
            (sameOrbit_trans (sameOrbit_symm h1.1) (sameOrbit_trans hs h2.1)))
      left_inv := fun ⟨d, hd⟩ => by
        apply Subtype.ext
        have h1 := Classical.choose_spec (hex_min d)
        exact huniq _ _ (by simp [S, h1.2]) hd (sameOrbit_symm h1.1)
      right_inv := fun q => Quotient.inductionOn q fun d => by
        have h1 := Classical.choose_spec (hex_min d)
        exact Quotient.sound (sameOrbit_symm h1.1) }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr e

theorem numVertices_eq_permOrbitCount (σ : Equiv.Perm (Dart E)) :
    numVertices σ = permOrbitCount σ := by
  unfold numVertices vertexIds
  rw [List.length_map]
  exact orbitLabel_filter_eq_permOrbitCount σ

theorem numFaces_eq_permOrbitCount (σ : Equiv.Perm (Dart E)) :
    numFaces σ = permOrbitCount (facePerm σ) := by
  unfold numFaces faceIds
  rw [List.length_map]
  exact orbitLabel_filter_eq_permOrbitCount (facePerm σ)

theorem vertexIds_mem_iff' (σ : Equiv.Perm (Dart E)) (v : ℕ) :
    v ∈ vertexIds σ ↔ ∃ d : Dart E, vertexOf σ d = v := by
  unfold vertexIds
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨d, ⟨_, hv⟩, rfl⟩; exact ⟨d, hv⟩
  · rintro ⟨d, rfl⟩
    rcases orbitMinAux_mem' (⇑σ) (2 * E) d (dartCode d) with hm | ⟨k, _, hm⟩
    · exact ⟨d, ⟨mem_allDarts d, hm⟩, hm.symm⟩
    · refine ⟨σ^[k] d, ⟨mem_allDarts _, ?_⟩, ?_⟩
      · have heq : vertexOf σ (σ^[k] d) = vertexOf σ d :=
          ((vertexOf_eq_iff_sameOrbit σ d (σ^[k] d)).2 ⟨k, rfl⟩).symm
        exact heq.trans hm
      · exact hm.symm

-- Strand orbit count equals `permOrbitCount (medialPerm σ st)`
theorem strandCode_injective : Function.Injective (strandCode (E := E)) := by
  rintro ⟨d₁, s₁⟩ ⟨d₂, s₂⟩ h
  cases s₁ <;> cases s₂ <;> simp [strandCode] at h
  · exact Prod.ext (dartCode_injective h) rfl
  · omega
  · omega
  · exact Prod.ext (dartCode_injective h) rfl

theorem mem_allStrands (p : Dart E × Bool) : p ∈ allStrands E := by
  refine List.mem_flatMap.2 ⟨p.1, mem_allDarts p.1, ?_⟩
  rcases p with ⟨d, s⟩
  cases s <;> simp

theorem allStrands_nodup : (allStrands E).Nodup := by
  unfold allStrands
  refine List.nodup_flatMap.2 ⟨fun _ _ => by simp, ?_⟩
  refine allDarts_nodup'.pairwise_of_forall_ne (fun d₁ _ d₂ _ hne p hp1 hp2 => ?_)
  simp at hp1 hp2
  rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hne (congrArg Prod.fst h)

theorem card_strand_eq : Fintype.card (Dart E × Bool) = 4 * E := by
  rw [Fintype.card_prod, card_dart_eq, Fintype.card_bool]; ring

private theorem strandOrbitMinAux_le (g : Dart E × Bool → Dart E × Bool) :
    ∀ (n : ℕ) (p : Dart E × Bool) (acc : ℕ), strandOrbitMinAux g n p acc ≤ acc
  | 0, _, _ => le_rfl
  | n + 1, p, acc =>
      (strandOrbitMinAux_le g n (g p) (min acc (strandCode p))).trans (min_le_left _ _)

private theorem strandOrbitMinAux_le_iter (g : Dart E × Bool → Dart E × Bool) :
    ∀ (n k : ℕ) (p : Dart E × Bool) (acc : ℕ), k < n →
      strandOrbitMinAux g n p acc ≤ strandCode (g^[k] p)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, p, acc, _ =>
      (strandOrbitMinAux_le g n (g p) (min acc (strandCode p))).trans (min_le_right _ _)
  | n + 1, k + 1, p, acc, hk => by
      have h := strandOrbitMinAux_le_iter g n k (g p) (min acc (strandCode p))
        (Nat.lt_of_succ_lt_succ hk)
      show strandOrbitMinAux g n (g p) (min acc (strandCode p)) ≤ strandCode (g^[k + 1] p)
      simpa [Function.iterate_succ_apply] using h

private theorem strandOrbitMinAux_mem (g : Dart E × Bool → Dart E × Bool) :
    ∀ (n : ℕ) (p : Dart E × Bool) (acc : ℕ),
      strandOrbitMinAux g n p acc = acc ∨
        ∃ k < n, strandOrbitMinAux g n p acc = strandCode (g^[k] p)
  | 0, _, _ => Or.inl rfl
  | n + 1, p, acc => by
      rcases strandOrbitMinAux_mem g n (g p) (min acc (strandCode p)) with h | ⟨k, hk, h⟩
      · rcases min_choice acc (strandCode p) with hm | hm
        · exact Or.inl (h.trans hm)
        · exact Or.inr ⟨0, Nat.zero_lt_succ n, h.trans hm⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, by
          show strandOrbitMinAux g n (g p) (min acc (strandCode p)) = strandCode (g^[k + 1] p)
          simpa [Function.iterate_succ_apply] using h⟩

theorem strandOrbitLabel_eq_iff_sameOrbit (g : Equiv.Perm (Dart E × Bool))
    (p₁ p₂ : Dart E × Bool) :
    strandOrbitLabel g p₁ = strandOrbitLabel g p₂ ↔ SameOrbit g p₁ p₂ := by
  have hle_all : ∀ a k, strandOrbitLabel g a ≤ strandCode (g^[k] a) := by
    intro a k
    obtain ⟨m, hm, hmeq⟩ := perm_iter_lt_card_gen g a k
    rw [card_strand_eq] at hm
    rw [← hmeq]
    exact strandOrbitMinAux_le_iter g (4 * E) m a (strandCode a) hm
  have hex : ∀ a, ∃ k, strandOrbitLabel g a = strandCode (g^[k] a) := by
    intro a
    rcases strandOrbitMinAux_mem g (4 * E) a (strandCode a) with h | ⟨k, _, h⟩
    · exact ⟨0, h⟩
    · exact ⟨k, h⟩
  constructor
  · intro heq
    obtain ⟨k₁, hk₁⟩ := hex p₁
    obtain ⟨k₂, hk₂⟩ := hex p₂
    have hdt : g^[k₁] p₁ = g^[k₂] p₂ := strandCode_injective (by omega)
    exact sameOrbit_trans ⟨k₁, hdt⟩ (sameOrbit_symm ⟨k₂, rfl⟩)
  · intro hs
    have hsym := sameOrbit_symm hs
    rcases hs with ⟨k, hk⟩
    rcases hsym with ⟨m, hm⟩
    apply le_antisymm
    · obtain ⟨k₂, hk₂⟩ := hex p₂
      rw [hk₂, ← hk, ← Function.iterate_add_apply]
      exact hle_all p₁ (k₂ + k)
    · obtain ⟨k₁, hk₁⟩ := hex p₁
      rw [hk₁, ← hm, ← Function.iterate_add_apply]
      exact hle_all p₂ (k₁ + m)

theorem medialOrbitCount_eq_permOrbitCount (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) :
    medialOrbitCount σ st = permOrbitCount (medialPerm σ st) := by
  classical
  set g := medialPerm σ st
  unfold medialOrbitCount
  rw [← List.toFinset_card_of_nodup (allStrands_nodup.filter _)]
  have hfin : ((allStrands E).filter fun p => strandOrbitLabel g p == strandCode p).toFinset =
      Finset.univ.filter fun p : Dart E × Bool => (strandOrbitLabel g p == strandCode p) = true := by
    ext p; simp [mem_allStrands]
  rw [hfin, permOrbitCount_eq_card_quotient]
  have hex_min : ∀ p : Dart E × Bool,
      ∃ p₀ : Dart E × Bool, SameOrbit g p p₀ ∧ strandOrbitLabel g p₀ = strandCode p₀ := by
    intro p
    rcases strandOrbitMinAux_mem g (4 * E) p (strandCode p) with hm | ⟨k, _, hm⟩
    · exact ⟨p, sameOrbit_refl g p, hm⟩
    · refine ⟨g^[k] p, ⟨k, rfl⟩, ?_⟩
      have heq : strandOrbitLabel g (g^[k] p) = strandOrbitLabel g p :=
        (strandOrbitLabel_eq_iff_sameOrbit g (g^[k] p) p).2 (sameOrbit_symm ⟨k, rfl⟩)
      exact heq.trans hm
  let S := Finset.univ.filter fun p : Dart E × Bool => (strandOrbitLabel g p == strandCode p) = true
  have huniq : ∀ p₁ p₂ : Dart E × Bool, p₁ ∈ S → p₂ ∈ S → SameOrbit g p₁ p₂ → p₁ = p₂ := by
    intro p₁ p₂ h1 h2 hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at h1 h2
    have heq := (strandOrbitLabel_eq_iff_sameOrbit g p₁ p₂).2 hs
    exact strandCode_injective (by omega)
  let e : S ≃ Quotient (permOrbitSetoid g) :=
    { toFun := fun x => Quotient.mk (permOrbitSetoid g) x.1
      invFun := Quotient.lift (fun p =>
          let p₀ := Classical.choose (hex_min p)
          ⟨p₀, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
            exact (Classical.choose_spec (hex_min p)).2⟩)
        (fun p₁ p₂ hs => by
          apply Subtype.ext
          have h1 := Classical.choose_spec (hex_min p₁)
          have h2 := Classical.choose_spec (hex_min p₂)
          exact huniq _ _
            (by simp [S, h1.2]) (by simp [S, h2.2])
            (sameOrbit_trans (sameOrbit_symm h1.1) (sameOrbit_trans hs h2.1)))
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        have h1 := Classical.choose_spec (hex_min p)
        exact huniq _ _ (by simp [S, h1.2]) hp (sameOrbit_symm h1.1)
      right_inv := fun q => Quotient.inductionOn q fun p => by
        have h1 := Classical.choose_spec (hex_min p)
        exact Quotient.sound (sameOrbit_symm h1.1) }
  rw [← Fintype.card_coe]
  exact Fintype.card_congr e

end ComputableOrbits

/-! ### 3. Vertex Reachability, Subgraph Swaps, and Nonseparable Planar Map Structure -/

section PlanarStructure

variable {E : ℕ}

/-- Vertex adjacency via edges `e` satisfying `ok e = true`. -/
def MapVAdj (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (u v : ℕ) : Prop :=
  ∃ e : Fin E, ok e = true ∧
    (u = vertexOf σ (e, false) ∧ v = vertexOf σ (e, true) ∨
     u = vertexOf σ (e, true) ∧ v = vertexOf σ (e, false))

theorem mapVAdj_symm (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) {u v : ℕ}
    (h : MapVAdj σ ok u v) : MapVAdj σ ok v u := by
  rcases h with ⟨e, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, ho, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, ho, Or.inl ⟨rfl, rfl⟩⟩

theorem mapVAdj_rt_symm (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) {u v : ℕ}
    (h : Relation.ReflTransGen (MapVAdj σ ok) u v) :
    Relation.ReflTransGen (MapVAdj σ ok) v u := by
  induction h with
  | refl => exact .refl
  | @tail _ _ _ hst ih => exact .trans (.single (mapVAdj_symm σ ok hst)) ih

private theorem mapVAdj_rt_mono (σ : Equiv.Perm (Dart E)) {ok₁ ok₂ : Fin E → Bool}
    (hok : ∀ f, ok₁ f = true → ok₂ f = true) {u v : ℕ}
    (h : Relation.ReflTransGen (MapVAdj σ ok₁) u v) :
    Relation.ReflTransGen (MapVAdj σ ok₂) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
    rcases hst with ⟨f, hf, hpair⟩
    exact ih.tail ⟨f, hok f hf, hpair⟩

private theorem testBit_one_shiftLeft' (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem vertexReachStep_testBit' (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m v : ℕ) :
    (vertexReachStep σ ok m).testBit v = true ↔
      m.testBit v = true ∨
        ∃ e : Fin E, ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) ∧
          (v = vertexOf σ (e, false) ∨ v = vertexOf σ (e, true)) := by
  unfold vertexReachStep
  suffices ∀ (l : List (Fin E)) (acc : ℕ),
      (l.foldl (fun acc e =>
        if ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true))) then
          acc ||| 1 <<< vertexOf σ (e, false) ||| 1 <<< vertexOf σ (e, true)
        else acc) acc).testBit v = true ↔
        acc.testBit v = true ∨
          ∃ e ∈ l, ok e = true ∧
            (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) ∧
            (v = vertexOf σ (e, false) ∨ v = vertexOf σ (e, true)) by
    simpa [List.mem_finRange] using this (List.finRange E) m
  intro l
  induction l with
  | nil => intro acc; simp
  | cons e l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hcond : (ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true)))) = true
    · have hcond' : ok e = true ∧
          (m.testBit (vertexOf σ (e, false)) = true ∨ m.testBit (vertexOf σ (e, true)) = true) := by
        simpa [Bool.and_eq_true, Bool.or_eq_true] using hcond
      simp only [hcond, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft',
        decide_eq_true_eq]
      constructor
      · rintro (((h | h) | h) | ⟨e', he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inl h.symm⟩
        · exact Or.inr ⟨e, Or.inl rfl, hcond'.1, hcond'.2, Or.inr h.symm⟩
        · exact Or.inr ⟨e', Or.inr he', ho', hm', hv'⟩
      · rintro (h | ⟨e', rfl | he', ho', hm', hv'⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases hv' with rfl | rfl
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨e', he', ho', hm', hv'⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨e', he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e', Or.inr he', ho', hm', hv'⟩
      · rintro (h | ⟨e', rfl | he', ho', hm', hv'⟩)
        · exact Or.inl h
        · exfalso; apply hcond; simp [Bool.or_eq_true, ho', hm']
        · exact Or.inr ⟨e', he', ho', hm', hv'⟩

private theorem iterN_eq_iterate' (g : ℕ → ℕ) : ∀ (n x : ℕ), iterN g n x = g^[n] x
  | 0, _ => rfl
  | n + 1, x => by simp only [iterN, Function.iterate_succ_apply, iterN_eq_iterate' g n (g x)]

private theorem finset_iter_stabilizes' {β : Type*} [DecidableEq β] (U : Finset β)
    (F : Finset β → Finset β)
    (hmono : ∀ S, S ⊆ F S) (hsub : ∀ S, S ⊆ U → F S ⊆ U)
    (S₀ : Finset β) (hS₀ : S₀ ⊆ U) :
    F (F^[U.card] S₀) = F^[U.card] S₀ := by
  have hmem : ∀ n, F^[n] S₀ ⊆ U := by
    intro n; induction n with
    | zero => exact hS₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
  have hle : ∀ n, F^[n] S₀ ⊆ F^[n + 1] S₀ := fun n => by
    rw [Function.iterate_succ_apply']; exact hmono _
  have hfixed : ∀ n, F (F^[n] S₀) = F^[n] S₀ → ∀ m ≥ n, F (F^[m] S₀) = F^[m] S₀ := by
    intro n hn m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right n k)]
      exact ih (Nat.le_add_right n k)
  by_contra hne
  have hstrict : ∀ k ≤ U.card, (F^[k] S₀).card + 1 ≤ (F^[k + 1] S₀).card := by
    intro k hk
    have hneq : F^[k] S₀ ≠ F^[k + 1] S₀ := fun h => by
      have : F (F^[k] S₀) = F^[k] S₀ := by
        rw [← Function.iterate_succ_apply' F k S₀]; exact h.symm
      exact hne (hfixed k this U.card hk)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hle k, hneq⟩)
  have hgrow : ∀ k ≤ U.card, k ≤ (F^[k] S₀).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := ih (Nat.le_of_succ_le hk)
      have := hstrict k (Nat.le_of_succ_le hk)
      omega
  have h1 := hgrow U.card le_rfl
  have h2 := hstrict U.card le_rfl
  have h3 : (F^[U.card + 1] S₀).card ≤ U.card := Finset.card_le_card (hmem (U.card + 1))
  omega

theorem connectsVertices_iff_rt (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (vs : List ℕ)
    (hvs : ∀ v ∈ vs, v < 2 * E) :
    connectsVertices σ ok vs = true ↔
      ∀ u ∈ vs, ∀ v ∈ vs, Relation.ReflTransGen (MapVAdj σ ok) u v := by
  classical
  cases vs with
  | nil => simp [connectsVertices]
  | cons u₀ rest =>
    have hu₀ : u₀ < 2 * E := hvs u₀ (List.mem_cons_self ..)
    let vMask : ℕ → Finset ℕ := fun m => (Finset.range (2 * E)).filter fun v => m.testBit v = true
    let vStep : Finset ℕ → Finset ℕ := fun S =>
      S ∪ (Finset.range (2 * E)).filter fun v => ∃ u ∈ S, MapVAdj σ ok u v
    have hstep_eq : ∀ m, vMask (vertexReachStep σ ok m) = vStep (vMask m) := by
      intro m; ext v
      simp only [vMask, vStep, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        vertexReachStep_testBit']
      constructor
      · rintro ⟨hvlt, h | ⟨e, ho, hm', hv'⟩⟩
        · exact Or.inl ⟨hvlt, h⟩
        · rcases hm' with hm0 | hm1 <;> rcases hv' with rfl | rfl
          · exact Or.inl ⟨hvlt, hm0⟩
          · exact Or.inr ⟨hvlt, vertexOf σ (e, false), ⟨vertexOf_lt_two_mul σ _, hm0⟩,
              e, ho, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨hvlt, vertexOf σ (e, true), ⟨vertexOf_lt_two_mul σ _, hm1⟩,
              e, ho, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨hvlt, hm1⟩
      · rintro (⟨hvlt, h⟩ | ⟨hvlt, u, ⟨_, hu⟩, e, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact ⟨hvlt, Or.inl h⟩
        · exact ⟨hvlt, Or.inr ⟨e, ho, Or.inl hu, Or.inr rfl⟩⟩
        · exact ⟨hvlt, Or.inr ⟨e, ho, Or.inr hu, Or.inl rfl⟩⟩
    have hiter_eq : ∀ n m, vMask (iterN (vertexReachStep σ ok) n m) = vStep^[n] (vMask m) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro m
        rw [iterN_eq_iterate', Function.iterate_succ_apply', ← iterN_eq_iterate', hstep_eq, ih,
          Function.iterate_succ_apply']
    have hmask0 : vMask (1 <<< u₀) = {u₀} := by
      ext v
      simp only [vMask, Finset.mem_filter, Finset.mem_range, testBit_one_shiftLeft',
        decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hu₀, h.symm⟩⟩
    have hstab : vStep (vStep^[2 * E] {u₀}) = vStep^[2 * E] {u₀} := by
      have hcard : (Finset.range (2 * E)).card = 2 * E := Finset.card_range _
      rw [← hcard]
      exact finset_iter_stabilizes' (Finset.range (2 * E)) vStep
        (fun S x hx => Finset.mem_union.2 (Or.inl hx))
        (fun S hS x hx => by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hS hx
          · exact (Finset.mem_filter.1 hx).1)
        {u₀} (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hu₀))
    have hmem_iff : ∀ v < 2 * E, v ∈ vStep^[2 * E] {u₀} ↔
        Relation.ReflTransGen (MapVAdj σ ok) u₀ v := by
      intro v hv
      constructor
      · suffices ∀ n, ∀ x ∈ vStep^[n] {u₀}, Relation.ReflTransGen (MapVAdj σ ok) u₀ x from
          this (2 * E) v
        intro n
        induction n with
        | zero => intro x hx; simp at hx; subst hx; exact .refl
        | succ n ih =>
          intro x hx
          rw [Function.iterate_succ_apply'] at hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact ih x hx
          · obtain ⟨_, u, hu, hadj⟩ := Finset.mem_filter.1 hx
            exact .tail (ih u hu) hadj
      · intro hrt
        induction hrt with
        | refl =>
          suffices ∀ n, u₀ ∈ vStep^[n] {u₀} from this (2 * E)
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            exact Finset.mem_union.2 (Or.inl ih)
        | @tail w z _ hst ih =>
          have hz : z < 2 * E := by
            rcases hst with ⟨e, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact vertexOf_lt_two_mul σ _
          have hw : w < 2 * E := by
            rcases hst with ⟨e, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact vertexOf_lt_two_mul σ _
          rw [← hstab]
          exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2
            ⟨Finset.mem_range.2 hz, w, ih hw, hst⟩))
    unfold connectsVertices
    simp only [List.all_eq_true]
    have hbit : ∀ v ∈ u₀ :: rest,
        (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)).testBit v = true ↔
          Relation.ReflTransGen (MapVAdj σ ok) u₀ v := by
      intro v hv
      have hvlt := hvs v hv
      have h1 : v ∈ vMask (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)) ↔
          (iterN (vertexReachStep σ ok) (2 * E) (1 <<< u₀)).testBit v = true := by
        simp [vMask, hvlt]
      rw [← h1, hiter_eq, hmask0, hmem_iff v hvlt]
    constructor
    · intro h u hu v hv
      exact (mapVAdj_rt_symm σ ok ((hbit u hu).1 (h u hu))).trans ((hbit v hv).1 (h v hv))
    · intro hall v hv
      exact (hbit v hv).2 (hall u₀ (List.mem_cons_self ..) v hv)

/-- Disjoint product of edge-swap transpositions `Equiv.swap (e, false) (e, true)` over `e ∈ T`. -/
def alphaSub (T : Finset (Fin E)) : Equiv.Perm (Dart E) where
  toFun d := if d.1 ∈ T then oppositeDart d else d
  invFun d := if d.1 ∈ T then oppositeDart d else d
  left_inv := fun ⟨e, b⟩ => by
    by_cases he : e ∈ T <;> simp [he, oppositeDart]
  right_inv := fun ⟨e, b⟩ => by
    by_cases he : e ∈ T <;> simp [he, oppositeDart]

theorem alphaSub_empty : alphaSub (∅ : Finset (Fin E)) = 1 :=
  Equiv.ext fun d => by simp [alphaSub]

theorem alphaSub_univ : alphaSub (Finset.univ : Finset (Fin E)) = alphaPerm E :=
  Equiv.ext fun d => by simp [alphaSub]

theorem alphaSub_insert {T : Finset (Fin E)} {e : Fin E} (he : e ∉ T) :
    alphaSub (insert e T) = alphaSub T * Equiv.swap (e, false) (e, true) := by
  refine Equiv.ext fun ⟨f, b⟩ => ?_
  by_cases hfe : f = e
  · subst hfe
    cases b <;> simp [alphaSub, he, oppositeDart, Equiv.Perm.mul_apply]
  · have h1 : (f, b) ≠ (e, false) := fun h => hfe (congrArg Prod.fst h)
    have h2 : (f, b) ≠ (e, true) := fun h => hfe (congrArg Prod.fst h)
    simp [alphaSub, hfe, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem alphaSub_mul_compl (T : Finset (Fin E)) :
    alphaSub T * alphaSub Tᶜ = alphaPerm E := by
  refine Equiv.ext fun ⟨f, b⟩ => ?_
  by_cases hf : f ∈ T
  · simp [alphaSub, hf, oppositeDart, Equiv.Perm.mul_apply]
  · simp [alphaSub, hf, oppositeDart, Equiv.Perm.mul_apply]

theorem permOrbitCount_mul_alphaSub_le (π : Equiv.Perm (Dart E)) (S : Finset (Fin E)) :
    permOrbitCount (π * alphaSub S) ≤ permOrbitCount π + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [alphaSub_empty]
  | @insert e S he ih =>
    rw [alphaSub_insert he, ← mul_assoc, Finset.card_insert_of_notMem he]
    exact (permOrbitCount_mul_swap_le (π * alphaSub S) (e, false) (e, true)).trans (by omega)

/-- Vertex-component setoid of a map `σ` using only edges in `T : Finset (Fin E)`. -/
def vCompSetoid (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E)) :
    Setoid {v : ℕ // v ∈ vertexIds σ} where
  r u v := Relation.ReflTransGen (MapVAdj σ (fun e => decide (e ∈ T))) u.1 v.1
  iseqv := ⟨fun _ => .refl, fun h => mapVAdj_rt_symm σ _ h, fun h1 h2 => h1.trans h2⟩

/-- Number of connected components of the vertex graph of `σ` restricted to edge set `T`. -/
noncomputable def vCompCount (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E)) : ℕ :=
  letI := Classical.decRel (vCompSetoid σ T).r
  Fintype.card (Quotient (vCompSetoid σ T))

theorem vertexIds_nodup (σ : Equiv.Perm (Dart E)) : (vertexIds σ).Nodup := by
  unfold vertexIds
  exact (allDarts_nodup'.filter _).map_on fun d₁ _ d₂ _ h => dartCode_injective h

theorem card_vertexIds_subtype (σ : Equiv.Perm (Dart E)) :
    Fintype.card {v : ℕ // v ∈ vertexIds σ} = numVertices σ := by
  classical
  have h1 : Fintype.card {v : ℕ // v ∈ vertexIds σ} = (vertexIds σ).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v, List.mem_toFinset.2 hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, List.mem_toFinset.1 hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, List.toFinset_card_of_nodup (vertexIds_nodup σ)]
  rfl

theorem vCompCount_empty (σ : Equiv.Perm (Dart E)) :
    vCompCount σ (∅ : Finset (Fin E)) = numVertices σ := by
  classical
  have hiff : ∀ u v : {v : ℕ // v ∈ vertexIds σ},
      (vCompSetoid σ ∅).r u v ↔ u = v := by
    intro u v
    constructor
    · intro h
      suffices ∀ a b, Relation.ReflTransGen (MapVAdj σ (fun _ => false)) a b → a = b from
        Subtype.ext (this u.1 v.1 h)
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hst _ => rcases hst with ⟨e, he, _⟩; simp at he
    · rintro rfl; exact .refl
  let e : Quotient (vCompSetoid σ ∅) ≃ {v : ℕ // v ∈ vertexIds σ} :=
    { toFun := Quotient.lift id (fun _ _ h => (hiff _ _).1 h)
      invFun := Quotient.mk (vCompSetoid σ ∅)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  unfold vCompCount
  rw [Fintype.card_congr e, card_vertexIds_subtype]

/-- Inserting an edge `e` into `T` leaves `vCompCount` unchanged when its endpoints already lie
in the same `T`-component, and decreases `vCompCount` by `1` when they lie in different
`T`-components. -/
theorem vCompCount_insert (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E)) (e : Fin E) :
    (Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ T)))
        (vertexOf σ (e, false)) (vertexOf σ (e, true)) →
      vCompCount σ (insert e T) = vCompCount σ T) ∧
    (¬ Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ T)))
        (vertexOf σ (e, false)) (vertexOf σ (e, true)) →
      vCompCount σ (insert e T) + 1 = vCompCount σ T) := by
  classical
  set R₁ := Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ T)))
  set R₂ := Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ insert e T)))
  set u₀ := vertexOf σ (e, false)
  set v₀ := vertexOf σ (e, true)
  have hu₀_mem : u₀ ∈ vertexIds σ := (vertexIds_mem_iff' σ u₀).2 ⟨(e, false), rfl⟩
  have hv₀_mem : v₀ ∈ vertexIds σ := (vertexIds_mem_iff' σ v₀).2 ⟨(e, true), rfl⟩
  have hmono : ∀ a b, R₁ a b → R₂ a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      rcases hst with ⟨f, hf, hpair⟩
      exact ih.tail ⟨f, by simp [Finset.mem_insert, of_decide_eq_true hf], hpair⟩
  have hbridge' : ∀ a b, R₂ a b → R₁ a b ∨ (R₁ a u₀ ∧ R₁ v₀ b) ∨ (R₁ a v₀ ∧ R₁ u₀ b) := by
    intro a b h
    induction h with
    | refl => exact Or.inl .refl
    | @tail y z _ hst ih =>
      rcases hst with ⟨f, hf, hpair⟩
      simp only [decide_eq_true_eq, Finset.mem_insert] at hf
      rcases hf with rfl | hfT
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · have h1step : R₁ y z := .single ⟨f, decide_eq_true hfT, hpair⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans h1step)
        · exact Or.inr (Or.inl ⟨h1, h2.trans h1step⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans h1step⟩)
  constructor
  · intro hsame
    have hiff : ∀ a b, R₂ a b ↔ R₁ a b := by
      intro a b
      refine ⟨fun h => ?_, hmono a b⟩
      rcases hbridge' a b h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (h1.trans hsame).trans h2
      · exact (h1.trans (mapVAdj_rt_symm σ _ hsame)).trans h2
    let eqv : Quotient (vCompSetoid σ (insert e T)) ≃ Quotient (vCompSetoid σ T) :=
      { toFun := Quotient.lift (Quotient.mk (vCompSetoid σ T))
          (fun _ _ h => Quotient.sound ((hiff _ _).1 h))
        invFun := Quotient.lift (Quotient.mk (vCompSetoid σ (insert e T)))
          (fun _ _ h => Quotient.sound ((hiff _ _).2 h))
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
    unfold vCompCount
    exact Fintype.card_congr eqv
  · intro hnot
    let qu : Quotient (vCompSetoid σ T) := Quotient.mk (vCompSetoid σ T) ⟨u₀, hu₀_mem⟩
    let qv : Quotient (vCompSetoid σ T) := Quotient.mk (vCompSetoid σ T) ⟨v₀, hv₀_mem⟩
    have hquv : qu ≠ qv := fun h => hnot (Quotient.exact h)
    have hR₂uv : R₂ u₀ v₀ := .single ⟨e, by simp, Or.inl ⟨rfl, rfl⟩⟩
    let fwd : Quotient (vCompSetoid σ T) → Quotient (vCompSetoid σ (insert e T)) :=
      Quotient.lift (Quotient.mk (vCompSetoid σ (insert e T)))
        (fun _ _ h => Quotient.sound (hmono _ _ h))
    let inv : Quotient (vCompSetoid σ (insert e T)) → {q : Quotient (vCompSetoid σ T) // q ≠ qv} :=
      Quotient.lift
        (fun x => if h : R₁ x.1 v₀ then ⟨qu, hquv⟩
          else ⟨Quotient.mk (vCompSetoid σ T) x, fun heq => h (Quotient.exact heq)⟩)
        (fun x y hxy => by
          apply Subtype.ext
          rcases hbridge' x.1 y.1 hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hx : R₁ x.1 v₀
            · have hy : R₁ y.1 v₀ := (mapVAdj_rt_symm σ _ h1).trans hx
              simp [hx, hy]
            · have hy : ¬ R₁ y.1 v₀ := fun h => hx (h1.trans h)
              simp only [hx, hy, ↓reduceDIte]
              exact Quotient.sound h1
          · have hx : ¬ R₁ x.1 v₀ := fun h => hnot ((mapVAdj_rt_symm σ _ h1).trans h)
            have hy : R₁ y.1 v₀ := mapVAdj_rt_symm σ _ h2
            simp only [hx, hy, ↓reduceDIte]
            exact Quotient.sound h1
          · have hx : R₁ x.1 v₀ := h1
            have hy : ¬ R₁ y.1 v₀ := fun h => hnot (h2.trans h)
            simp only [hx, hy, ↓reduceDIte]
            exact Quotient.sound h2)
    have hinv_pos : ∀ x, R₁ x.1 v₀ → (inv (Quotient.mk (vCompSetoid σ (insert e T)) x)).1 = qu :=
      fun x h => by
        change (if h' : R₁ x.1 v₀ then (⟨qu, hquv⟩ : {q // q ≠ qv}) else _).1 = qu
        simp only [h, ↓reduceDIte]
    have hinv_neg : ∀ x, ¬ R₁ x.1 v₀ →
        (inv (Quotient.mk (vCompSetoid σ (insert e T)) x)).1 = Quotient.mk (vCompSetoid σ T) x :=
      fun x h => by
        change (if h' : R₁ x.1 v₀ then (⟨qu, hquv⟩ : {q // q ≠ qv}) else _).1 = _
        simp only [h, ↓reduceDIte]
    let eqv : {q : Quotient (vCompSetoid σ T) // q ≠ qv} ≃
        Quotient (vCompSetoid σ (insert e T)) :=
      { toFun := fun q => fwd q.1
        invFun := inv
        left_inv := fun ⟨q, hq⟩ => by
          refine Quotient.inductionOn q (fun x hx => ?_) hq
          apply Subtype.ext
          have hxv : ¬ R₁ x.1 v₀ := fun h => hx (Quotient.sound h)
          show (inv (fwd (Quotient.mk (vCompSetoid σ T) x))).1 = Quotient.mk (vCompSetoid σ T) x
          have hf : fwd (Quotient.mk (vCompSetoid σ T) x) = Quotient.mk (vCompSetoid σ (insert e T)) x := rfl
          rw [hf, hinv_neg x hxv]
        right_inv := fun q => Quotient.inductionOn q fun x => by
          show fwd (inv (Quotient.mk (vCompSetoid σ (insert e T)) x)).1 =
            Quotient.mk (vCompSetoid σ (insert e T)) x
          by_cases hx : R₁ x.1 v₀
          · rw [hinv_pos x hx]
            exact Quotient.sound (hR₂uv.trans (hmono _ _ (mapVAdj_rt_symm σ _ hx)))
          · rw [hinv_neg x hx]; rfl }
    unfold vCompCount
    have hcard_sub : Fintype.card {q : Quotient (vCompSetoid σ T) // q ≠ qv} + 1 =
        Fintype.card (Quotient (vCompSetoid σ T)) := card_subtype_ne_add_one qv
    rw [← Fintype.card_congr eqv, hcard_sub]

theorem vCompCount_le_add_card (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E)) :
    numVertices σ ≤ vCompCount σ T + T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [vCompCount_empty]
  | @insert e T he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases h : Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ T)))
        (vertexOf σ (e, false)) (vertexOf σ (e, true))
    · rw [(vCompCount_insert σ T e).1 h]; omega
    · have := (vCompCount_insert σ T e).2 h; omega

theorem vCompCount_eq_one_iff (hE : 0 < E) (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E)) :
    vCompCount σ T = 1 ↔ connectsVertices σ (fun e => decide (e ∈ T)) (vertexIds σ) = true := by
  classical
  have hvs_lt : ∀ v ∈ vertexIds σ, v < 2 * E := fun v hv => by
    obtain ⟨d, rfl⟩ := (vertexIds_mem_iff' σ v).1 hv
    exact vertexOf_lt_two_mul σ d
  rw [connectsVertices_iff_rt σ _ _ hvs_lt]
  have hne : Nonempty {v : ℕ // v ∈ vertexIds σ} :=
    ⟨⟨vertexOf σ (⟨0, hE⟩, false), (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩⟩⟩
  have hneQ : Nonempty (Quotient (vCompSetoid σ T)) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
  have hposQ : 0 < Fintype.card (Quotient (vCompSetoid σ T)) := Fintype.card_pos_iff.2 hneQ
  unfold vCompCount
  constructor
  · intro hcard u hu v hv
    have hsub : Subsingleton (Quotient (vCompSetoid σ T)) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (vCompSetoid σ T) ⟨u, hu⟩) (Quotient.mk (vCompSetoid σ T) ⟨v, hv⟩))
  · intro hall
    have hsub : Subsingleton (Quotient (vCompSetoid σ T)) :=
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y => Quotient.sound (hall x.1 x.2 y.1 y.2)⟩
    have hle1 : Fintype.card (Quotient (vCompSetoid σ T)) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    omega

/-- Every step of `σ * alphaSub T` stays inside the same `T`-connected component of vertices. -/
theorem sameOrbit_alphaSub_imp_vComp (σ : Equiv.Perm (Dart E)) (T : Finset (Fin E))
    {d₁ d₂ : Dart E} (h : SameOrbit (σ * alphaSub T) d₁ d₂) :
    Relation.ReflTransGen (MapVAdj σ (fun e => decide (e ∈ T)))
      (vertexOf σ d₁) (vertexOf σ d₂) := by
  have hstep : ∀ d : Dart E,
      Relation.ReflTransGen (MapVAdj σ (fun e => decide (e ∈ T)))
        (vertexOf σ d) (vertexOf σ ((σ * alphaSub T) d)) := by
    intro d
    simp only [Equiv.Perm.mul_apply]
    have hσ : vertexOf σ (σ (alphaSub T d)) = vertexOf σ (alphaSub T d) :=
      (vertexOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, rfl⟩)
    rw [hσ]
    simp only [alphaSub, Equiv.coe_fn_mk]
    split_ifs with hd
    · rcases d with ⟨e, b⟩
      cases b
      · exact .single ⟨e, decide_eq_true hd, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨e, decide_eq_true hd, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hstep _)

/-- When `T` is a spanning tree of `σ`, `σ * alphaSub T` has a single cycle (`permOrbitCount = 1`). -/
theorem permOrbitCount_sigma_alphaSub_of_tree (hE : 0 < E) (σ : Equiv.Perm (Dart E))
    {T : Finset (Fin E)} (hT : T ∈ mapTrees σ) :
    permOrbitCount (σ * alphaSub T) = 1 := by
  classical
  simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hc1 : vCompCount σ T = 1 := (vCompCount_eq_one_iff hE σ T).2 hT.2
  -- Prove by induction on S ⊆ T: if numVertices σ = vCompCount σ S + S.card,
  -- then permOrbitCount (σ * alphaSub S) = vCompCount σ S
  suffices ∀ S : Finset (Fin E),
      numVertices σ = vCompCount σ S + S.card →
      permOrbitCount (σ * alphaSub S) = vCompCount σ S by
    rw [this T (by omega), hc1]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [alphaSub_empty, mul_one, vCompCount_empty, numVertices_eq_permOrbitCount]
  | @insert e S he ih =>
    intro heq
    rw [Finset.card_insert_of_notMem he] at heq
    have hnot : ¬ Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ S)))
        (vertexOf σ (e, false)) (vertexOf σ (e, true)) := by
      intro hsame
      have h1 := (vCompCount_insert σ S e).1 hsame
      have h2 := vCompCount_le_add_card σ S
      omega
    have hdec := (vCompCount_insert σ S e).2 hnot
    have hih := ih (by omega)
    have hnot_orb : ¬ SameOrbit (σ * alphaSub S) (e, false) (e, true) :=
      fun h => hnot (sameOrbit_alphaSub_imp_vComp σ S h)
    rw [alphaSub_insert he, ← mul_assoc]
    have hswap := permOrbitCount_mul_swap_of_not_same (σ * alphaSub S) hnot_orb
    omega

/-- In a planar map (`numVertices σ + numFaces σ = E + 2`), any edge subset `T ∉ mapTrees σ` has
at least `2` cycles in `σ * alphaSub T`. -/
theorem permOrbitCount_sigma_alphaSub_ge_two_of_not_tree (hE : 0 < E) (σ : Equiv.Perm (Dart E))
    (heuler : numVertices σ + numFaces σ = E + 2) {T : Finset (Fin E)} (hT : T ∉ mapTrees σ) :
    2 ≤ permOrbitCount (σ * alphaSub T) := by
  classical
  by_cases hconn : connectsVertices σ (fun e => decide (e ∈ T)) (vertexIds σ) = true
  · -- T connects all vertices, so T.card + 1 ≠ numVertices σ implies numVertices σ ≤ T.card
    have hc1 : vCompCount σ T = 1 := (vCompCount_eq_one_iff hE σ T).2 hconn
    have hle := vCompCount_le_add_card σ T
    have hne : T.card + 1 ≠ numVertices σ := fun h => by
      apply hT
      simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, hconn⟩
    have hVle : numVertices σ ≤ T.card := by omega
    have hF : numFaces σ = permOrbitCount ((σ * alphaSub T) * alphaSub Tᶜ) := by
      rw [mul_assoc, alphaSub_mul_compl, numFaces_eq_permOrbitCount]; rfl
    have hbound := permOrbitCount_mul_alphaSub_le (σ * alphaSub T) Tᶜ
    have hcompl : T.card + Tᶜ.card = E := by
      rw [Finset.card_compl, Fintype.card_fin]; exact Nat.add_sub_cancel' (by
        have := Finset.card_le_univ T; simpa using this)
    rw [← hF] at hbound
    omega
  · -- T disconnects the vertices, so vCompCount σ T ≥ 2, and orbits of σ * alphaSub T surject onto components
    have hc_ne1 : vCompCount σ T ≠ 1 := fun h => hconn ((vCompCount_eq_one_iff hE σ T).1 h)
    have hneV : Nonempty {v : ℕ // v ∈ vertexIds σ} :=
      ⟨⟨vertexOf σ (⟨0, hE⟩, false), (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩⟩⟩
    have hc_pos : 0 < vCompCount σ T := by
      unfold vCompCount
      exact Fintype.card_pos_iff.2 ⟨Quotient.mk _ (Classical.arbitrary _)⟩
    have hc_ge2 : 2 ≤ vCompCount σ T := by omega
    let proj : Quotient (permOrbitSetoid (σ * alphaSub T)) → Quotient (vCompSetoid σ T) :=
      Quotient.lift
        (fun d => Quotient.mk (vCompSetoid σ T) ⟨vertexOf σ d, (vertexIds_mem_iff' σ _).2 ⟨d, rfl⟩⟩)
        (fun _ _ h => Quotient.sound (sameOrbit_alphaSub_imp_vComp σ T h))
    have hsurj : Function.Surjective proj := by
      intro q
      refine Quotient.inductionOn q fun ⟨v, hv⟩ => ?_
      obtain ⟨d, rfl⟩ := (vertexIds_mem_iff' σ v).1 hv
      exact ⟨Quotient.mk _ d, rfl⟩
    have hcard : vCompCount σ T ≤ permOrbitCount (σ * alphaSub T) := by
      unfold vCompCount
      rw [permOrbitCount_eq_card_quotient]
      exact Fintype.card_le_of_surjective proj hsurj
    omega

/-- Euler's formula from `PlanarNonsep`. -/
theorem euler_of_planarNonsep {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ) :
    numVertices σ + numFaces σ = E + 2 := by
  unfold PlanarNonsep isPlanarNonsepB at hσ
  simp only [Bool.and_eq_true, beq_iff_eq] at hσ
  exact hσ.1.1.2

/-- Every edge of a `PlanarNonsep` map has distinct vertex endpoints. -/
theorem loopless_of_planarNonsep {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ) (e : Fin E) :
    vertexOf σ (e, false) ≠ vertexOf σ (e, true) := by
  unfold PlanarNonsep isPlanarNonsepB isLoopless at hσ
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hσ
  exact hσ.1.2 e (List.mem_finRange e)

/-- No face of a `PlanarNonsep` map has length `1` (`facePerm σ` is fixed-point-free). -/
theorem facePerm_ne_self_of_planarNonsep {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ)
    (d : Dart E) : facePerm σ d ≠ d := by
  intro hfix
  have h1 : σ (oppositeDart d) = d := hfix
  have hsame : vertexOf σ (oppositeDart d) = vertexOf σ d :=
    (vertexOf_eq_iff_sameOrbit σ _ _).2 ⟨1, h1⟩
  rcases d with ⟨e, b⟩
  cases b
  · exact loopless_of_planarNonsep hσ e hsame.symm
  · exact loopless_of_planarNonsep hσ e hsame

/-- No vertex of a `PlanarNonsep` map with `E ≥ 2` has degree `1` (`σ` is fixed-point-free). -/
theorem sigma_ne_self_of_planarNonsep (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (d : Dart E) : σ d ≠ d := by
  intro hfix
  have hnocut : hasNoCutVertex σ = true := by
    unfold PlanarNonsep isPlanarNonsepB at hσ
    simp only [Bool.and_eq_true] at hσ
    exact hσ.2
  have horb : ∀ d' : Dart E, vertexOf σ d' = vertexOf σ d → d' = d := by
    intro d' hd'
    obtain ⟨k, hk⟩ := (vertexOf_eq_iff_sameOrbit σ d d').1 hd'.symm
    have hiter : ∀ n, σ^[n] d = d := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hiter] at hk
    exact hk.symm
  set v := vertexOf σ d
  set w := vertexOf σ (oppositeDart d)
  have hvw : v ≠ w := by
    rcases d with ⟨e, b⟩
    cases b
    · exact loopless_of_planarNonsep hσ e
    · exact (loopless_of_planarNonsep hσ e).symm
  -- Find another edge e' ≠ d.1
  have hex_e' : ∃ e' : Fin E, e' ≠ d.1 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin E) = d.1
    · exact ⟨⟨1, by omega⟩, fun h => by have := h.trans h0.symm; simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨e', he'⟩ := hex_e'
  have hne0 : vertexOf σ (e', false) ≠ v := fun h => he' (congrArg Prod.fst (horb _ h))
  have hne1 : vertexOf σ (e', true) ≠ v := fun h => he' (congrArg Prod.fst (horb _ h))
  have h01 : vertexOf σ (e', false) ≠ vertexOf σ (e', true) := loopless_of_planarNonsep hσ e'
  obtain ⟨z, hz_mem, hzv, hzw⟩ : ∃ z ∈ vertexIds σ, z ≠ v ∧ z ≠ w := by
    by_cases hw0 : vertexOf σ (e', false) = w
    · exact ⟨vertexOf σ (e', true), (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩, hne1,
        fun h => h01 (hw0.trans h.symm)⟩
    · exact ⟨vertexOf σ (e', false), (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩, hne0, hw0⟩
  have hw_mem : w ∈ vertexIds σ := (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩
  have hv_mem : v ∈ vertexIds σ := (vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩
  have hcw := List.all_eq_true.1 hnocut w hw_mem
  let ok : Fin E → Bool := fun e => vertexOf σ (e, false) != w && vertexOf σ (e, true) != w
  have hlt : ∀ u ∈ (vertexIds σ).filter (· != w), u < 2 * E := fun u hu => by
    obtain ⟨d', rfl⟩ := (vertexIds_mem_iff' σ u).1 (List.mem_filter.1 hu).1
    exact vertexOf_lt_two_mul σ d'
  have hrt := (connectsVertices_iff_rt σ ok _ hlt).1 hcw
    v (List.mem_filter.2 ⟨hv_mem, bne_iff_ne.2 hvw⟩)
    z (List.mem_filter.2 ⟨hz_mem, bne_iff_ne.2 hzw⟩)
  -- But no edge with ok e = true touches v!
  have hno_step : ∀ y, ¬ MapVAdj σ ok v y := by
    rintro y ⟨e, hok, ⟨hve, _⟩ | ⟨hve, _⟩⟩
    · have hed : (e, false) = d := horb (e, false) hve.symm
      have hdw : vertexOf σ (e, true) = w := by
        have : oppositeDart d = (e, true) := by rw [← hed]; rfl
        rw [← this]
      simp [ok, hdw] at hok
    · have hed : (e, true) = d := horb (e, true) hve.symm
      have hdw : vertexOf σ (e, false) = w := by
        have : oppositeDart d = (e, false) := by rw [← hed]; rfl
        rw [← this]
      simp [ok, hdw] at hok
  cases hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact hzv rfl
  | head hst _ => exact hno_step _ hst

/-- Deleting any single edge `e` of a `PlanarNonsep` map (`2 ≤ E`) leaves all vertices connected. -/
theorem connects_erase_of_planarNonsep (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (e : Fin E) :
    connectsVertices σ (fun f => decide (f ∈ (Finset.univ.erase e))) (vertexIds σ) = true := by
  have hnocut : hasNoCutVertex σ = true := by
    unfold PlanarNonsep isPlanarNonsepB at hσ
    simp only [Bool.and_eq_true] at hσ
    exact hσ.2
  have hvs_lt : ∀ v ∈ vertexIds σ, v < 2 * E := fun v hv => by
    obtain ⟨d, rfl⟩ := (vertexIds_mem_iff' σ v).1 hv
    exact vertexOf_lt_two_mul σ d
  rw [connectsVertices_iff_rt σ _ _ hvs_lt]
  set u₀ := vertexOf σ (e, false)
  set v₀ := vertexOf σ (e, true)
  have huv : u₀ ≠ v₀ := loopless_of_planarNonsep hσ e
  -- Since σ (e, false) ≠ (e, false), there is another edge at u₀ giving a neighbor w ∉ {u₀, v₀} or v₀
  have hdeg_u := sigma_ne_self_of_planarNonsep hE hσ (e, false)
  set d' := σ (e, false)
  have hd'_u : vertexOf σ d' = u₀ := (vertexOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, rfl⟩)
  have hd'_ne_e : d'.1 ≠ e := by
    intro h
    rcases hd'eq : d' with ⟨f, b⟩
    have hfe : f = e := by rw [hd'eq] at h; exact h
    rw [hfe] at hd'eq
    cases b
    · exact hdeg_u hd'eq
    · have : vertexOf σ (e, true) = u₀ := by rw [← hd'eq]; exact hd'_u
      exact huv this.symm
  set w := vertexOf σ (oppositeDart d')
  have hwu' : w ≠ u₀ := by
    rw [← hd'_u]
    rcases d' with ⟨f, b⟩
    cases b
    · exact (loopless_of_planarNonsep hσ f).symm
    · exact loopless_of_planarNonsep hσ f
  have hstep_uw : MapVAdj σ (fun f => decide (f ∈ Finset.univ.erase e)) u₀ w := by
    refine ⟨d'.1, by simp [hd'_ne_e], ?_⟩
    rcases hd'eq : d' with ⟨f, b⟩
    cases b
    · exact Or.inl ⟨by rw [← hd'_u, hd'eq], by simp [w, hd'eq, oppositeDart]⟩
    · exact Or.inr ⟨by rw [← hd'_u, hd'eq], by simp [w, hd'eq, oppositeDart]⟩
  -- Every vertex x ≠ u₀ is reachable from w without touching u₀ (hence without using e!)
  have hreach_avoid : ∀ x ∈ vertexIds σ, x ≠ u₀ →
      Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ Finset.univ.erase e))) w x := by
    intro x hx hxu
    have hcu := List.all_eq_true.1 hnocut u₀ ((vertexIds_mem_iff' σ _).2 ⟨(e, false), rfl⟩)
    let ok_u : Fin E → Bool := fun f => vertexOf σ (f, false) != u₀ && vertexOf σ (f, true) != u₀
    have hlt_u : ∀ z ∈ (vertexIds σ).filter (· != u₀), z < 2 * E := fun z hz =>
      hvs_lt z (List.mem_filter.1 hz).1
    have hw_mem : w ∈ (vertexIds σ).filter (· != u₀) :=
      List.mem_filter.2 ⟨(vertexIds_mem_iff' σ _).2 ⟨_, rfl⟩, bne_iff_ne.2 hwu'⟩
    have hx_mem : x ∈ (vertexIds σ).filter (· != u₀) :=
      List.mem_filter.2 ⟨hx, bne_iff_ne.2 hxu⟩
    have hrt := (connectsVertices_iff_rt σ ok_u _ hlt_u).1 hcu w hw_mem x hx_mem
    refine mapVAdj_rt_mono σ (fun f hf => ?_) hrt
    have hfe : f ≠ e := by
      rintro rfl
      simp [ok_u, u₀] at hf
    simp [hfe]
  intro x hx y hy
  have hto_u : ∀ z ∈ vertexIds σ,
      Relation.ReflTransGen (MapVAdj σ (fun f => decide (f ∈ Finset.univ.erase e))) u₀ z := by
    intro z hz
    by_cases hzu : z = u₀
    · rw [hzu]
    · exact (Relation.ReflTransGen.single hstep_uw).trans (hreach_avoid z hz hzu)
  exact (mapVAdj_rt_symm σ _ (hto_u x hx)).trans (hto_u y hy)

/-- Every edge of a `PlanarNonsep` map with `E ≥ 2` misses some spanning tree. -/
theorem exists_tree_avoiding_of_planarNonsep (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (e : Fin E) :
    ∃ T ∈ mapTrees σ, e ∉ T := by
  classical
  -- Choose a minimal connected subset T ⊆ univ.erase e
  let P : Finset (Fin E) → Prop := fun S =>
    e ∉ S ∧ connectsVertices σ (fun f => decide (f ∈ S)) (vertexIds σ) = true
  have hex : ∃ n, ∃ S : Finset (Fin E), S.card = n ∧ P S :=
    ⟨(Finset.univ.erase e).card, Finset.univ.erase e, rfl,
      Finset.notMem_erase e Finset.univ, connects_erase_of_planarNonsep hE hσ e⟩
  set n := Nat.find hex
  obtain ⟨T, hTcard, heT, hTconn⟩ := Nat.find_spec hex
  have hmin : ∀ f ∈ T, vCompCount σ (T.erase f) ≠ 1 := by
    intro f hf h1
    have hconn' := (vCompCount_eq_one_iff (by omega) σ (T.erase f)).1 h1
    have hlt : (T.erase f).card < n := by
      rw [Finset.card_erase_of_mem hf, hTcard]
      have : 0 < T.card := Finset.card_pos.2 ⟨f, hf⟩
      omega
    exact Nat.find_min hex hlt ⟨T.erase f, rfl, fun h => heT (Finset.erase_subset f T h), hconn'⟩
  -- Every f ∈ T has endpoints disconnected in T \ {f}, hence T.card + 1 = numVertices σ
  have hcard_eq : T.card + 1 = numVertices σ := by
    have hc1 : vCompCount σ T = 1 := (vCompCount_eq_one_iff (by omega) σ T).2 hTconn
    have hle := vCompCount_le_add_card σ T
    -- Suppose for contradiction numVertices σ ≤ T.card
    by_contra hne
    have hge : numVertices σ ≤ T.card := by omega
    -- Walk by induction on S ⊆ T: if numVertices σ < vCompCount σ S + S.card then some f ∈ S is redundant
    have hred : ∀ S : Finset (Fin E), vCompCount σ S + S.card > numVertices σ →
        ∃ f ∈ S, Relation.ReflTransGen (MapVAdj σ (fun g => decide (g ∈ S.erase f)))
          (vertexOf σ (f, false)) (vertexOf σ (f, true)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [vCompCount_empty]
      | @insert f S hf ih =>
        intro hgt
        rw [Finset.card_insert_of_notMem hf] at hgt
        by_cases hsame : Relation.ReflTransGen (MapVAdj σ (fun g => decide (g ∈ S)))
            (vertexOf σ (f, false)) (vertexOf σ (f, true))
        · refine ⟨f, Finset.mem_insert_self f S, ?_⟩
          rwa [Finset.erase_insert hf]
        · have hdec := (vCompCount_insert σ S f).2 hsame
          obtain ⟨g, hg, hgsame⟩ := ih (by omega)
          refine ⟨g, Finset.mem_insert_of_mem hg, ?_⟩
          refine mapVAdj_rt_mono σ (fun h hh => ?_) hgsame
          simp only [decide_eq_true_eq, Finset.mem_erase] at hh
          simp [Finset.mem_erase, Finset.mem_insert, hh.1, hh.2]
    obtain ⟨f, hf, hfsame⟩ := hred T (by omega)
    have h1 := (vCompCount_insert σ (T.erase f) f).1 hfsame
    rw [Finset.insert_erase hf, hc1] at h1
    exact hmin f hf h1.symm
  refine ⟨T, ?_, heT⟩
  simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hcard_eq, hTconn⟩

/-- No edge of a `PlanarNonsep` map (`2 ≤ E`) has the same face on both sides (bridgeless /
dual-loopless). -/
theorem bridgeless_of_planarNonsep (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (e : Fin E) :
    faceOf σ (e, false) ≠ faceOf σ (e, true) := by
  intro hsame
  obtain ⟨T, hT, heT⟩ := exists_tree_avoiding_of_planarNonsep hE hσ e
  have hT_orb : permOrbitCount (σ * alphaSub T) = 1 :=
    permOrbitCount_sigma_alphaSub_of_tree (by omega) σ hT
  have heTc : e ∈ Tᶜ := Finset.mem_compl.2 heT
  set R := Tᶜ.erase e
  have hR_card : R.card + 1 = Tᶜ.card := by
    rw [Finset.card_erase_of_mem heTc]
    have : 0 < Tᶜ.card := Finset.card_pos.2 ⟨e, heTc⟩
    omega
  have hT_card : T.card + 1 = numVertices σ := by
    simp only [mapTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact hT.1
  have hcompl : T.card + Tᶜ.card = E := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.add_sub_cancel' (by have := Finset.card_le_univ T; simpa using this)
  -- σ * alphaSub T * alphaSub R = facePerm σ * swap (e, F) (e, T)
  have hprod : (σ * alphaSub T) * alphaSub R = facePerm σ * Equiv.swap (e, false) (e, true) := by
    have h1 : alphaSub Tᶜ = alphaSub R * Equiv.swap (e, false) (e, true) := by
      have : insert e R = Tᶜ := Finset.insert_erase heTc
      rw [← this, alphaSub_insert (Finset.notMem_erase e Tᶜ)]
    have h2 : (σ * alphaSub T) * alphaSub Tᶜ = facePerm σ := by
      rw [mul_assoc, alphaSub_mul_compl]; rfl
    rw [h1, ← mul_assoc] at h2
    rw [← h2, mul_assoc]; simp
  have hbound := permOrbitCount_mul_alphaSub_le (σ * alphaSub T) R
  rw [hT_orb, hprod] at hbound
  have hsame_orb : SameOrbit (facePerm σ) (e, false) (e, true) :=
    (faceOf_eq_iff_sameOrbit σ _ _).1 hsame
  have hsplit := permOrbitCount_mul_swap_of_same (facePerm σ) hsame_orb (fun h => by cases h)
  rw [hsplit, ← numFaces_eq_permOrbitCount] at hbound
  have heuler := euler_of_planarNonsep hσ
  omega

end PlanarStructure

/-! ### 4. Exact Hemisphere–Hemisphere Edge Cardinality (`hemisphereEdges_card`) -/

section HemisphereEdges

variable {E : ℕ}

theorem card_nerveEdgeId : Fintype.card (NerveEdgeId E) = 3 * E := by
  rw [Fintype.card_sum, card_dart_eq, Fintype.card_fin]; ring

theorem card_polyEdge : Fintype.card (PolyEdge E) = 6 * E := by
  rw [Fintype.card_prod, card_dart_eq, Fintype.card_fin]; ring

/-- Every element of the list `nerveEdges σ diag` is realized by a `NerveEdgeId E`. -/
theorem exists_nerveEdgeId_of_mem_nerveEdges (σ : Equiv.Perm (Dart E))
    (diag : Fin E → Bool) {uv : ℕ × ℕ} (huv : uv ∈ nerveEdges σ diag) :
    ∃ vStar : NerveEdgeId E, nerveEdgeEndpoints σ diag vStar = uv := by
  unfold nerveEdges at huv
  simp only [List.mem_append, List.mem_map] at huv
  rcases huv with ⟨d, _, rfl⟩ | ⟨e, _, rfl⟩
  · exact ⟨.inl d, rfl⟩
  · exact ⟨.inr e, rfl⟩

/-- The number of polyhedron edges lying on white face `x` equals the nerve degree `nerveDeg σ diag x`. -/
theorem card_polyEdge_whiteFace (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (x : ℕ) :
    (Finset.univ.filter fun p : PolyEdge E => polyEdgeWhiteFace σ diag p = x).card =
      nerveDeg σ diag x := by
  classical
  -- Split PolyEdge E = Dart E × Fin 3 by k ∈ {0, 1, 2}
  have hsplit3 : (Finset.univ.filter fun p : PolyEdge E => polyEdgeWhiteFace σ diag p = x).card =
      (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 0) = x).card +
      (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 1) = x).card +
      (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 2) = x).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
  -- Rewrite nerveDeg into a sum of 4 Finset cardinalities (corner-1, corner-2, diag-1, diag-2)
  have hnd : nerveDeg σ diag x =
      (Finset.univ.filter fun d : Dart E => vertexOf σ d = x).card +
      (Finset.univ.filter fun d : Dart E => faceNode E (faceOf σ d) = x).card +
      (Finset.univ.filter fun e : Fin E => (diagonalOf σ (diag e) e).1 = x).card +
      (Finset.univ.filter fun e : Fin E => (diagonalOf σ (diag e) e).2 = x).card := by
    unfold nerveDeg nerveEdges
    simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
    have hl1 : ∀ p : Dart E → Bool, ((allDarts E).filter p).length =
        (Finset.univ.filter fun d : Dart E => p d = true).card := list_filter_allDarts_length
    have hl2 : ∀ p : Fin E → Bool, ((List.finRange E).filter p).length =
        (Finset.univ.filter fun e : Fin E => p e = true).card := fun p => by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange E).filter p)]
      congr 1; ext e; simp
    rw [hl1, hl1, hl2, hl2]
    simp only [Function.comp_def, beq_iff_eq]
    omega
  -- Combine k = 0 and k = 2: for every dart d, {whiteFace(d, 0), whiteFace(d, 2)} = {v(d), fNode(f(d))}
  have h02 : (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 0) = x).card +
      (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 2) = x).card =
      (Finset.univ.filter fun d : Dart E => vertexOf σ d = x).card +
      (Finset.univ.filter fun d : Dart E => faceNode E (faceOf σ d) = x).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold polyEdgeWhiteFace
    cases diag d.1 <;> simp [add_comm]
  -- Match k = 1 against diag-1 + diag-2 via oppositeDart bijection
  have h1 : (Finset.univ.filter fun d : Dart E => polyEdgeWhiteFace σ diag (d, 1) = x).card =
      (Finset.univ.filter fun e : Fin E => (diagonalOf σ (diag e) e).1 = x).card +
      (Finset.univ.filter fun e : Fin E => (diagonalOf σ (diag e) e).2 = x).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hsum_dart : ∀ f : Dart E → ℕ, ∑ d : Dart E, f d = ∑ e : Fin E, (f (e, false) + f (e, true)) := by
      intro f
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [add_comm]
    rw [hsum_dart]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold polyEdgeWhiteFace diagonalOf oppositeDart
    cases diag e <;> simp [add_comm]
  omega

/-- Each dark triangle `τ` of a `PlanarNonsep` map (`2 ≤ E`) has three distinct white faces,
including both endpoints of any of its three ideal vertices `darkTriVerts σ diag τ k`. -/
private theorem darkTri_whiteFaces_distinct (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (diag : Fin E → Bool) (τ : DarkTri E) :
    polyEdgeWhiteFace σ diag (τ, 0) ≠ polyEdgeWhiteFace σ diag (τ, 1) ∧
    polyEdgeWhiteFace σ diag (τ, 0) ≠ polyEdgeWhiteFace σ diag (τ, 2) ∧
    polyEdgeWhiteFace σ diag (τ, 1) ≠ polyEdgeWhiteFace σ diag (τ, 2) := by
  rcases τ with ⟨e, b⟩
  unfold polyEdgeWhiteFace oppositeDart
  cases diag e
  · -- path diagonal: k=0 is v(e, b), k=1 is fNode(f(e, !b)), k=2 is fNode(f(e, b))
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨vertexOf_ne_faceNode σ _ _, vertexOf_ne_faceNode σ _ _, fun h => ?_⟩
    have hf : faceOf σ (e, !b) = faceOf σ (e, b) := by unfold faceNode at h; omega
    cases b
    · exact bridgeless_of_planarNonsep hE hσ e hf.symm
    · exact bridgeless_of_planarNonsep hE hσ e hf
  · -- bundle diagonal: k=0 is fNode(f(e, b)), k=1 is v(e, !b), k=2 is v(e, b)
    simp only [↓reduceIte]
    refine ⟨(vertexOf_ne_faceNode σ _ _).symm, (vertexOf_ne_faceNode σ _ _).symm, fun h => ?_⟩
    cases b
    · exact loopless_of_planarNonsep hσ e h.symm
    · exact loopless_of_planarNonsep hσ e h

private theorem faceOf_sigma_opposite (σ : Equiv.Perm (Dart E)) (d : Dart E) :
    faceOf σ (σ (oppositeDart d)) = faceOf σ d :=
  (faceOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, rfl⟩)

private theorem faceOf_sigma (σ : Equiv.Perm (Dart E)) (d : Dart E) :
    faceOf σ (σ d) = faceOf σ (oppositeDart d) := by
  have : σ d = facePerm σ (oppositeDart d) := by
    simp [facePerm, Equiv.Perm.mul_apply, oppositeDart]
  rw [this]
  exact (faceOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, rfl⟩)

private theorem vertexOf_sigma (σ : Equiv.Perm (Dart E)) (d : Dart E) :
    vertexOf σ (σ d) = vertexOf σ d :=
  (vertexOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, rfl⟩)

theorem memDarkTri_eq_true_iff (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool)
    (vStar : NerveEdgeId E) (τ : DarkTri E) :
    memDarkTri σ diag vStar τ = true ↔ ∃ k : Fin 3, darkTriVerts σ diag τ k = vStar := by
  unfold memDarkTri
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk

private theorem darkTri_whiteFace_count_of_mem (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (hσ : PlanarNonsep σ) (diag : Fin E → Bool) {τ : DarkTri E} {vStar : NerveEdgeId E}
    (hmem : memDarkTri σ diag vStar τ = true) :
    (Finset.univ.filter fun j : Fin 3 =>
      polyEdgeWhiteFace σ diag (τ, j) = (nerveEdgeEndpoints σ diag vStar).1).card = 1 ∧
    (Finset.univ.filter fun j : Fin 3 =>
      polyEdgeWhiteFace σ diag (τ, j) = (nerveEdgeEndpoints σ diag vStar).2).card = 1 := by
  obtain ⟨k, rfl⟩ := (memDarkTri_eq_true_iff σ diag vStar τ).1 hmem
  have ⟨h01, h02, h12⟩ := darkTri_whiteFaces_distinct hE hσ diag τ
  have hcard1 : ∀ (a : Fin 3),
      (Finset.univ.filter fun j : Fin 3 =>
        polyEdgeWhiteFace σ diag (τ, j) = polyEdgeWhiteFace σ diag (τ, a)).card = 1 := by
    intro a
    have heq : (Finset.univ.filter fun j : Fin 3 =>
        polyEdgeWhiteFace σ diag (τ, j) = polyEdgeWhiteFace σ diag (τ, a)) = {a} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases a <;> fin_cases j <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
    rw [heq, Finset.card_singleton]
  rcases τ with ⟨e, b⟩
  have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk012 with rfl | rfl | rfl
  · -- k = 0: vStar = Sum.inr e
    cases hd : diag e
    · -- path diagonal: endpoints = (fNode(f(e, F)), fNode(f(e, T)))
      cases b
      · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, false) 0)).1 =
            polyEdgeWhiteFace σ diag ((e, false), 2) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, hd]
        have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, false) 0)).2 =
            polyEdgeWhiteFace σ diag ((e, false), 1) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, oppositeDart, hd]
        rw [h1, h2]; exact ⟨hcard1 2, hcard1 1⟩
      · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, true) 0)).1 =
            polyEdgeWhiteFace σ diag ((e, true), 1) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, oppositeDart, hd]
        have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, true) 0)).2 =
            polyEdgeWhiteFace σ diag ((e, true), 2) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, hd]
        rw [h1, h2]; exact ⟨hcard1 1, hcard1 2⟩
    · -- bundle diagonal: endpoints = (v(e, F), v(e, T))
      cases b
      · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, false) 0)).1 =
            polyEdgeWhiteFace σ diag ((e, false), 2) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, hd]
        have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, false) 0)).2 =
            polyEdgeWhiteFace σ diag ((e, false), 1) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, oppositeDart, hd]
        rw [h1, h2]; exact ⟨hcard1 2, hcard1 1⟩
      · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, true) 0)).1 =
            polyEdgeWhiteFace σ diag ((e, true), 1) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, oppositeDart, hd]
        have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, true) 0)).2 =
            polyEdgeWhiteFace σ diag ((e, true), 2) := by
          simp [darkTriVerts, nerveEdgeEndpoints, diagonalOf, polyEdgeWhiteFace, hd]
        rw [h1, h2]; exact ⟨hcard1 1, hcard1 2⟩
  · -- k = 1: vStar = Sum.inl (e, b), endpoints = (v(e, b), fNode(f(e, b)))
    cases hd : diag e
    · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 1)).1 =
          polyEdgeWhiteFace σ diag ((e, b), 0) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd]
      have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 1)).2 =
          polyEdgeWhiteFace σ diag ((e, b), 2) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd]
      rw [h1, h2]; exact ⟨hcard1 0, hcard1 2⟩
    · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 1)).1 =
          polyEdgeWhiteFace σ diag ((e, b), 2) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd]
      have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 1)).2 =
          polyEdgeWhiteFace σ diag ((e, b), 0) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd]
      rw [h1, h2]; exact ⟨hcard1 2, hcard1 0⟩
  · -- k = 2: vStar = Sum.inl (if diag e then σ (oppositeDart (e, b)) else σ (e, b))
    cases hd : diag e
    · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 2)).1 =
          polyEdgeWhiteFace σ diag ((e, b), 0) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd, vertexOf_sigma]
      have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 2)).2 =
          polyEdgeWhiteFace σ diag ((e, b), 1) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd, faceOf_sigma]
      rw [h1, h2]; exact ⟨hcard1 0, hcard1 1⟩
    · have h1 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 2)).1 =
          polyEdgeWhiteFace σ diag ((e, b), 1) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd, vertexOf_sigma]
      have h2 : (nerveEdgeEndpoints σ diag (darkTriVerts σ diag (e, b) 2)).2 =
          polyEdgeWhiteFace σ diag ((e, b), 0) := by
        simp [darkTriVerts, nerveEdgeEndpoints, polyEdgeWhiteFace, hd, faceOf_sigma_opposite]
      rw [h1, h2]; exact ⟨hcard1 1, hcard1 0⟩

/-- Every ideal vertex `vStar` of `P(σ, diag)` lies on exactly `2` dark triangles. -/
theorem card_darkTri_mem (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ)
    (diag : Fin E → Bool) (vStar : NerveEdgeId E) :
    (Finset.univ.filter fun τ : DarkTri E => memDarkTri σ diag vStar τ = true).card = 2 := by
  cases vStar with
  | inr e =>
    have heq : (Finset.univ.filter fun τ : DarkTri E => memDarkTri σ diag (.inr e) τ = true) =
        {(e, false), (e, true)} := by
      ext ⟨f, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memDarkTri_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · simp only [darkTriVerts, Sum.inr.injEq] at hk
          cases b <;> simp [hk]
        · simp [darkTriVerts] at hk
        · simp [darkTriVerts] at hk
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨0, rfl⟩
    rw [heq, Finset.card_pair (fun h => by cases h)]
  | inl d =>
    let d' := σ⁻¹ d
    let τ₂ : DarkTri E := (d'.1, if diag d'.1 then !d'.2 else d'.2)
    have hτ₂_ne : d ≠ τ₂ := by
      intro h
      cases hd' : diag d'.1
      · simp only [τ₂, hd', Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] at h
        have : σ d = d := by
          have := congrArg σ h
          simpa [d'] using this
        exact sigma_ne_self_of_planarNonsep hE hσ d this
      · simp only [τ₂, hd', ↓reduceIte] at h
        have h1 : oppositeDart d' = d := by change (d'.1, !d'.2) = d; exact h.symm
        have h2 : facePerm σ d = d := by
          unfold facePerm
          simp only [Equiv.Perm.mul_apply, alphaPerm_apply]
          conv_lhs => rw [← h1]
          have : oppositeDart (oppositeDart d') = d' := Prod.ext rfl (Bool.not_not _)
          rw [this]
          simp [d']
        exact facePerm_ne_self_of_planarNonsep hσ d h2
    have hτ₂_side : (if diag τ₂.1 then σ (oppositeDart τ₂) else σ τ₂) = d := by
      dsimp only [τ₂]
      cases diag d'.1
      · simp [d']
      · simp [oppositeDart, d']
    have heq : (Finset.univ.filter fun τ : DarkTri E => memDarkTri σ diag (.inl d) τ = true) =
        {d, τ₂} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memDarkTri_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · simp [darkTriVerts] at hk
        · simp only [darkTriVerts, Sum.inl.injEq] at hk
          exact Or.inl hk
        · simp only [darkTriVerts, Sum.inl.injEq] at hk
          right
          cases hdiag : diag τ.1
          · simp only [hdiag, Bool.false_eq_true, ↓reduceIte] at hk
            have h1 : τ = d' := by
              have := congrArg (⇑σ⁻¹) hk
              simpa [d'] using this
            rw [h1] at hdiag ⊢
            simp [τ₂, hdiag]
          · simp only [hdiag, ↓reduceIte] at hk
            have h1 : oppositeDart τ = d' := by
              have := congrArg (⇑σ⁻¹) hk
              simpa [d'] using this
            have hfst : τ.1 = d'.1 := by rw [← h1]; rfl
            rw [hfst] at hdiag
            rcases τ with ⟨e, b⟩
            simp only [oppositeDart] at h1
            have he : e = d'.1 := congrArg Prod.fst h1
            have hb : b = !d'.2 := by have := congrArg Prod.snd h1; cases b <;> simp_all
            rw [he, hb]
            simp [τ₂, hdiag]
      · rintro (rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, by simp [darkTriVerts, hτ₂_side]⟩
    rw [heq, Finset.card_pair hτ₂_ne]

/-- **Exact hemisphere–hemisphere edge cardinality theorem (`lem:nerve-bound` combinatorics)**:
For every `2 ≤ t`, every nonseparable planar map `σ : Equiv.Perm (Dart t)`, every diagonal choice
`diag : Fin t → Bool`, and every nerve edge `vStar : NerveEdgeId t` with endpoints `(u, v)`,
1. `2 ≤ nerveDeg σ diag u` and `2 ≤ nerveDeg σ diag v`,
2. `nerveDeg σ diag u + nerveDeg σ diag v ≤ 6 * t - 2`, and
3. `(hemisphereEdges σ diag vStar).card = 6 * t - 2 - (nerveDeg σ diag u + nerveDeg σ diag v)`. -/
theorem hemisphereEdges_card_and_bounds {t : ℕ} (ht : 2 ≤ t)
    (σ : Equiv.Perm (Dart t)) (hσ : PlanarNonsep σ)
    (diag : Fin t → Bool) (vStar : NerveEdgeId t) :
    let uv := nerveEdgeEndpoints σ diag vStar
    2 ≤ nerveDeg σ diag uv.1 ∧
    2 ≤ nerveDeg σ diag uv.2 ∧
    nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2 ≤ 6 * t - 2 ∧
    (hemisphereEdges σ diag vStar).card =
      6 * t - 2 - (nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2) := by
  classical
  set uv := nerveEdgeEndpoints σ diag vStar
  have huv_ne : uv.1 ≠ uv.2 := by
    cases vStar with
    | inl d => exact vertexOf_ne_faceNode σ d d
    | inr e =>
      dsimp only [uv, nerveEdgeEndpoints, diagonalOf]
      cases diag e
      · intro h
        simp only [Bool.false_eq_true, ↓reduceIte, faceNode] at h
        exact bridgeless_of_planarNonsep ht hσ e (by omega)
      · simp only [↓reduceIte]
        exact loopless_of_planarNonsep hσ e
  let A : Finset (PolyEdge t) := Finset.univ.filter fun p => memDarkTri σ diag vStar p.1 = true
  let B₁ : Finset (PolyEdge t) := Finset.univ.filter fun p => polyEdgeWhiteFace σ diag p = uv.1
  let B₂ : Finset (PolyEdge t) := Finset.univ.filter fun p => polyEdgeWhiteFace σ diag p = uv.2
  have hcardA : A.card = 6 := by
    have hprod : A = (Finset.univ.filter fun τ : DarkTri t => memDarkTri σ diag vStar τ = true) ×ˢ
        (Finset.univ : Finset (Fin 3)) := by
      ext ⟨τ, k⟩; simp [A]
    rw [hprod, Finset.card_product, card_darkTri_mem ht hσ diag vStar, Finset.card_univ,
      Fintype.card_fin]
  have hcardB₁ : B₁.card = nerveDeg σ diag uv.1 := card_polyEdge_whiteFace σ diag uv.1
  have hcardB₂ : B₂.card = nerveDeg σ diag uv.2 := card_polyEdge_whiteFace σ diag uv.2
  have hdisjB : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact huv_ne (hp1.symm.trans hp2)
  have hcardAB₁ : (A ∩ B₁).card = 2 := by
    have hsum : (A ∩ B₁).card =
        ∑ τ ∈ Finset.univ.filter (fun τ : DarkTri t => memDarkTri σ diag vStar τ = true),
          (Finset.univ.filter fun j : Fin 3 => polyEdgeWhiteFace σ diag (τ, j) = uv.1).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨τ, j⟩ hp
        simp only [A, B₁, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp.1, hp.2]
      · intro ⟨τ₁, j₁⟩ _ ⟨τ₂, j₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨τ, j⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨(τ, j), by simp [A, B₁, h.1, h.2], rfl⟩
    rw [hsum]
    have hconst : ∀ τ ∈ Finset.univ.filter (fun τ : DarkTri t => memDarkTri σ diag vStar τ = true),
        (Finset.univ.filter fun j : Fin 3 => polyEdgeWhiteFace σ diag (τ, j) = uv.1).card = 1 := by
      intro τ hτ
      exact (darkTri_whiteFace_count_of_mem ht hσ diag (Finset.mem_filter.1 hτ).2).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      card_darkTri_mem ht hσ diag vStar]
  have hcardAB₂ : (A ∩ B₂).card = 2 := by
    have hsum : (A ∩ B₂).card =
        ∑ τ ∈ Finset.univ.filter (fun τ : DarkTri t => memDarkTri σ diag vStar τ = true),
          (Finset.univ.filter fun j : Fin 3 => polyEdgeWhiteFace σ diag (τ, j) = uv.2).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨τ, j⟩ hp
        simp only [A, B₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp.1, hp.2]
      · intro ⟨τ₁, j₁⟩ _ ⟨τ₂, j₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨τ, j⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨(τ, j), by simp [A, B₂, h.1, h.2], rfl⟩
    rw [hsum]
    have hconst : ∀ τ ∈ Finset.univ.filter (fun τ : DarkTri t => memDarkTri σ diag vStar τ = true),
        (Finset.univ.filter fun j : Fin 3 => polyEdgeWhiteFace σ diag (τ, j) = uv.2).card = 1 := by
      intro τ hτ
      exact (darkTri_whiteFace_count_of_mem ht hσ diag (Finset.mem_filter.1 hτ).2).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      card_darkTri_mem ht hσ diag vStar]
  have hd₁ : 2 ≤ nerveDeg σ diag uv.1 := by
    rw [← hcardB₁, ← hcardAB₁]; exact Finset.card_le_card Finset.inter_subset_right
  have hd₂ : 2 ≤ nerveDeg σ diag uv.2 := by
    rw [← hcardB₂, ← hcardAB₂]; exact Finset.card_le_card Finset.inter_subset_right
  have hcard_union : (A ∪ (B₁ ∪ B₂)).card = 2 + nerveDeg σ diag uv.1 + nerveDeg σ diag uv.2 := by
    have h1 := Finset.card_union_add_card_inter A (B₁ ∪ B₂)
    have h2 : A ∩ (B₁ ∪ B₂) = (A ∩ B₁) ∪ (A ∩ B₂) := Finset.inter_union_distrib_left A B₁ B₂
    have hdisjAB : Disjoint (A ∩ B₁) (A ∩ B₂) :=
      hdisjB.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [h2, Finset.card_union_of_disjoint hdisjAB, Finset.card_union_of_disjoint hdisjB,
      hcardA, hcardB₁, hcardB₂, hcardAB₁, hcardAB₂] at h1
    omega
  have hcompl : hemisphereEdges σ diag vStar = (A ∪ (B₁ ∪ B₂))ᶜ := by
    ext p
    simp only [hemisphereEdges, A, B₁, B₂, uv, Finset.mem_compl, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    rw [Bool.eq_false_iff]
  have hle_univ : (A ∪ (B₁ ∪ B₂)).card ≤ 6 * t := by
    calc (A ∪ (B₁ ∪ B₂)).card ≤ (Finset.univ : Finset (PolyEdge t)).card :=
          Finset.card_le_univ _
      _ = 6 * t := by rw [Finset.card_univ, card_polyEdge]
  have hhemi : (hemisphereEdges σ diag vStar).card =
      6 * t - (A ∪ (B₁ ∪ B₂)).card := by
    rw [hcompl, Finset.card_compl, card_polyEdge]
  refine ⟨hd₁, hd₂, by omega, ?_⟩
  rw [hhemi, hcard_union]
  omega

/-- Standalone cardinality form of `hemisphereEdges_card_and_bounds`. -/
theorem hemisphereEdges_card {t : ℕ} (ht : 2 ≤ t)
    (σ : Equiv.Perm (Dart t)) (hσ : PlanarNonsep σ)
    (diag : Fin t → Bool) (vStar : NerveEdgeId t) :
    (hemisphereEdges σ diag vStar).card =
      6 * t - 2 - (nerveDeg σ diag (nerveEdgeEndpoints σ diag vStar).1 +
                   nerveDeg σ diag (nerveEdgeEndpoints σ diag vStar).2) :=
  (hemisphereEdges_card_and_bounds ht σ hσ diag vStar).2.2.2

end HemisphereEdges

/-! ### 5. Pure-Kernel Admissibility from Twist-Reducedness (`admissible_of_twistReduced`) -/

section Admissibility

variable {E : ℕ}

private theorem orbit_card_eq_two_invol {g : Equiv.Perm (Dart E)} {d : Dart E}
    (hlen : ((allDarts E).filter fun x => orbitLabel g x == orbitLabel g d).length = 2)
    (hne : g d ≠ d) : g (g d) = d := by
  have hcard : (Finset.univ.filter fun x : Dart E => orbitLabel g x = orbitLabel g d).card = 2 := by
    rw [list_filter_allDarts_length] at hlen
    simpa [beq_iff_eq] using hlen
  let S := Finset.univ.filter fun x : Dart E => orbitLabel g x = orbitLabel g d
  have hd : d ∈ S := by simp [S]
  have hgd : g d ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (orbitLabel_eq_iff_sameOrbit g _ _).2 (sameOrbit_symm ⟨1, rfl⟩)
  have hggd : g (g d) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (orbitLabel_eq_iff_sameOrbit g _ _).2 (sameOrbit_symm ⟨2, rfl⟩)
  have hsub : ({d, g d} : Finset (Dart E)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heqS : S = {d, g d} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne.symm])).symm
  rw [heqS, Finset.mem_insert, Finset.mem_singleton] at hggd
  rcases hggd with h | h
  · exact h
  · exact absurd (g.injective h) hne

/-- Two edges meeting at a degree-2 vertex of a `PlanarNonsep` map (`2 ≤ E`) are distinct edges
sharing both adjacent faces (same path diagonal up to swap). -/
private theorem degTwo_same_faces (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ)
    {d : Dart E} (hdeg : vertexDegree σ (vertexOf σ d) = 2) :
    d.1 ≠ (σ d).1 ∧
    (diagonalOf σ false d.1 = diagonalOf σ false (σ d).1 ∨
     diagonalOf σ false d.1 = (diagonalOf σ false (σ d).1).swap) := by
  have hne : σ d ≠ d := sigma_ne_self_of_planarNonsep hE hσ d
  have hinv : σ (σ d) = d := orbit_card_eq_two_invol hdeg hne
  have hed : d.1 ≠ (σ d).1 := by
    intro h
    rcases hd : d with ⟨e, b⟩
    rcases hsd : σ (e, b) with ⟨f, c⟩
    have hfe : e = f := by rw [hd, hsd] at h; exact h
    subst hfe
    cases b <;> cases c
    · rw [hd] at hne; exact hne hsd
    · have : vertexOf σ (e, true) = vertexOf σ (e, false) :=
        (vertexOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, hsd⟩)
      exact loopless_of_planarNonsep hσ e this.symm
    · have : vertexOf σ (e, false) = vertexOf σ (e, true) :=
        (vertexOf_eq_iff_sameOrbit σ _ _).2 (sameOrbit_symm ⟨1, hsd⟩)
      exact loopless_of_planarNonsep hσ e this
    · rw [hd] at hne; exact hne hsd
  have hf1 : faceOf σ (σ d) = faceOf σ (oppositeDart d) := faceOf_sigma σ d
  have hf2 : faceOf σ d = faceOf σ (oppositeDart (σ d)) := by
    have := faceOf_sigma σ (σ d); rw [hinv] at this; exact this
  refine ⟨hed, ?_⟩
  rcases d with ⟨e₁, b₁⟩
  rcases hsd : σ (e₁, b₁) with ⟨e₂, b₂⟩
  rw [hsd] at hf1 hf2
  dsimp only [diagonalOf, oppositeDart] at hf1 hf2 ⊢
  cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true] at hf1 hf2
  · right; simp [Prod.swap, hf1, hf2]
  · left; simp [hf1, hf2]
  · left; simp [hf1, hf2]
  · right; simp [Prod.swap, hf1, hf2]

/-- Two edges on a face of length 2 in a `PlanarNonsep` map (`2 ≤ E`) are distinct edges sharing
both vertex endpoints (same bundle diagonal up to swap). -/
private theorem faceTwo_same_verts (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)} (hσ : PlanarNonsep σ)
    {d : Dart E} (hlen : faceLength σ (faceOf σ d) = 2) :
    d.1 ≠ (facePerm σ d).1 ∧
    (diagonalOf σ true d.1 = diagonalOf σ true (facePerm σ d).1 ∨
     diagonalOf σ true d.1 = (diagonalOf σ true (facePerm σ d).1).swap) := by
  have hne : facePerm σ d ≠ d := facePerm_ne_self_of_planarNonsep hσ d
  have hinv : facePerm σ (facePerm σ d) = d := orbit_card_eq_two_invol hlen hne
  have hed : d.1 ≠ (facePerm σ d).1 := by
    intro h
    rcases hd : d with ⟨e, b⟩
    rcases hfd : facePerm σ (e, b) with ⟨f, c⟩
    have hfe : e = f := by rw [hd, hfd] at h; exact h
    subst hfe
    cases b <;> cases c
    · rw [hd] at hne; exact hne hfd
    · have : σ (e, true) = (e, true) := hfd
      exact sigma_ne_self_of_planarNonsep hE hσ (e, true) this
    · have : σ (e, false) = (e, false) := hfd
      exact sigma_ne_self_of_planarNonsep hE hσ (e, false) this
    · rw [hd] at hne; exact hne hfd
  have hv1 : vertexOf σ (facePerm σ d) = vertexOf σ (oppositeDart d) := by
    show vertexOf σ (σ (oppositeDart d)) = _; exact vertexOf_sigma σ _
  have hv2 : vertexOf σ d = vertexOf σ (oppositeDart (facePerm σ d)) := by
    conv_lhs => rw [← hinv]
    show vertexOf σ (σ (oppositeDart (facePerm σ d))) = _
    exact vertexOf_sigma σ _
  refine ⟨hed, ?_⟩
  rcases d with ⟨e₁, b₁⟩
  rcases hfd : facePerm σ (e₁, b₁) with ⟨e₂, b₂⟩
  rw [hfd] at hv1 hv2
  dsimp only [diagonalOf, oppositeDart] at hv1 hv2 ⊢
  cases b₁ <;> cases b₂ <;> simp only [Bool.not_false, Bool.not_true] at hv1 hv2
  · right; simp [Prod.swap, hv1, hv2]
  · left; simp [hv1, hv2]
  · left; simp [hv1, hv2]
  · right; simp [Prod.swap, hv1, hv2]

/-- **Pure-kernel admissibility from Lackenby twist-reducedness (Advisory A3)**:
For every nonseparable planar map (`2 ≤ E`), if every twist region has positive size, single
crossings carry the canonical `.bundle` label, and the diagram is twist-reduced (no two distinct
twist regions share a 2-crossing flype pair of black or white regions), then `Admissible X` holds
automatically (both `forcedMerge = false` and `∀ e, minimumSize ≤ X.size` are proved). -/
theorem admissible_of_twistReduced {E : ℕ} (hE : 2 ≤ E) (X : TaitDatum E)
    (h_planar : PlanarNonsep X.σ)
    (h_pos : ∀ e, 1 ≤ X.size e)
    (h_one : ∀ e, X.size e = 1 → X.lab e = .bundle)
    (h_tr : twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true) :
    Admissible X := by
  have htr_pair : ∀ e f : Fin E, e ≠ f →
      ¬ (canBundle X.lab (fun i => decide (X.size i = 1)) e = true ∧
         canBundle X.lab (fun i => decide (X.size i = 1)) f = true ∧
         (diagonalOf X.σ true e = diagonalOf X.σ true f ∨
          diagonalOf X.σ true e = (diagonalOf X.σ true f).swap)) ∧
      ¬ (canPath X.lab (fun i => decide (X.size i = 1)) e = true ∧
         canPath X.lab (fun i => decide (X.size i = 1)) f = true ∧
         (diagonalOf X.σ false e = diagonalOf X.σ false f ∨
          diagonalOf X.σ false e = (diagonalOf X.σ false f).swap)) := by
    intro e f hne
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h_tr e (List.mem_finRange e))
      f (List.mem_finRange f)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.not_eq_true',
      Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h1
    constructor
    · rintro ⟨hb1, hb2, hdiag⟩
      rcases h1.1 with (h | h) | h
      · exact Bool.false_ne_true (h.symm.trans hb1)
      · exact Bool.false_ne_true (h.symm.trans hb2)
      · rcases hdiag with h' | h' <;> simp [h'] at h
    · rintro ⟨hp1, hp2, hdiag⟩
      rcases h1.2 with (h | h) | h
      · exact Bool.false_ne_true (h.symm.trans hp1)
      · exact Bool.false_ne_true (h.symm.trans hp2)
      · rcases hdiag with h' | h' <;> simp [h'] at h
  refine ⟨?_, ?_, h_one, h_tr⟩
  · -- forcedMerge X.σ X.lab = false
    rw [Bool.eq_false_iff]
    intro hfm
    unfold forcedMerge at hfm
    rw [List.any_eq_true] at hfm
    obtain ⟨d, _, hd⟩ := hfm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hd
    rcases hd with ⟨⟨⟨hfl, hb1⟩, hb2⟩, _⟩ | ⟨⟨⟨hvd, hp1⟩, hp2⟩, _⟩
    · obtain ⟨hne, hdiag⟩ := faceTwo_same_verts hE h_planar hfl
      exact (htr_pair d.1 (facePerm X.σ d).1 hne).1
        ⟨by simp [canBundle, hb1], by simp [canBundle, hb2], hdiag⟩
    · obtain ⟨hne, hdiag⟩ := degTwo_same_faces hE h_planar hvd
      exact (htr_pair d.1 (X.σ d).1 hne).2
        ⟨by simp [canPath, hp1], by simp [canPath, hp2], hdiag⟩
  · -- ∀ e, minimumSize X.σ X.lab e ≤ X.size e
    intro e
    unfold minimumSize
    split_ifs with hpath hdeg
    · have hne1 : X.size e ≠ 1 := fun h1 => by
        have := h_one e h1; rw [hpath] at this; cases this
      have := h_pos e; omega
    · by_contra hlt
      have hsz1 : X.size e = 1 := by have := h_pos e; omega
      rw [List.any_eq_true] at hdeg
      obtain ⟨d, _, hd⟩ := hdeg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
      obtain ⟨⟨rfl, hvd⟩, hp2⟩ := hd
      obtain ⟨hne, hdiag⟩ := degTwo_same_faces hE h_planar hvd
      exact (htr_pair d.1 (X.σ d).1 hne).2
        ⟨by simp [canPath, hsz1], by simp [canPath, hp2], hdiag⟩
    · exact h_pos e

end Admissibility

/-! ### 6. Pure-Kernel Determinant Parity from Medial Link Components (`odd_tau_iff_linkComponentCount_eq_one`) -/

section DeterminantParity

variable {E : ℕ}

/-- Number of spanning trees of `σ` consistent with edge-state assignment `st`:
every `.del` edge is excluded from `T` and every `.con` edge is included in `T`. -/
def stateTau (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) : ℕ :=
  ((mapTrees σ).filter fun T =>
    (∀ e, st e = .del → e ∉ T) ∧ (∀ e, st e = .con → e ∈ T)).card

private theorem finset_odd_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    simp [Finset.mem_insert]

theorem odd_tau_iff_odd_stateTau (X : TaitDatum E) :
    Odd X.tau ↔ Odd (stateTau X.σ (edgeStateOf X)) := by
  classical
  have hterm_odd : ∀ T : Finset (Fin E),
      Odd (treeTermNat X.lab X.size T) ↔
        (∀ e, edgeStateOf X e = .del → e ∉ T) ∧ (∀ e, edgeStateOf X e = .con → e ∈ T) := by
    intro T
    unfold treeTermNat
    rw [finset_odd_prod]
    constructor
    · intro h
      refine ⟨fun e he hmem => ?_, fun e he => by_contra fun hnot => ?_⟩
      · unfold edgeStateOf at he
        by_cases hmod : X.size e % 2 = 1
        · simp [hmod] at he
        · simp only [hmod, ↓reduceIte] at he
          cases hl : X.lab e with
          | path => rw [hl] at he; cases he
          | bundle =>
            have hodd := h e ((mem_activeSet_iff X.lab T e).2 (Or.inl ⟨hl, hmem⟩))
            rw [Nat.odd_iff] at hodd
            exact hmod hodd
      · unfold edgeStateOf at he
        by_cases hmod : X.size e % 2 = 1
        · simp [hmod] at he
        · simp only [hmod, ↓reduceIte] at he
          cases hl : X.lab e with
          | bundle => rw [hl] at he; cases he
          | path =>
            have hodd := h e ((mem_activeSet_iff X.lab T e).2 (Or.inr ⟨hl, hnot⟩))
            rw [Nat.odd_iff] at hodd
            exact hmod hodd
    · rintro ⟨hdel, hcon⟩ e he
      rw [mem_activeSet_iff] at he
      rw [Nat.odd_iff]
      by_contra hne
      rcases he with ⟨hl, hmem⟩ | ⟨hl, hnot⟩
      · exact hdel e (by simp [edgeStateOf, hne, hl]) hmem
      · exact hnot (hcon e (by simp [edgeStateOf, hne, hl]))
  have hmod : X.tau % 2 = stateTau X.σ (edgeStateOf X) % 2 := by
    unfold TaitDatum.tau weightedTauNat stateTau
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hcongr : ∀ T ∈ mapTrees X.σ,
        treeTermNat X.lab X.size T % 2 =
          if (∀ e, edgeStateOf X e = .del → e ∉ T) ∧ (∀ e, edgeStateOf X e = .con → e ∈ T)
          then 1 else 0 := by
      intro T _
      by_cases h : Odd (treeTermNat X.lab X.size T)
      · rw [ite_eq_left ((hterm_odd T).1 h), Nat.odd_iff.1 h]
      · rw [ite_eq_right (fun hc => h ((hterm_odd T).2 hc))]
        rw [Nat.odd_iff] at h; omega
    rw [Finset.sum_congr rfl hcongr]
  rw [Nat.odd_iff, Nat.odd_iff, hmod]

/-- Splitting a `.cross` edge into `.del` and `.con` splits `stateTau` additively. -/
theorem stateTau_cross_eq (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) {e : Fin E}
    (he : st e = .cross) :
    stateTau σ st =
      stateTau σ (Function.update st e .del) + stateTau σ (Function.update st e .con) := by
  classical
  unfold stateTau
  have hdel : ((mapTrees σ).filter fun T =>
      (∀ f, Function.update st e .del f = .del → f ∉ T) ∧
      (∀ f, Function.update st e .del f = .con → f ∈ T)) =
      ((mapTrees σ).filter fun T =>
        (∀ f, st f = .del → f ∉ T) ∧ (∀ f, st f = .con → f ∈ T)).filter (fun T => e ∉ T) := by
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, hd, hc⟩
      refine ⟨⟨hT, fun f hf => ?_, fun f hf => ?_⟩, hd e (by simp)⟩
      · have hne : f ≠ e := fun h => by rw [h, he] at hf; cases hf
        exact hd f (by simp [hne, hf])
      · have hne : f ≠ e := fun h => by rw [h, he] at hf; cases hf
        exact hc f (by simp [hne, hf])
    · rintro ⟨⟨hT, hd, hc⟩, heT⟩
      refine ⟨hT, fun f hf => ?_, fun f hf => ?_⟩
      · by_cases hfe : f = e
        · subst hfe; exact heT
        · simp [hfe] at hf; exact hd f hf
      · by_cases hfe : f = e
        · subst hfe; simp at hf
        · simp [hfe] at hf; exact hc f hf
  have hcon : ((mapTrees σ).filter fun T =>
      (∀ f, Function.update st e .con f = .del → f ∉ T) ∧
      (∀ f, Function.update st e .con f = .con → f ∈ T)) =
      ((mapTrees σ).filter fun T =>
        (∀ f, st f = .del → f ∉ T) ∧ (∀ f, st f = .con → f ∈ T)).filter (fun T => e ∈ T) := by
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, hd, hc⟩
      refine ⟨⟨hT, fun f hf => ?_, fun f hf => ?_⟩, hc e (by simp)⟩
      · have hne : f ≠ e := fun h => by rw [h, he] at hf; cases hf
        exact hd f (by simp [hne, hf])
      · have hne : f ≠ e := fun h => by rw [h, he] at hf; cases hf
        exact hc f (by simp [hne, hf])
    · rintro ⟨⟨hT, hd, hc⟩, heT⟩
      refine ⟨hT, fun f hf => ?_, fun f hf => ?_⟩
      · by_cases hfe : f = e
        · subst hfe; simp at hf
        · simp [hfe] at hf; exact hd f hf
      · by_cases hfe : f = e
        · subst hfe; exact heT
        · simp [hfe] at hf; exact hc f hf
  rw [hdel, hcon, add_comm]
  set S := (mapTrees σ).filter fun T =>
    (∀ f, st f = .del → f ∉ T) ∧ (∀ f, st f = .con → f ∈ T)
  have hunion : S.filter (fun T => e ∈ T) ∪ S.filter (fun T => e ∉ T) = S := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter fun T => e ∈ T) (S.filter fun T => e ∉ T) := by
    rw [Finset.disjoint_left]; intro T h1 h2; exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Medial adjacency between half-strands under involutions `C` and `E_inv`. -/
private def InvAdj {β : Type*} (C E_inv : Equiv.Perm β) (x y : β) : Prop :=
  y = C x ∨ y = E_inv x

private def invSetoid {β : Type*} (C E_inv : Equiv.Perm β)
    (hC : ∀ x, C (C x) = x) (hE : ∀ x, E_inv (E_inv x) = x) : Setoid β where
  r := Relation.ReflTransGen (InvAdj C E_inv)
  iseqv :=
    ⟨fun _ => .refl,
     fun h => by
       induction h with
       | refl => exact .refl
       | @tail a b _ hst ih =>
         rcases hst with rfl | rfl
         · exact (Relation.ReflTransGen.single (r := InvAdj C E_inv) (Or.inl (hC a).symm)).trans ih
         · exact (Relation.ReflTransGen.single (r := InvAdj C E_inv) (Or.inr (hE a).symm)).trans ih,
     fun h1 h2 => h1.trans h2⟩

private theorem perm_iter_inv_cancel {β : Type*} (π : Equiv.Perm β) :
    ∀ (k : ℕ) (z : β), (⇑π)^[k] ((⇑(π⁻¹))^[k] z) = z
  | 0, _ => rfl
  | k + 1, z => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h1 : π (π⁻¹ ((⇑(π⁻¹))^[k] z)) = (⇑(π⁻¹))^[k] z := by simp
    rw [h1]
    exact perm_iter_inv_cancel π k z

/-- For two fixed-point-free involutions `C, E_inv` on a finite type `β`, `permOrbitCount (C * E_inv)`
is twice the number of connected components of `(C, E_inv)`. -/
private theorem permOrbitCount_eq_two_mul_invComps {β : Type*} [Fintype β] [DecidableEq β]
    (C E_inv : Equiv.Perm β)
    (hC2 : ∀ x, C (C x) = x) (hE2 : ∀ x, E_inv (E_inv x) = x)
    (hCne : ∀ x, C x ≠ x) (hEne : ∀ x, E_inv x ≠ x) :
    permOrbitCount (C * E_inv) =
      2 * (letI := Classical.decRel (invSetoid C E_inv hC2 hE2).r
           Fintype.card (Quotient (invSetoid C E_inv hC2 hE2))) := by
  classical
  set π := C * E_inv
  have hE_conj : ∀ k x, E_inv ((⇑π)^[k] x) = (⇑(π⁻¹))^[k] (E_inv x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have h1 : E_inv (π ((⇑π)^[k] x)) = π⁻¹ (E_inv ((⇑π)^[k] x)) := by
        have hCinv : C⁻¹ = C := Equiv.ext fun z => by
          apply C.injective; simp [hC2]
        have hEinv : E_inv⁻¹ = E_inv := Equiv.ext fun z => by
          apply E_inv.injective; simp [hE2]
        show E_inv (C (E_inv _)) = (C * E_inv)⁻¹ (E_inv _)
        rw [mul_inv_rev, hEinv, hCinv]
        simp
      exact h1
  -- E_inv never maps a π-orbit to itself
  have hE_diff : ∀ x, ¬ SameOrbit π x (E_inv x) := by
    intro x ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      cases k with
      | zero => exact hEne x hk.symm
      | succ k =>
        cases k with
        | zero =>
          simp only [π] at hk
          exact hCne (E_inv x) hk
        | succ m =>
          have h1 : π ((⇑π)^[m] (π x)) = E_inv x := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at hk
            exact hk
          have h2 : C (E_inv ((⇑π)^[m] (C (E_inv x)))) = E_inv x := h1
          have h3 : E_inv ((⇑π)^[m] (C (E_inv x))) = C (E_inv x) := by
            have := congrArg C h2; rwa [hC2] at this
          exact ih m (by omega) (C (E_inv x)) (by
            have := congrArg E_inv h3; rwa [hE2] at this)
  -- Every π-step is 2 InvAdj steps, so SameOrbit π x y → invSetoid x y
  have hpi_to_inv : ∀ x y, SameOrbit π x y → (invSetoid C E_inv hC2 hE2).r x y := by
    rintro x y ⟨k, rfl⟩
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)
  -- Every invSetoid relation is either SameOrbit π x y or SameOrbit π x (E_inv y)
  have hinv_cases : ∀ x y, (invSetoid C E_inv hC2 hE2).r x y →
      SameOrbit π x y ∨ SameOrbit π x (E_inv y) := by
    intro x y h
    induction h with
    | refl => exact Or.inl (sameOrbit_refl π x)
    | @tail a b _ hst ih =>
      rcases hst with rfl | rfl
      · rcases ih with h1 | h2
        · right
          have hCa : E_inv (C a) = π⁻¹ a := by
            have hCinv : C⁻¹ = C := Equiv.ext fun z => by
              apply C.injective; simp [hC2]
            have hEinv : E_inv⁻¹ = E_inv := Equiv.ext fun z => by
              apply E_inv.injective; simp [hE2]
            show E_inv (C a) = (C * E_inv)⁻¹ a
            rw [mul_inv_rev, hEinv, hCinv]; rfl
          rw [hCa]
          exact sameOrbit_trans h1 (sameOrbit_symm ⟨1, by simp⟩)
        · left
          exact sameOrbit_trans h2 ⟨1, by simp [π, hE2]⟩
      · rcases ih with h1 | h2
        · exact Or.inr (by rwa [hE2])
        · exact Or.inl h2
  -- Map Quotient (permOrbitSetoid π) to Quotient (invSetoid) is exact 2-to-1
  let proj : Quotient (permOrbitSetoid π) → Quotient (invSetoid C E_inv hC2 hE2) :=
    Quotient.lift (Quotient.mk (invSetoid C E_inv hC2 hE2))
      (fun _ _ h => Quotient.sound (hpi_to_inv _ _ h))
  let flipQ : Quotient (permOrbitSetoid π) → Quotient (permOrbitSetoid π) :=
    Quotient.lift (fun x => Quotient.mk (permOrbitSetoid π) (E_inv x))
      (fun x y ⟨k, hk⟩ => Quotient.sound (by
        have h1 : E_inv ((⇑π)^[k] x) = E_inv y := congrArg E_inv hk
        rw [hE_conj] at h1
        exact sameOrbit_symm ⟨k, by
          have := congrArg (⇑π)^[k] h1
          rw [perm_iter_inv_cancel] at this
          exact this.symm⟩))
  have hfiber : ∀ c : Quotient (invSetoid C E_inv hC2 hE2),
      (Finset.univ.filter fun q : Quotient (permOrbitSetoid π) => proj q = c).card = 2 := by
    intro c
    refine Quotient.inductionOn c fun x => ?_
    let q₁ : Quotient (permOrbitSetoid π) := Quotient.mk _ x
    let q₂ : Quotient (permOrbitSetoid π) := Quotient.mk _ (E_inv x)
    have hq12 : q₁ ≠ q₂ := fun h => hE_diff x (Quotient.exact h)
    have hset : (Finset.univ.filter fun q : Quotient (permOrbitSetoid π) =>
        proj q = Quotient.mk _ x) = {q₁, q₂} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine Quotient.inductionOn q fun y => ?_
      constructor
      · intro h
        have hrel := Quotient.exact h
        rcases hinv_cases x y (Setoid.symm' (invSetoid C E_inv hC2 hE2) hrel) with h1 | h2
        · exact Or.inl (Quotient.sound (sameOrbit_symm h1))
        · exact Or.inr (Quotient.sound (by
            have := sameOrbit_symm h2
            -- SameOrbit π (E_inv y) x → SameOrbit π y (E_inv x)
            rcases this with ⟨k, hk⟩
            have h1 := congrArg E_inv hk
            rw [hE_conj, hE2] at h1
            exact sameOrbit_symm ⟨k, by
              have := congrArg (⇑π)^[k] h1
              rw [perm_iter_inv_cancel] at this
              exact this.symm⟩))
      · rintro (h | h)
        · exact Quotient.sound (hpi_to_inv _ _ (Quotient.exact h))
        · exact Quotient.sound ((hpi_to_inv _ _ (Quotient.exact h)).tail (Or.inr (hE2 x).symm))
    rw [hset, Finset.card_pair hq12]
  rw [permOrbitCount_eq_card_quotient]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun c _ => hfiber c), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- Orbit count of `π⁻¹` equals orbit count of `π`. -/
private theorem permOrbitCount_inv {β : Type*} [Fintype β] [DecidableEq β] (π : Equiv.Perm β) :
    permOrbitCount π⁻¹ = permOrbitCount π := by
  classical
  have hiff : ∀ x y : β, SameOrbit π⁻¹ x y ↔ SameOrbit π x y := by
    intro x y
    have hinv : ∀ k a b, (⇑(π⁻¹))^[k] a = b → (⇑π)^[k] b = a := by
      intro k
      induction k with
      | zero => intro a b h; exact h.symm
      | succ k ih =>
        intro a b h
        rw [Function.iterate_succ_apply'] at h
        have h1 : π b = (⇑(π⁻¹))^[k] a := by rw [← h]; simp
        rw [Function.iterate_succ_apply, h1]
        exact ih a ((⇑(π⁻¹))^[k] a) rfl
    constructor
    · rintro ⟨k, hk⟩; exact sameOrbit_symm ⟨k, hinv k x y hk⟩
    · rintro ⟨k, hk⟩
      have hsym := sameOrbit_symm ⟨k, hk⟩
      rcases hsym with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 : ∀ n a b, (⇑π)^[n] a = b → (⇑(π⁻¹))^[n] b = a := by
        intro n
        induction n with
        | zero => intro a b h; exact h.symm
        | succ n ih =>
          intro a b h
          rw [Function.iterate_succ_apply'] at h
          have h1 : π⁻¹ b = (⇑π)^[n] a := by rw [← h]; simp
          rw [Function.iterate_succ_apply, h1]
          exact ih a ((⇑π)^[n] a) rfl
      exact h2 m y x hm
  let eqv : Quotient (permOrbitSetoid π⁻¹) ≃ Quotient (permOrbitSetoid π) :=
    { toFun := Quotient.lift (Quotient.mk (permOrbitSetoid π))
        (fun _ _ h => Quotient.sound ((hiff _ _).1 h))
      invFun := Quotient.lift (Quotient.mk (permOrbitSetoid π⁻¹))
        (fun _ _ h => Quotient.sound ((hiff _ _).2 h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  rw [permOrbitCount_eq_card_quotient, permOrbitCount_eq_card_quotient]
  exact Fintype.card_congr eqv

/-- A permutation on `β × Bool` preserving the `Bool` coordinate has orbit count equal to the sum
of orbit counts on the `false` and `true` fibers. -/
private theorem permOrbitCount_prod_bool {β : Type*} [Fintype β] [DecidableEq β]
    (π : Equiv.Perm (β × Bool)) (π₀ π₁ : Equiv.Perm β)
    (h0 : ∀ x, π (x, false) = (π₀ x, false)) (h1 : ∀ x, π (x, true) = (π₁ x, true)) :
    permOrbitCount π = permOrbitCount π₀ + permOrbitCount π₁ := by
  classical
  have hiter0 : ∀ k x, π^[k] (x, false) = (π₀^[k] x, false) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h0]
  have hiter1 : ∀ k x, π^[k] (x, true) = (π₁^[k] x, true) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h1]
  have hiff0 : ∀ x y, SameOrbit π (x, false) (y, false) ↔ SameOrbit π₀ x y := fun x y => by
    constructor
    · rintro ⟨k, hk⟩; rw [hiter0] at hk; exact ⟨k, congrArg Prod.fst hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hiter0, hk]⟩
  have hiff1 : ∀ x y, SameOrbit π (x, true) (y, true) ↔ SameOrbit π₁ x y := fun x y => by
    constructor
    · rintro ⟨k, hk⟩; rw [hiter1] at hk; exact ⟨k, congrArg Prod.fst hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hiter1, hk]⟩
  have hne01 : ∀ x y, ¬ SameOrbit π (x, false) (y, true) := fun x y ⟨k, hk⟩ => by
    rw [hiter0] at hk; exact Bool.false_ne_true (congrArg Prod.snd hk)
  let eqv : Quotient (permOrbitSetoid π) ≃
      Quotient (permOrbitSetoid π₀) ⊕ Quotient (permOrbitSetoid π₁) :=
    { toFun := Quotient.lift
        (fun p => match p.2 with
          | false => Sum.inl (Quotient.mk (permOrbitSetoid π₀) p.1)
          | true => Sum.inr (Quotient.mk (permOrbitSetoid π₁) p.1))
        (fun ⟨x, bx⟩ ⟨y, by_⟩ h => by
          cases bx <;> cases by_
          · exact congrArg Sum.inl (Quotient.sound ((hiff0 x y).1 h))
          · exact absurd h (hne01 x y)
          · exact absurd (sameOrbit_symm h) (hne01 y x)
          · exact congrArg Sum.inr (Quotient.sound ((hiff1 x y).1 h)))
      invFun := Sum.elim
        (Quotient.lift (fun x => Quotient.mk (permOrbitSetoid π) (x, false))
          (fun x y h => Quotient.sound ((hiff0 x y).2 h)))
        (Quotient.lift (fun x => Quotient.mk (permOrbitSetoid π) (x, true))
          (fun x y h => Quotient.sound ((hiff1 x y).2 h)))
      left_inv := fun q => Quotient.inductionOn q fun ⟨x, b⟩ => by cases b <;> rfl
      right_inv := fun s => by
        cases s with
        | inl q => exact Quotient.inductionOn q fun _ => rfl
        | inr q => exact Quotient.inductionOn q fun _ => rfl }
  rw [permOrbitCount_eq_card_quotient, permOrbitCount_eq_card_quotient,
    permOrbitCount_eq_card_quotient, Fintype.card_congr eqv, Fintype.card_sum]

/-- Helper: if `z, w` do not share a `π`-orbit with `x` or `y`, then `SameOrbit (π * swap x y) z w
↔ SameOrbit π z w`. -/
private theorem sameOrbit_mul_swap_of_disjoint {β : Type*} [Fintype β] [DecidableEq β]
    (π : Equiv.Perm β) {x y z w : β}
    (hzx : ¬ SameOrbit π z x) (hzy : ¬ SameOrbit π z y) :
    SameOrbit (π * Equiv.swap x y) z w ↔ SameOrbit π z w := by
  have hav : ∀ k, ∀ j < k, π^[j] z ≠ x ∧ π^[j] z ≠ y := fun _ j _ =>
    ⟨fun h => hzx ⟨j, h⟩, fun h => hzy ⟨j, h⟩⟩
  constructor
  · rintro ⟨k, hk⟩
    rw [iterate_mul_swap_of_avoid k z (hav k)] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [iterate_mul_swap_of_avoid k z (hav k), hk]⟩

/-- Helper: when `¬ SameOrbit π x y`, multiplying by `swap x y` puts `x`'s orbit and `y`'s orbit
into the same orbit of `π * swap x y`. -/
private theorem sameOrbit_mul_swap_merge {β : Type*} [Fintype β] [DecidableEq β]
    (π : Equiv.Perm β) {x y u v : β}
    (hnot : ¬ SameOrbit π x y) (hux : SameOrbit π u x) (hvy : SameOrbit π v y) :
    SameOrbit (π * Equiv.swap x y) u v := by
  set π' := π * Equiv.swap x y
  -- First show SameOrbit π' x y (as in permOrbitCount_mul_swap_of_not_same)
  have hxy' : SameOrbit π' x y := by
    obtain ⟨p, hp, hpy⟩ := perm_exists_pos_period π y
    have hex : ∃ k, 0 < k ∧ π^[k] y = y := ⟨p, hp, hpy⟩
    set b := Nat.find hex
    have hb_pos : 0 < b := (Nat.find_spec hex).1
    have hb_eq : π^[b] y = y := (Nat.find_spec hex).2
    refine ⟨b, ?_⟩
    cases hb : b with
    | zero => rw [hb] at hb_pos; omega
    | succ m =>
      rw [Function.iterate_succ_apply]
      have h0 : π' x = π y := by simp [π', Equiv.Perm.mul_apply]
      rw [h0, iterate_mul_swap_of_avoid m (π y) (fun i hi => by
        refine ⟨fun hx => hnot (sameOrbit_symm ⟨i + 1, by simpa [Function.iterate_succ_apply] using hx⟩),
          fun hy => Nat.find_min hex (by omega : i + 1 < b)
            ⟨Nat.zero_lt_succ i, by simpa [Function.iterate_succ_apply] using hy⟩⟩)]
      rw [← Function.iterate_succ_apply]
      change (⇑π)^[m + 1] y = y
      rw [← hb]
      exact hb_eq
  -- Any w in Orb_π(x) is in Orb_{π'}(x): walk from w to x avoiding x, y by minimal positive step
  have hto_x : ∀ w, SameOrbit π w x → SameOrbit π' w x := by
    intro w hwx
    by_cases hw : w = x
    · rw [hw]; exact sameOrbit_refl π' x
    · have hex : ∃ k, π^[k] w = x := hwx
      set k := Nat.find hex
      have hk : π^[k] w = x := Nat.find_spec hex
      refine ⟨k, ?_⟩
      rw [iterate_mul_swap_of_avoid k w (fun j hj =>
        ⟨fun hx => Nat.find_min hex hj hx,
         fun hy => hnot (sameOrbit_trans (sameOrbit_symm hwx) ⟨j, hy⟩)⟩), hk]
  -- Similarly any w in Orb_π(y) is in Orb_{π'}(y)
  have hto_y : ∀ w, SameOrbit π w y → SameOrbit π' w y := by
    intro w hwy
    by_cases hw : w = y
    · rw [hw]; exact sameOrbit_refl π' y
    · have hex : ∃ k, π^[k] w = y := hwy
      set k := Nat.find hex
      have hk : π^[k] w = y := Nat.find_spec hex
      refine ⟨k, ?_⟩
      rw [iterate_mul_swap_of_avoid k w (fun j hj =>
        ⟨fun hx => hnot (sameOrbit_trans (sameOrbit_symm ⟨j, hx⟩) hwy),
         fun hy => Nat.find_min hex hj hy⟩), hk]
  exact sameOrbit_trans (hto_x u hux) (sameOrbit_trans hxy' (sameOrbit_symm (hto_y v hvy)))

/-- `medialOrbitCount σ st` is always even (two directed orbits per undirected link component). -/
theorem even_medialOrbitCount (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) :
    Even (medialOrbitCount σ st) := by
  have hC2 : ∀ p : Dart E × Bool, medialCornerInv σ (medialCornerInv σ p) = p := fun ⟨d, b⟩ => by
    cases b <;> simp [medialCornerInv]
  have hCne : ∀ p : Dart E × Bool, medialCornerInv σ p ≠ p := fun ⟨d, b⟩ => by
    cases b <;> simp [medialCornerInv]
  have hE2 : ∀ p : Dart E × Bool, medialEdgeInv st (medialEdgeInv st p) = p := fun ⟨⟨f, b⟩, t⟩ => by
    dsimp [medialEdgeInv, oppositeDart]; cases st f <;> simp
  have hEne : ∀ p : Dart E × Bool, medialEdgeInv st p ≠ p := fun ⟨⟨f, b⟩, t⟩ => by
    dsimp [medialEdgeInv, oppositeDart]; cases st f <;> cases b <;> cases t <;> simp
  rw [medialOrbitCount_eq_permOrbitCount, medialPerm,
    permOrbitCount_eq_two_mul_invComps _ _ hC2 hE2 hCne hEne]
  exact ⟨_, two_mul _⟩

/-- **3-matchings-of-4-points parity lemma**: splitting a `.cross` edge `e` into `.del` and
`.con` flips the single-component indicator `medialOrbitCount = 2` additively mod 2. -/
private theorem medialOrbitCount_cross_parity (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState)
    {e : Fin E} (he : st e = .cross) :
    (medialOrbitCount σ st = 2) ↔
      ((medialOrbitCount σ (Function.update st e .del) = 2) ↔
        ¬ (medialOrbitCount σ (Function.update st e .con) = 2)) := by
  classical
  set stD := Function.update st e .del
  set stC := Function.update st e .con
  rw [medialOrbitCount_eq_permOrbitCount, medialOrbitCount_eq_permOrbitCount,
    medialOrbitCount_eq_permOrbitCount]
  set π₀ := medialPerm σ st
  set a : Dart E × Bool := ((e, false), false)
  set b : Dart E × Bool := ((e, false), true)
  set c : Dart E × Bool := ((e, true), false)
  set d : Dart E × Bool := ((e, true), true)
  have hpos : 0 < permOrbitCount π₀ := by
    rw [permOrbitCount_eq_card_quotient]
    exact Fintype.card_pos_iff.2 ⟨Quotient.mk _ a⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have had : a ≠ d := by simp [a, d]
  have hbc : b ≠ c := by simp [b, c]
  have hbd : b ≠ d := by simp [b, d]
  have hcd : c ≠ d := by simp [c, d]
  -- Express medialPerm σ stD and medialPerm σ stC as π₀ times two disjoint swaps
  have hπD : medialPerm σ stD = (π₀ * Equiv.swap a d) * Equiv.swap b c := by
    refine Equiv.ext fun ⟨⟨f, fb⟩, s⟩ => ?_
    simp only [medialPerm, π₀, Equiv.Perm.mul_apply, mul_assoc]
    apply congrArg (medialCornerInv σ)
    by_cases hfe : f = e
    · subst hfe
      cases fb <;> cases s <;>
        simp [stD, a, b, c, d, medialEdgeInv, he, Equiv.swap_apply_def]
    · have hne_a : ((f, fb), s) ≠ a := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_b : ((f, fb), s) ≠ b := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_c : ((f, fb), s) ≠ c := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_d : ((f, fb), s) ≠ d := fun h => hfe (congrArg (fun p => p.1.1) h)
      rw [Equiv.swap_apply_of_ne_of_ne hne_b hne_c, Equiv.swap_apply_of_ne_of_ne hne_a hne_d]
      simp [stD, hfe, medialEdgeInv]
  have hπC : medialPerm σ stC = (π₀ * Equiv.swap a b) * Equiv.swap c d := by
    refine Equiv.ext fun ⟨⟨f, fb⟩, s⟩ => ?_
    simp only [medialPerm, π₀, Equiv.Perm.mul_apply, mul_assoc]
    apply congrArg (medialCornerInv σ)
    by_cases hfe : f = e
    · subst hfe
      cases fb <;> cases s <;>
        simp [stC, a, b, c, d, medialEdgeInv, he, Equiv.swap_apply_def]
    · have hne_a : ((f, fb), s) ≠ a := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_b : ((f, fb), s) ≠ b := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_c : ((f, fb), s) ≠ c := fun h => hfe (congrArg (fun p => p.1.1) h)
      have hne_d : ((f, fb), s) ≠ d := fun h => hfe (congrArg (fun p => p.1.1) h)
      rw [Equiv.swap_apply_of_ne_of_ne hne_c hne_d, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      simp [stC, hfe, medialEdgeInv]
  -- Properties of E₀ := medialEdgeInv st on π₀-orbits
  set C := medialCornerInv σ
  set E₀ := medialEdgeInv st
  have hC2 : ∀ p, C (C p) = p := fun ⟨p1, p2⟩ => by cases p2 <;> simp [C, medialCornerInv]
  have hCne : ∀ p, C p ≠ p := fun ⟨p1, p2⟩ => by cases p2 <;> simp [C, medialCornerInv]
  have hE2 : ∀ p, E₀ (E₀ p) = p := fun ⟨⟨f, b1⟩, t⟩ => by
    dsimp [E₀, medialEdgeInv, oppositeDart]; cases st f <;> simp
  have hEne : ∀ p, E₀ p ≠ p := fun ⟨⟨f, b1⟩, t⟩ => by
    dsimp [E₀, medialEdgeInv, oppositeDart]; cases st f <;> cases b1 <;> cases t <;> simp
  have hE_conj : ∀ k x, E₀ ((⇑π₀)^[k] x) = (⇑(π₀⁻¹))^[k] (E₀ x) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have hCinv : C⁻¹ = C := Equiv.ext fun z => C.injective (by simp [hC2])
      have hEinv : E₀⁻¹ = E₀ := Equiv.ext fun z => E₀.injective (by simp [hE2])
      show E₀ (C (E₀ _)) = (C * E₀)⁻¹ (E₀ _)
      rw [mul_inv_rev, hEinv, hCinv]; simp
  have hE_diff : ∀ x, ¬ SameOrbit π₀ x (E₀ x) := by
    intro x ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      cases k with
      | zero => exact hEne x hk.symm
      | succ k =>
        cases k with
        | zero => exact hCne (E₀ x) hk
        | succ m =>
          have h1 : C (E₀ ((⇑π₀)^[m] (C (E₀ x)))) = E₀ x := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at hk
            exact hk
          have h2 : E₀ ((⇑π₀)^[m] (C (E₀ x))) = C (E₀ x) := by
            have := congrArg C h1; rwa [hC2] at this
          exact ih m (by omega) (C (E₀ x)) (by
            have := congrArg E₀ h2; rwa [hE2] at this)
  have hE_pres : ∀ x y, SameOrbit π₀ x y → SameOrbit π₀ (E₀ x) (E₀ y) := by
    intro x y ⟨k, hk⟩
    have h1 := congrArg E₀ hk
    rw [hE_conj] at h1
    exact sameOrbit_symm ⟨k, by
      have := congrArg (⇑π₀)^[k] h1
      rw [perm_iter_inv_cancel] at this
      exact this.symm⟩
  have hEa : E₀ a = c := by simp [E₀, medialEdgeInv, a, c, he]
  have hEb : E₀ b = d := by simp [E₀, medialEdgeInv, b, d, he]
  have hnot_ac : ¬ SameOrbit π₀ a c := hEa ▸ hE_diff a
  have hnot_bd : ¬ SameOrbit π₀ b d := hEb ▸ hE_diff b
  rw [hπD, hπC]
  -- Case split on SameOrbit π₀ a b vs SameOrbit π₀ a d vs neither!
  by_cases hs_ab : SameOrbit π₀ a b
  · -- Case 1: SameOrbit π₀ a b ⇒ SameOrbit π₀ c d, ¬ SameOrbit π₀ a d
    have hs_cd : SameOrbit π₀ c d := by rw [← hEa, ← hEb]; exact hE_pres a b hs_ab
    have hnot_ad : ¬ SameOrbit π₀ a d := fun h => hnot_bd (sameOrbit_trans (sameOrbit_symm hs_ab) h)
    have hnot_cb : ¬ SameOrbit π₀ c b := fun h => hnot_ac (sameOrbit_trans hs_ab (sameOrbit_symm h))
    -- πC = (π₀ * swap a b) * swap c d: both swaps split (+2)
    have hC1 := permOrbitCount_mul_swap_of_same π₀ hs_ab hab
    have hs_cd' : SameOrbit (π₀ * Equiv.swap a b) c d :=
      (sameOrbit_mul_swap_of_disjoint π₀ (fun h => hnot_ac (sameOrbit_symm h)) hnot_cb).2 hs_cd
    have hC2' := permOrbitCount_mul_swap_of_same (π₀ * Equiv.swap a b) hs_cd' hcd
    -- πD = (π₀ * swap a d) * swap b c: first merges (-1), second splits (+1)
    have hD1 := permOrbitCount_mul_swap_of_not_same π₀ hnot_ad
    have hs_bc' : SameOrbit (π₀ * Equiv.swap a d) b c :=
      sameOrbit_mul_swap_merge π₀ hnot_ad (sameOrbit_symm hs_ab) hs_cd
    have hD2' := permOrbitCount_mul_swap_of_same (π₀ * Equiv.swap a d) hs_bc' hbc
    have hEqD : permOrbitCount ((π₀ * Equiv.swap a d) * Equiv.swap b c) = permOrbitCount π₀ := by
      omega
    have hEqC : permOrbitCount ((π₀ * Equiv.swap a b) * Equiv.swap c d) = permOrbitCount π₀ + 2 := by
      omega
    have hne0 : permOrbitCount π₀ ≠ 0 := by omega
    rw [hEqD, hEqC]
    simp [hne0]
  · by_cases hs_ad : SameOrbit π₀ a d
    · -- Case 2: SameOrbit π₀ a d ⇒ SameOrbit π₀ c b, ¬ SameOrbit π₀ a b
      have hs_cb : SameOrbit π₀ c b := by
        have := hE_pres a d hs_ad
        rwa [hEa, ← hEb, hE2] at this
      have hnot_cd : ¬ SameOrbit π₀ c d := fun h => hnot_ac (sameOrbit_trans hs_ad (sameOrbit_symm h))
      -- πD = (π₀ * swap a d) * swap b c: both swaps split (+2)
      have hD1 := permOrbitCount_mul_swap_of_same π₀ hs_ad had
      have hs_bc' : SameOrbit (π₀ * Equiv.swap a d) b c :=
        (sameOrbit_mul_swap_of_disjoint π₀ (fun h => hs_ab (sameOrbit_symm h)) hnot_bd).2
          (sameOrbit_symm hs_cb)
      have hD2' := permOrbitCount_mul_swap_of_same (π₀ * Equiv.swap a d) hs_bc' hbc
      -- πC = (π₀ * swap a b) * swap c d: first merges (-1), second splits (+1)
      have hC1 := permOrbitCount_mul_swap_of_not_same π₀ hs_ab
      have hs_cd' : SameOrbit (π₀ * Equiv.swap a b) c d :=
        sameOrbit_symm (sameOrbit_mul_swap_merge π₀ hs_ab (sameOrbit_symm hs_ad) hs_cb)
      have hC2' := permOrbitCount_mul_swap_of_same (π₀ * Equiv.swap a b) hs_cd' hcd
      have hEqD : permOrbitCount ((π₀ * Equiv.swap a d) * Equiv.swap b c) = permOrbitCount π₀ + 2 := by
        omega
      have hEqC : permOrbitCount ((π₀ * Equiv.swap a b) * Equiv.swap c d) = permOrbitCount π₀ := by
        omega
      have hne0 : permOrbitCount π₀ ≠ 0 := by omega
      rw [hEqD, hEqC]
      by_cases h2 : permOrbitCount π₀ = 2 <;> simp [h2, hne0]
    · -- Case 3: a, b, c, d lie in 4 distinct orbits of π₀!
      have hnot_bc : ¬ SameOrbit π₀ b c := fun h => by
        have := hE_pres b c h
        rw [hEb, ← hEa, hE2] at this
        exact hs_ad (sameOrbit_symm this)
      have hnot_cd : ¬ SameOrbit π₀ c d := fun h => by
        have := hE_pres c d h
        rw [← hEa, ← hEb, hE2, hE2] at this
        exact hs_ab this
      -- Both πD and πC merge twice (permOrbitCount π₀ - 2), and permOrbitCount π₀ ≥ 4!
      have hD1 := permOrbitCount_mul_swap_of_not_same π₀ hs_ad
      have hnot_bc' : ¬ SameOrbit (π₀ * Equiv.swap a d) b c := by
        rw [sameOrbit_mul_swap_of_disjoint π₀ (fun h => hs_ab (sameOrbit_symm h)) hnot_bd]
        exact hnot_bc
      have hD2' := permOrbitCount_mul_swap_of_not_same (π₀ * Equiv.swap a d) hnot_bc'
      have hC1 := permOrbitCount_mul_swap_of_not_same π₀ hs_ab
      have hnot_cd' : ¬ SameOrbit (π₀ * Equiv.swap a b) c d := by
        rw [sameOrbit_mul_swap_of_disjoint π₀ (fun h => hnot_ac (sameOrbit_symm h))
          (fun h => hnot_bc (sameOrbit_symm h))]
        exact hnot_cd
      have hC2' := permOrbitCount_mul_swap_of_not_same (π₀ * Equiv.swap a b) hnot_cd'
      -- Show permOrbitCount π₀ ≥ 4 because [a], [b], [c], [d] are 4 distinct orbits
      have hge4 : 4 ≤ permOrbitCount π₀ := by
        rw [permOrbitCount_eq_card_quotient]
        let qa : Quotient (permOrbitSetoid π₀) := Quotient.mk _ a
        let qb : Quotient (permOrbitSetoid π₀) := Quotient.mk _ b
        let qc : Quotient (permOrbitSetoid π₀) := Quotient.mk _ c
        let qd : Quotient (permOrbitSetoid π₀) := Quotient.mk _ d
        have hqab : qa ≠ qb := fun h => hs_ab (Quotient.exact h)
        have hqac : qa ≠ qc := fun h => hnot_ac (Quotient.exact h)
        have hqad : qa ≠ qd := fun h => hs_ad (Quotient.exact h)
        have hqbc : qb ≠ qc := fun h => hnot_bc (Quotient.exact h)
        have hqbd : qb ≠ qd := fun h => hnot_bd (Quotient.exact h)
        have hqcd : qc ≠ qd := fun h => hnot_cd (Quotient.exact h)
        have hcard4 : ({qa, qb, qc, qd} : Finset (Quotient (permOrbitSetoid π₀))).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hqcd]
          · simp [hqbc, hqbd]
          · simp [hqab, hqac, hqad]
        rw [← hcard4]
        exact Finset.card_le_univ _
      have hEq : permOrbitCount ((π₀ * Equiv.swap a d) * Equiv.swap b c) =
          permOrbitCount ((π₀ * Equiv.swap a b) * Equiv.swap c d) := by omega
      have hne2 : permOrbitCount π₀ ≠ 2 := by omega
      rw [hEq]
      simp [hne2]

/-- Base case: when no edge has state `.cross`, `medialOrbitCount σ st = 2 * permOrbitCount (σ * alphaSub T)`
where `T = {e | st e = .con}`, so `medialOrbitCount σ st = 2 ↔ Odd (stateTau σ st)`. -/
private theorem medialOrbitCount_no_cross (hE : 0 < E) (σ : Equiv.Perm (Dart E))
    (heuler : numVertices σ + numFaces σ = E + 2) (st : Fin E → EdgeState)
    (hno : ∀ e, st e ≠ .cross) :
    Odd (stateTau σ st) ↔ medialOrbitCount σ st = 2 := by
  classical
  let T : Finset (Fin E) := Finset.univ.filter fun e => st e = .con
  have hst_iff : ∀ e, (st e = .del ↔ e ∉ T) ∧ (st e = .con ↔ e ∈ T) := by
    intro e
    have hne := hno e
    cases h : st e <;> simp [T, h] at hne ⊢
  -- stateTau σ st is 1 if T ∈ mapTrees σ, else 0
  have htau_eq : stateTau σ st = if T ∈ mapTrees σ then 1 else 0 := by
    unfold stateTau
    have hfilt : ((mapTrees σ).filter fun S =>
        (∀ e, st e = .del → e ∉ S) ∧ (∀ e, st e = .con → e ∈ S)) =
        if T ∈ mapTrees σ then {T} else ∅ := by
      split_ifs with hT
      · ext S
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hd, hc⟩
          ext e
          by_cases he : e ∈ T
          · simp [he, hc e ((hst_iff e).2.2 he)]
          · simp [he, hd e ((hst_iff e).1.2 he)]
        · rintro rfl
          exact ⟨hT, fun e he => (hst_iff e).1.1 he, fun e he => (hst_iff e).2.1 he⟩
      · ext S
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hS hd hc
        have hST : S = T := by
          ext e
          by_cases he : e ∈ T
          · simp [he, hc e ((hst_iff e).2.2 he)]
          · simp [he, hd e ((hst_iff e).1.2 he)]
        exact hT (hST ▸ hS)
    rw [hfilt]
    split_ifs <;> simp
  -- medialPerm σ st preserves Bool, acting as (σ * alphaSub T) on false and (σ⁻¹ * alphaSub T) on true
  have hmed_eq : medialOrbitCount σ st = 2 * permOrbitCount (σ * alphaSub T) := by
    rw [medialOrbitCount_eq_permOrbitCount]
    have h0 : ∀ d : Dart E, medialPerm σ st (d, false) = ((σ * alphaSub T) d, false) := by
      intro d
      simp only [medialPerm, Equiv.Perm.mul_apply, medialEdgeInv, medialCornerInv, alphaSub]
      cases h : st d.1
      · exact absurd h (hno d.1)
      · have hd : d.1 ∉ T := (hst_iff d.1).1.1 h
        simp [h, hd]
      · have hd : d.1 ∈ T := (hst_iff d.1).2.1 h
        simp [h, hd, oppositeDart]
    have h1 : ∀ d : Dart E, medialPerm σ st (d, true) = ((σ⁻¹ * alphaSub T) d, true) := by
      intro d
      simp only [medialPerm, Equiv.Perm.mul_apply, medialEdgeInv, medialCornerInv, alphaSub]
      cases h : st d.1
      · exact absurd h (hno d.1)
      · have hd : d.1 ∉ T := (hst_iff d.1).1.1 h
        simp [h, hd]
      · have hd : d.1 ∈ T := (hst_iff d.1).2.1 h
        simp [h, hd, oppositeDart]
    rw [permOrbitCount_prod_bool (medialPerm σ st) (σ * alphaSub T) (σ⁻¹ * alphaSub T) h0 h1]
    have hsym : permOrbitCount (σ⁻¹ * alphaSub T) = permOrbitCount (σ * alphaSub T) := by
      have ha_inv : (alphaSub T)⁻¹ = alphaSub T := Equiv.ext fun d => by
        apply (alphaSub T).injective
        have h1 : (alphaSub T) ((alphaSub T)⁻¹ d) = d := by simp
        rw [h1]
        rcases d with ⟨f, b⟩
        by_cases hf : f ∈ T <;> simp [alphaSub, hf, oppositeDart]
      have hinv : (σ⁻¹ * alphaSub T)⁻¹ = alphaSub T * σ := by
        rw [mul_inv_rev, ha_inv, inv_inv]
      rw [← permOrbitCount_inv (σ⁻¹ * alphaSub T), hinv, permOrbitCount_mul_comm]
    rw [hsym, two_mul]
  rw [htau_eq, hmed_eq]
  by_cases hT : T ∈ mapTrees σ
  · simp only [hT, ↓reduceIte, permOrbitCount_sigma_alphaSub_of_tree hE σ hT]
    exact ⟨fun _ => trivial, fun _ => ⟨0, rfl⟩⟩
  · have hge2 := permOrbitCount_sigma_alphaSub_ge_two_of_not_tree hE σ heuler hT
    simp only [hT, ↓reduceIte]
    constructor
    · rintro ⟨k, hk⟩; omega
    · intro h; omega

/-- **Pure-kernel determinant parity theorem (Advisory A3)**:
For every `1 ≤ E` and every Tait datum `X : TaitDatum E` on a nonseparable planar map `X.σ`,
`X.tau` is odd if and only if the alternating link diagram of `X` has a single component
(`linkComponentCount X = 1`). -/
theorem odd_tau_iff_linkComponentCount_eq_one {E : ℕ} (hE : 0 < E) (X : TaitDatum E)
    (h_planar : PlanarNonsep X.σ) :
    Odd X.tau ↔ linkComponentCount X = 1 := by
  have heuler := euler_of_planarNonsep h_planar
  have heven := even_medialOrbitCount X.σ (edgeStateOf X)
  have hdiv : linkComponentCount X = 1 ↔ medialOrbitCount X.σ (edgeStateOf X) = 2 := by
    unfold linkComponentCount
    rcases heven with ⟨k, hk⟩
    omega
  rw [odd_tau_iff_odd_stateTau, hdiv]
  -- Induction on the number of `.cross` edges in `st`
  suffices ∀ (n : ℕ) (st : Fin E → EdgeState),
      (Finset.univ.filter fun e : Fin E => st e = .cross).card = n →
      (Odd (stateTau X.σ st) ↔ medialOrbitCount X.σ st = 2) from
    this _ (edgeStateOf X) rfl
  intro n
  induction n with
  | zero =>
    intro st hcard
    have hno : ∀ e, st e ≠ .cross := by
      intro e he
      have hpos : 0 < (Finset.univ.filter fun f : Fin E => st f = .cross).card :=
        Finset.card_pos.2 ⟨e, by simp [he]⟩
      omega
    exact medialOrbitCount_no_cross hE X.σ heuler st hno
  | succ n ih =>
    intro st hcard
    have hne : (Finset.univ.filter fun e : Fin E => st e = .cross).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨e, he_mem⟩ := hne
    have he : st e = .cross := (Finset.mem_filter.1 he_mem).2
    have hcardD : (Finset.univ.filter fun f : Fin E => Function.update st e .del f = .cross).card = n := by
      have hfilt : (Finset.univ.filter fun f : Fin E => Function.update st e .del f = .cross) =
          (Finset.univ.filter fun f : Fin E => st f = .cross).erase e := by
        ext f
        by_cases hfe : f = e
        · subst hfe; simp
        · simp [hfe]
      rw [hfilt, Finset.card_erase_of_mem he_mem, hcard]; omega
    have hcardC : (Finset.univ.filter fun f : Fin E => Function.update st e .con f = .cross).card = n := by
      have hfilt : (Finset.univ.filter fun f : Fin E => Function.update st e .con f = .cross) =
          (Finset.univ.filter fun f : Fin E => st f = .cross).erase e := by
        ext f
        by_cases hfe : f = e
        · subst hfe; simp
        · simp [hfe]
      rw [hfilt, Finset.card_erase_of_mem he_mem, hcard]; omega
    have ihD := ih (Function.update st e .del) hcardD
    have ihC := ih (Function.update st e .con) hcardC
    have htau := stateTau_cross_eq X.σ st he
    have hmed := medialOrbitCount_cross_parity X.σ st he
    rw [htau, Nat.odd_add, ← Nat.not_odd_iff_even, ihD, ihC, hmed]

end DeterminantParity

end KnotVolume
