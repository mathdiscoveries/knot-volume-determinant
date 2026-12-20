/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

import KnotVolume.Tactics

/-!
# Core Definitions: Multigraphs, Rotation Systems, Spanning-Tree Polynomial `τ`, and Adams BCB

This module establishes the foundational combinatorial and algebraic objects for the
volume–determinant reduction on alternating hyperbolic knots with `t` twist regions:

1. **Twist-region labels and weighted spanning-tree polynomial `τ(a)`** (`EdgeLabel`,
   `activeSet`, `weightedTauNat`, `weightedTauReal`), matching Eq. (2) of the manuscript.
2. **Finite multigraphs and pure-kernel spanning trees** (`FinMultigraph`, `ConnectedOn`,
   `IsSpanningTree`, decidable BFS `isConnectedBool`, and `spanningTrees`), together with a
   complete self-contained proof that in any connected, loopless, bridgeless multigraph,
   every edge lies in at least one spanning tree and misses at least one spanning tree.
3. **Combinatorial rotation systems and sphere reflections** (`RotationSystem`,
   `traceFaces`, `isSphereReflectionBool`) for exact planar-map topology checks.
4. **Adams's bigon-chain bound (BCB)** (`bcbUpper`, `bcbPrinted`) in both conservative
   and printed-digit forms, plus the general-`t` nerve bound `nerveBound`.
-/

@[expose] public section

namespace KnotVolume

open Finset

/-! ### 1. Twist-Region Edge Labels and Weighted Spanning-Tree Polynomial -/

/-- Whether a twist region in the black checkerboard graph `G` is a parallel bundle (`b`)
or a subdivided series path (`p`). -/
inductive EdgeLabel where
  | bundle
  | path
  deriving DecidableEq, Repr

/-- Boolean predicate recording whether edge `e` lies in the active set `A(T)` of spanning tree `T`:
bundles are active inside `T`, paths are active outside `T`. -/
def isActiveBool {E : Type*} [DecidableEq E] (s : E → EdgeLabel) (T : Finset E) (e : E) : Bool :=
  match s e with
  | .bundle => decide (e ∈ T)
  | .path => decide (e ∉ T)

/-- Active edge set `A(T)` of a spanning tree `T` under labelling `s`. -/
def activeSet {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (T : Finset E) : Finset E :=
  Finset.univ.filter (fun e => isActiveBool s T e = true)

theorem mem_activeSet_iff {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (T : Finset E) (e : E) :
    e ∈ activeSet s T ↔ (s e = .bundle ∧ e ∈ T) ∨ (s e = .path ∧ e ∉ T) := by
  simp only [activeSet, isActiveBool]
  cases h : s e <;> simp [h]

/-- Single-tree contribution `∏_{e ∈ A(T)} a_e` over `ℕ`. -/
def treeTermNat {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (a : E → ℕ) (T : Finset E) : ℕ :=
  ∏ e ∈ activeSet s T, a e

/-- Weighted spanning-tree polynomial `τ(a) = ∑_{T ∈ trees} ∏_{e ∈ A(T)} a_e` over `ℕ`. -/
def weightedTauNat {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) : ℕ :=
  ∑ T ∈ trees, treeTermNat s a T

/-- Single-tree contribution `∏_{e ∈ A(T)} a_e` over `ℝ`. -/
def treeTermReal {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (a : E → ℝ) (T : Finset E) : ℝ :=
  ∏ e ∈ activeSet s T, a e

/-- Weighted spanning-tree polynomial `τ(a)` over `ℝ`. -/
def weightedTauReal {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℝ) : ℝ :=
  ∑ T ∈ trees, treeTermReal s a T

theorem treeTermNat_cast {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (a : E → ℕ) (T : Finset E) :
    (treeTermNat s a T : ℝ) = treeTermReal s (fun e => (a e : ℝ)) T := by
  simp [treeTermNat, treeTermReal]

theorem weightedTauNat_cast {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) :
    (weightedTauNat trees s a : ℝ) = weightedTauReal trees s (fun e => (a e : ℝ)) := by
  simp [weightedTauNat, weightedTauReal, treeTermNat_cast]

/-- Single crossings (`a e = 1` for `e ∈ S₁`) drop out of the product `treeTermReal`,
leaving only active free edges `A(T) ∩ F` where `F = S₁ᶜ`. -/
theorem treeTermReal_eq_prod_free {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ) (hS₁ : ∀ e ∈ S₁, a e = 1)
    (T : Finset E) :
    treeTermReal s a T = ∏ e ∈ activeSet s T ∩ S₁ᶜ, a e := by
  unfold treeTermReal
  symm
  apply Finset.prod_subset inter_subset_left
  intro e he hnot
  have hmem : e ∈ S₁ := by
    by_contra h
    exact hnot (mem_inter.mpr ⟨he, mem_compl.mpr h⟩)
  exact hS₁ e hmem

/-- Natural-number version of `treeTermReal_eq_prod_free`. -/
theorem treeTermNat_eq_prod_free {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℕ) (hS₁ : ∀ e ∈ S₁, a e = 1)
    (T : Finset E) :
    treeTermNat s a T = ∏ e ∈ activeSet s T ∩ S₁ᶜ, a e := by
  unfold treeTermNat
  symm
  apply Finset.prod_subset inter_subset_left
  intro e he hnot
  have hmem : e ∈ S₁ := by
    by_contra h
    exact hnot (mem_inter.mpr ⟨he, mem_compl.mpr h⟩)
  exact hS₁ e hmem

/-! ### 2. Finite Multigraphs, Connectivity, and Spanning Trees -/

/-- A finite multigraph on `n` vertices and `m` indexed edges (allowing parallel edges). -/
structure FinMultigraph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n

/-- A multigraph is loopless if no edge joins a vertex to itself. -/
def FinMultigraph.IsLoopless {n m : ℕ} (H : FinMultigraph n m) : Prop :=
  ∀ e : Fin m, (H.endpoints e).1 ≠ (H.endpoints e).2

/-- Undirected adjacency along edges in a subset `T ⊆ Fin m`. -/
def FinMultigraph.adjOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (u v : Fin n) : Prop :=
  ∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨
           ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u)

theorem FinMultigraph.adjOn_symm {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    {u v : Fin n} (h : H.adjOn T u v) : H.adjOn T v u := by
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩

theorem FinMultigraph.adjOn_mono {n m : ℕ} (H : FinMultigraph n m) {T₁ T₂ : Finset (Fin m)}
    (hsub : T₁ ⊆ T₂) {u v : Fin n} (h : H.adjOn T₁ u v) : H.adjOn T₂ u v := by
  rcases h with ⟨e, he, huv⟩
  exact ⟨e, hsub he, huv⟩

/-- Connectivity on edge subset `T`: every pair of vertices is linked by a walk in `T`. -/
def FinMultigraph.ConnectedOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (H.adjOn T) u v

/-- Reachability is monotone with respect to enlarging the edge subset. -/
theorem FinMultigraph.reach_mono {n m : ℕ} (H : FinMultigraph n m)
    {T₁ T₂ : Finset (Fin m)} (hsub : T₁ ⊆ T₂) {u v : Fin n}
    (h : Relation.ReflTransGen (H.adjOn T₁) u v) :
    Relation.ReflTransGen (H.adjOn T₂) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (H.adjOn_mono hsub hstep)

theorem FinMultigraph.connectedOn_mono {n m : ℕ} (H : FinMultigraph n m)
    {T₁ T₂ : Finset (Fin m)} (hsub : T₁ ⊆ T₂) (h : H.ConnectedOn T₁) :
    H.ConnectedOn T₂ := fun u v =>
  H.reach_mono hsub (h u v)

/-- Reachability relation `ReflTransGen (adjOn H T)` is symmetric. -/
theorem FinMultigraph.reach_symm {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    {u v : Fin n} (h : Relation.ReflTransGen (H.adjOn T) u v) :
    Relation.ReflTransGen (H.adjOn T) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (H.adjOn_symm T hstep) ih

/-- A multigraph has no bridges if deleting any single edge leaves it connected. -/
def FinMultigraph.HasNoBridges {n m : ℕ} (H : FinMultigraph n m) : Prop :=
  ∀ e : Fin m, H.ConnectedOn (Finset.univ.erase e)

/-- A spanning tree of an `n`-vertex multigraph `H` is a connected spanning edge subset
of cardinality `n - 1` (written `T.card + 1 = n` to avoid `Nat` subtraction). -/
def FinMultigraph.IsSpanningTree {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop :=
  T.card + 1 = n ∧ H.ConnectedOn T

/-! #### Pure-kernel decidable BFS connectivity -/

/-- Decidable adjacency on `T`. -/
def FinMultigraph.adjOnBool {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (u v : Fin n) : Bool :=
  decide (∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨
                   ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u))

theorem FinMultigraph.adjOnBool_eq_true_iff {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (u v : Fin n) :
    H.adjOnBool T u v = true ↔ H.adjOn T u v := by
  unfold adjOnBool adjOn
  simp only [decide_eq_true_eq]

/-- `k`-step BFS frontier starting from vertex `v₀` along edges in `T`. -/
def FinMultigraph.reachSet {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (v₀ : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v₀}
  | k + 1 =>
      let prev := H.reachSet T v₀ k
      prev ∪ Finset.univ.filter (fun v => ∃ u ∈ prev, H.adjOnBool T u v = true)

theorem FinMultigraph.reachSet_mono_step {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (v₀ : Fin n) (k : ℕ) :
    H.reachSet T v₀ k ⊆ H.reachSet T v₀ (k + 1) := by
  simp [reachSet]

theorem FinMultigraph.reachSet_mono {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (v₀ : Fin n) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    H.reachSet T v₀ k₁ ⊆ H.reachSet T v₀ k₂ := by
  induction hle with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (H.reachSet_mono_step T v₀ _)

theorem FinMultigraph.reachSet_sound {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (v₀ : Fin n) (k : ℕ) {v : Fin n}
    (hv : v ∈ H.reachSet T v₀ k) :
    Relation.ReflTransGen (H.adjOn T) v₀ v := by
  induction k generalizing v with
  | zero =>
    simp only [reachSet, mem_singleton] at hv
    subst hv
    exact .refl
  | succ k ih =>
    simp only [reachSet, mem_union, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨u, hu, hadj⟩
    · exact ih hv
    · exact (ih hu).tail ((H.adjOnBool_eq_true_iff T u v).mp hadj)

/-- After `n` steps on `Fin n`, `reachSet` has stabilized (is closed under `adjOn`). -/
theorem FinMultigraph.reachSet_stabilizes {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (v₀ : Fin n) :
    ∃ k ≤ n, H.reachSet T v₀ (k + 1) = H.reachSet T v₀ k := by
  by_contra h
  push Not at h
  have hstrict : ∀ k ≤ n, (H.reachSet T v₀ k).card < (H.reachSet T v₀ (k + 1)).card := by
    intro k hk
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨H.reachSet_mono_step T v₀ k, (h k hk).symm⟩
  have hcard : ∀ k ≤ n, k + 1 ≤ (H.reachSet T v₀ k).card := by
    intro k hk
    induction k with
    | zero => simp [reachSet]
    | succ k ih =>
      have hk1 : k ≤ n := Nat.le_of_succ_le hk
      have h1 := ih hk1
      have h2 := hstrict k hk1
      omega
  have hle_n : (H.reachSet T v₀ n).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (H.reachSet T v₀ n)
  have hge : n + 1 ≤ (H.reachSet T v₀ n).card := hcard n le_rfl
  omega

theorem FinMultigraph.reachSet_complete {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (v₀ : Fin n) {v : Fin n}
    (hreach : Relation.ReflTransGen (H.adjOn T) v₀ v) :
    v ∈ H.reachSet T v₀ n := by
  obtain ⟨k, hkn, hstab⟩ := H.reachSet_stabilizes T v₀
  suffices v ∈ H.reachSet T v₀ k from H.reachSet_mono T v₀ hkn this
  induction hreach with
  | refl =>
    exact H.reachSet_mono T v₀ (Nat.zero_le k) (by simp [reachSet])
  | tail _ hstep ih =>
    rw [← hstab]
    simp only [reachSet, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨_, ih, (H.adjOnBool_eq_true_iff T _ _).mpr hstep⟩

/-- Decidable check for whether `T` connects all vertices of `H`. -/
def FinMultigraph.isConnectedBool {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => decide (H.reachSet T ⟨0, Nat.zero_lt_succ _⟩ (n) = Finset.univ)

theorem FinMultigraph.isConnectedBool_eq_true_iff {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) :
    H.isConnectedBool T = true ↔ H.ConnectedOn T := by
  cases n with
  | zero =>
    simp only [isConnectedBool, ConnectedOn, true_iff]
    intro u; exact Fin.elim0 u
  | succ k =>
    simp only [isConnectedBool, decide_eq_true_eq]
    constructor
    · intro h u v
      have hu : Relation.ReflTransGen (H.adjOn T) ⟨0, Nat.zero_lt_succ k⟩ u := by
        apply H.reachSet_sound T ⟨0, Nat.zero_lt_succ k⟩ (k + 1)
        rw [h]; exact mem_univ u
      have hv : Relation.ReflTransGen (H.adjOn T) ⟨0, Nat.zero_lt_succ k⟩ v := by
        apply H.reachSet_sound T ⟨0, Nat.zero_lt_succ k⟩ (k + 1)
        rw [h]; exact mem_univ v
      exact (H.reach_symm T hu).trans hv
    · intro h
      ext v
      simp only [mem_univ, iff_true]
      exact H.reachSet_complete T ⟨0, Nat.zero_lt_succ k⟩ (h ⟨0, Nat.zero_lt_succ k⟩ v)

instance FinMultigraph.decidableConnectedOn {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) : Decidable (H.ConnectedOn T) :=
  decidable_of_iff (H.isConnectedBool T = true) (H.isConnectedBool_eq_true_iff T)

instance FinMultigraph.decidableIsSpanningTree {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) : Decidable (H.IsSpanningTree T) := by
  unfold IsSpanningTree
  infer_instance

/-- The finite set of all spanning trees of `H`, constructed directly as all `(n - 1)`-edge
connected subsets of `Fin m`. -/
def FinMultigraph.spanningTrees {n m : ℕ} (H : FinMultigraph n m) : Finset (Finset (Fin m)) :=
  match n with
  | 0 => ∅
  | k + 1 => (Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter (fun T => H.isConnectedBool T = true)

theorem FinMultigraph.mem_spanningTrees_iff {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) :
    T ∈ H.spanningTrees ↔ H.IsSpanningTree T := by
  cases n with
  | zero =>
    simp [spanningTrees, IsSpanningTree]
  | succ k =>
    simp only [spanningTrees, mem_filter, mem_powersetCard, subset_univ, true_and,
      H.isConnectedBool_eq_true_iff, IsSpanningTree, Nat.add_right_cancel_iff]

/-! #### Connected-component counting and existence of spanning trees through/avoiding any edge -/

/-- The connected component (reachability class) of vertex `v` in `(H, T)`. -/
def FinMultigraph.compOf {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (v : Fin n) : Finset (Fin n) :=
  H.reachSet T v n

theorem FinMultigraph.mem_compOf_iff {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (u v : Fin n) :
    v ∈ H.compOf T u ↔ Relation.ReflTransGen (H.adjOn T) u v :=
  ⟨H.reachSet_sound T u n, H.reachSet_complete T u⟩

theorem FinMultigraph.compOf_eq_iff {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (u v : Fin n) :
    H.compOf T u = H.compOf T v ↔ Relation.ReflTransGen (H.adjOn T) u v := by
  constructor
  · intro heq
    have hv : v ∈ H.compOf T v := (H.mem_compOf_iff T v v).mpr .refl
    rw [← heq] at hv
    exact (H.mem_compOf_iff T u v).mp hv
  · intro h
    ext w
    simp only [H.mem_compOf_iff]
    exact ⟨fun huw => (H.reach_symm T h).trans huw, fun hvw => h.trans hvw⟩

/-- Set of connected components of `(H, T)`. -/
def FinMultigraph.components {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (H.compOf T)

theorem FinMultigraph.components_empty_card {n m : ℕ} (H : FinMultigraph n m) :
    (H.components ∅).card = n := by
  have hcomp : ∀ u : Fin n, H.compOf ∅ u = {u} := by
    intro u
    ext v
    rw [H.mem_compOf_iff, mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ hstep _ => rcases hstep with ⟨e, he, _⟩; exact absurd he (notMem_empty e)
    · rintro rfl; exact .refl
  have hinj : Function.Injective (H.compOf ∅) := by
    intro u v huv
    rw [hcomp u, hcomp v, singleton_inj] at huv
    exact huv
  rw [components, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem FinMultigraph.connectedOn_iff_components_card_one {n m : ℕ} (hn : 0 < n)
    (H : FinMultigraph n m) (T : Finset (Fin m)) :
    H.ConnectedOn T ↔ (H.components T).card = 1 := by
  constructor
  · intro h
    let v₀ : Fin n := ⟨0, hn⟩
    have heq : H.components T = {H.compOf T v₀} := by
      ext C
      simp only [components, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        exact (H.compOf_eq_iff T u v₀).mpr (h u v₀)
      · rintro rfl; exact ⟨v₀, rfl⟩
    rw [heq, card_singleton]
  · intro hcard u v
    rw [← H.compOf_eq_iff T u v]
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcard
    have hu : H.compOf T u ∈ H.components T := mem_image_of_mem _ (mem_univ u)
    have hv : H.compOf T v ∈ H.components T := mem_image_of_mem _ (mem_univ v)
    rw [hC, mem_singleton] at hu hv
    rw [hu, hv]

/-- Adding an edge `e` whose endpoints lie in different components of `T` merges exactly
those two components, reducing `(H.components T).card` by `1`. -/
theorem FinMultigraph.components_insert_diff_card {n m : ℕ} (H : FinMultigraph n m)
    (T : Finset (Fin m)) (e : Fin m)
    (hdiff : ¬ Relation.ReflTransGen (H.adjOn T) (H.endpoints e).1 (H.endpoints e).2) :
    (H.components (insert e T)).card + 1 = (H.components T).card := by
  set a := (H.endpoints e).1
  set b := (H.endpoints e).2
  set T' := insert e T
  have hsub : T ⊆ T' := subset_insert e T
  have hreach_insert : ∀ u v : Fin n,
      Relation.ReflTransGen (H.adjOn T') u v ↔
      Relation.ReflTransGen (H.adjOn T) u v ∨
      (Relation.ReflTransGen (H.adjOn T) u a ∧ Relation.ReflTransGen (H.adjOn T) b v) ∨
      (Relation.ReflTransGen (H.adjOn T) u b ∧ Relation.ReflTransGen (H.adjOn T) a v) := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl .refl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e', he', hends⟩
        rcases mem_insert.mp he' with rfl | heT
        · rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · -- x = a, y = b
            subst hx; subst hy
            rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, .refl⟩)
            · exact Or.inr (Or.inl ⟨h1, .refl⟩)
            · exact Or.inl h1
          · -- x = b, y = a
            subst hx; subst hy
            rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, .refl⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, .refl⟩)
        · have hstep : H.adjOn T x y := ⟨e', heT, hends⟩
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (h1.tail hstep)
          · exact Or.inr (Or.inl ⟨h1, h2.tail hstep⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.tail hstep⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact H.reach_mono hsub h
      · have h1' := H.reach_mono hsub h1
        have h2' := H.reach_mono hsub h2
        have hab : H.adjOn T' a b := ⟨e, mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩
        exact (h1'.tail hab).trans h2'
      · have h1' := H.reach_mono hsub h1
        have h2' := H.reach_mono hsub h2
        have hba : H.adjOn T' b a := ⟨e, mem_insert_self e T, Or.inr ⟨rfl, rfl⟩⟩
        exact (h1'.tail hba).trans h2'
  -- Map every component C' ∈ components T' back to the unique component C ∈ (components T).erase (compOf T b)
  have hCb_mem : H.compOf T b ∈ H.components T := mem_image_of_mem _ (mem_univ b)
  have hCa_ne_Cb : H.compOf T a ≠ H.compOf T b := fun heq => hdiff ((H.compOf_eq_iff T a b).mp heq)
  suffices hcard : (H.components T').card = ((H.components T).erase (H.compOf T b)).card by
    rw [hcard, Finset.card_erase_of_mem hCb_mem]
    have hpos : 0 < (H.components T).card := Finset.card_pos.mpr ⟨_, hCb_mem⟩
    omega
  symm
  refine Finset.card_bij (fun C _ => if C = H.compOf T a then H.compOf T' a else C) ?_ ?_ ?_
  · intro C hC
    rw [mem_erase] at hC
    rcases hC with ⟨hCneB, hCmem⟩
    rcases mem_image.mp hCmem with ⟨u, _, rfl⟩
    by_cases hCa : H.compOf T u = H.compOf T a
    · simp only [hCa, ↓reduceIte]
      exact mem_image_of_mem _ (mem_univ a)
    · simp only [hCa, ↓reduceIte]
      have hu_eq : H.compOf T u = H.compOf T' u := by
        ext v
        rw [H.mem_compOf_iff, H.mem_compOf_iff, hreach_insert]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨hua, _⟩ | ⟨hub, _⟩)
          · exact h
          · exact absurd ((H.compOf_eq_iff T u a).mpr hua) hCa
          · exact absurd ((H.compOf_eq_iff T u b).mpr hub) hCneB
      rw [hu_eq]
      exact mem_image_of_mem _ (mem_univ u)
  · intro C₁ hC₁ C₂ hC₂ heq
    rw [mem_erase] at hC₁ hC₂
    rcases mem_image.mp hC₁.2 with ⟨u₁, _, rfl⟩
    rcases mem_image.mp hC₂.2 with ⟨u₂, _, rfl⟩
    by_cases h1 : H.compOf T u₁ = H.compOf T a <;> by_cases h2 : H.compOf T u₂ = H.compOf T a
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at heq
      have ha : a ∈ H.compOf T u₂ := by
        rw [← heq, H.mem_compOf_iff]
      exact absurd ((H.compOf_eq_iff T u₂ a).mpr ((H.mem_compOf_iff T u₂ a).mp ha)) h2
    · simp only [h1, h2, ↓reduceIte] at heq
      have ha : a ∈ H.compOf T u₁ := by
        rw [heq, H.mem_compOf_iff]
      exact absurd ((H.compOf_eq_iff T u₁ a).mpr ((H.mem_compOf_iff T u₁ a).mp ha)) h1
    · simp only [h1, h2, ↓reduceIte] at heq
      exact heq
  · intro C' hC'
    rcases mem_image.mp hC' with ⟨u, _, rfl⟩
    by_cases hua : H.compOf T u = H.compOf T a
    · refine ⟨H.compOf T a, mem_erase.mpr ⟨hCa_ne_Cb, mem_image_of_mem _ (mem_univ a)⟩, ?_⟩
      simp only [↓reduceIte]
      have hru : Relation.ReflTransGen (H.adjOn T) u a := (H.compOf_eq_iff T u a).mp hua
      exact (H.compOf_eq_iff T' a u).mpr (H.reach_symm T' (H.reach_mono hsub hru))
    · by_cases hub : H.compOf T u = H.compOf T b
      · refine ⟨H.compOf T a, mem_erase.mpr ⟨hCa_ne_Cb, mem_image_of_mem _ (mem_univ a)⟩, ?_⟩
        simp only [↓reduceIte]
        have hrub : Relation.ReflTransGen (H.adjOn T) u b := (H.compOf_eq_iff T u b).mp hub
        have hbau : Relation.ReflTransGen (H.adjOn T) b u := H.reach_symm T hrub
        exact (H.compOf_eq_iff T' a u).mpr ((hreach_insert a u).mpr (Or.inr (Or.inl ⟨.refl, hbau⟩)))
      · refine ⟨H.compOf T u, mem_erase.mpr ⟨hub, mem_image_of_mem _ (mem_univ u)⟩, ?_⟩
        simp only [hua, ↓reduceIte]
        ext v
        rw [H.mem_compOf_iff, H.mem_compOf_iff, hreach_insert]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd ((H.compOf_eq_iff T u a).mpr h1) hua
          · exact absurd ((H.compOf_eq_iff T u b).mpr h1) hub

/-- Greedy forest extension: any acyclic subset `S ⊆ R` (characterized by
`(H.components S).card + S.card = n`) inside a connected edge set `R` extends to a spanning
tree `T ⊆ R` with `S ⊆ T`. -/
theorem FinMultigraph.exists_spanningTree_between {n m : ℕ} (hn : 0 < n)
    (H : FinMultigraph n m) (S R : Finset (Fin m))
    (hSR : S ⊆ R) (hR : H.ConnectedOn R)
    (hacyc : (H.components S).card + S.card = n) :
    ∃ T : Finset (Fin m), S ⊆ T ∧ T ⊆ R ∧ H.IsSpanningTree T := by
  -- Strong induction on (H.components S).card
  generalize hk : (H.components S).card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have hk_pos : 0 < k := by
      rw [← hk]
      exact Finset.card_pos.mpr ⟨H.compOf S ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
    by_cases hk1 : k = 1
    · refine ⟨S, Subset.rfl, hSR, ?_, ?_⟩
      · omega
      · exact (H.connectedOn_iff_components_card_one hn S).mpr (by omega)
    · -- Since k ≥ 2, there exist u, v not connected in S; since R is connected, some edge in R crosses S-components
      have hnotconn : ¬ H.ConnectedOn S := by
        rw [H.connectedOn_iff_components_card_one hn S]
        omega
      unfold ConnectedOn at hnotconn
      push Not at hnotconn
      rcases hnotconn with ⟨u, v, huv_not⟩
      have hwalk : Relation.ReflTransGen (H.adjOn R) u v := hR u v
      -- Extract an edge e ∈ R whose endpoints are not connected in S
      have hex_cross : ∃ e ∈ R, ¬ Relation.ReflTransGen (H.adjOn S) (H.endpoints e).1 (H.endpoints e).2 := by
        have hstep : ∀ x y : Fin n, Relation.ReflTransGen (H.adjOn R) x y →
            ¬ Relation.ReflTransGen (H.adjOn S) x y →
            ∃ e ∈ R, ¬ Relation.ReflTransGen (H.adjOn S) (H.endpoints e).1 (H.endpoints e).2 := by
          intro x y hxy hnot
          induction hxy with
          | refl => exact absurd .refl hnot
          | @tail w z hxw hwz ihw =>
            by_cases hxs : Relation.ReflTransGen (H.adjOn S) x w
            · rcases hwz with ⟨e, heR, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · refine ⟨e, heR, fun h12 => hnot ?_⟩
                rw [h1, h2] at h12
                exact hxs.trans h12
              · refine ⟨e, heR, fun h12 => hnot ?_⟩
                rw [h1, h2] at h12
                exact hxs.trans (H.reach_symm S h12)
            · exact ihw hxs
        exact hstep u v hwalk huv_not
      rcases hex_cross with ⟨e, heR, he_cross⟩
      have he_notS : e ∉ S := fun heS =>
        he_cross (Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩)
      have hdrop := H.components_insert_diff_card S e he_cross
      have hcard_ins : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem he_notS
      have hacyc' : (H.components (insert e S)).card + (insert e S).card = n := by omega
      have hSR' : insert e S ⊆ R := insert_subset heR hSR
      have hlt : (H.components (insert e S)).card < k := by omega
      obtain ⟨T, hST, hTR, htree⟩ := ih _ hlt (insert e S) hSR' hacyc' rfl
      exact ⟨T, (subset_insert e S).trans hST, hTR, htree⟩

/-- Every connected `n`-vertex multigraph (`n ≥ 1`) has at least one spanning tree. -/
theorem FinMultigraph.exists_spanningTree {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) :
    ∃ T : Finset (Fin m), H.IsSpanningTree T := by
  have hacyc : (H.components ∅).card + (∅ : Finset (Fin m)).card = n := by
    simp [H.components_empty_card]
  obtain ⟨T, _, _, hT⟩ := H.exists_spanningTree_between hn ∅ Finset.univ (empty_subset _) hconn hacyc
  exact ⟨T, hT⟩

/-- In a connected loopless multigraph (`n ≥ 1`), every edge lies in some spanning tree. -/
theorem FinMultigraph.exists_spanningTree_mem {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (e : Fin m) :
    ∃ T : Finset (Fin m), H.IsSpanningTree T ∧ e ∈ T := by
  have hdiff : ¬ Relation.ReflTransGen (H.adjOn ∅) (H.endpoints e).1 (H.endpoints e).2 := by
    intro h
    have hempty : ∀ u v : Fin n, Relation.ReflTransGen (H.adjOn ∅) u v → u = v := by
      intro u v huv
      induction huv with
      | refl => rfl
      | tail _ hstep _ => rcases hstep with ⟨e', he', _⟩; exact absurd he' (notMem_empty e')
    exact hloop e (hempty _ _ h)
  have hdrop := H.components_insert_diff_card ∅ e hdiff
  have hacyc : (H.components {e}).card + ({e} : Finset (Fin m)).card = n := by
    have h0 := H.components_empty_card
    simp only [insert_empty_eq] at hdrop
    simp only [card_singleton]
    omega
  obtain ⟨T, heT, _, hT⟩ :=
    H.exists_spanningTree_between hn {e} Finset.univ (subset_univ _) hconn hacyc
  exact ⟨T, hT, heT (mem_singleton_self e)⟩

/-- In a bridgeless multigraph (`n ≥ 1`), every edge is avoided by some spanning tree. -/
theorem FinMultigraph.exists_spanningTree_notMem {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hnb : H.HasNoBridges) (e : Fin m) :
    ∃ T : Finset (Fin m), H.IsSpanningTree T ∧ e ∉ T := by
  have hacyc : (H.components ∅).card + (∅ : Finset (Fin m)).card = n := by
    simp [H.components_empty_card]
  obtain ⟨T, _, hTsub, hT⟩ :=
    H.exists_spanningTree_between hn ∅ (Finset.univ.erase e) (empty_subset _) (hnb e) hacyc
  exact ⟨T, hT, fun heT => (mem_erase.mp (hTsub heT)).1 rfl⟩

/-- Combined bridge-free & loopless property: every edge lies in some spanning tree AND
misses some spanning tree (and hence is active in at least one spanning tree regardless of label!). -/
theorem FinMultigraph.exists_tree_active {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (hnb : H.HasNoBridges)
    (s : Fin m → EdgeLabel) (e : Fin m) :
    ∃ T ∈ H.spanningTrees, e ∈ activeSet s T := by
  cases hs : s e with
  | bundle =>
    obtain ⟨T, hT, heT⟩ := H.exists_spanningTree_mem hn hconn hloop e
    exact ⟨T, (H.mem_spanningTrees_iff T).mpr hT, (mem_activeSet_iff s T e).mpr (Or.inl ⟨hs, heT⟩)⟩
  | path =>
    obtain ⟨T, hT, heT⟩ := H.exists_spanningTree_notMem hn hnb e
    exact ⟨T, (H.mem_spanningTrees_iff T).mpr hT, (mem_activeSet_iff s T e).mpr (Or.inr ⟨hs, heT⟩)⟩

/-! ### 3. Combinatorial Rotation Systems, Planar Faces, and Sphere Reflections -/

/-- A dart is an oriented half-edge `(e, false)` (tail `e+`) or `(e, true)` (head `e-`). -/
abbrev Dart (m : ℕ) := Fin m × Bool

/-- Opposite half-edge involution `α(e, side) = (e, !side)`. -/
def oppositeDart {m : ℕ} (d : Dart m) : Dart m := (d.1, !d.2)

/-- A combinatorial rotation system encoding an embedding of a multigraph on an orientable surface. -/
structure RotationSystem (n m : ℕ) where
  edges : Fin m → Fin n × Fin n
  rot : Fin n → List (Dart m)

/-- Underlying multigraph of a rotation system. -/
def RotationSystem.toMultigraph {n m : ℕ} (R : RotationSystem n m) : FinMultigraph n m :=
  ⟨R.edges⟩

/-- Cyclic successor of `d` in a single vertex rotation list `cyc`. -/
def cyclicNext? {α : Type*} [DecidableEq α] (cyc : List α) (d : α) : Option α :=
  match cyc with
  | [] => none
  | hd :: _ =>
    let rec go : List α → Option α
      | [] => none
      | [x] => if x = d then some hd else none
      | x :: y :: rest => if x = d then some y else go (y :: rest)
    go cyc

/-- Vertex-rotation permutation `σ` across all vertices. -/
def RotationSystem.sigmaDart {n m : ℕ} (R : RotationSystem n m) (d : Dart m) : Dart m :=
  let v := if d.2 then (R.edges d.1).2 else (R.edges d.1).1
  (cyclicNext? (R.rot v) d).getD d

/-- Facial step `φ(d) = σ(α(d))`. -/
def RotationSystem.faceNext {n m : ℕ} (R : RotationSystem n m) (d : Dart m) : Dart m :=
  R.sigmaDart (oppositeDart d)

/-- Trace a single face orbit starting from `d` with fuel `fuel`. -/
def RotationSystem.traceOrbit {n m : ℕ} (R : RotationSystem n m) (start : Dart m) :
    ℕ → Dart m → List (Dart m) → List (Dart m)
  | 0, _, acc => acc.reverse
  | fuel + 1, cur, acc =>
      let acc' := cur :: acc
      let nxt := R.faceNext cur
      if nxt = start then acc'.reverse
      else R.traceOrbit start fuel nxt acc'

/-- All darts of an `m`-edge map in canonical order. -/
def allDarts (m : ℕ) : List (Dart m) :=
  (List.finRange m).flatMap (fun e => [(e, false), (e, true)])

/-- Trace all disjoint facial boundary walks of a rotation system. -/
def RotationSystem.traceFaces {n m : ℕ} (R : RotationSystem n m) : List (List (Dart m)) :=
  let rec go : List (Dart m) → List (Dart m) → List (List (Dart m)) → List (List (Dart m))
    | [], _, faces => faces.reverse
    | d :: ds, seen, faces =>
        if d ∈ seen then go ds seen faces
        else
          let orb := R.traceOrbit d (2 * m + 1) d []
          go ds (orb ++ seen) (orb :: faces)
  go (allDarts m) [] []

/-- Structural insertion of a natural number into a sorted list (transparent in `module` mode). -/
def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

/-- Structural insertion sort on `List ℕ` (kernel-reducible under `decide`). -/
def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

/-- Sorted list of vertex degrees of a rotation system. -/
def RotationSystem.vertexDegrees {n m : ℕ} (R : RotationSystem n m) : List ℕ :=
  sortNatList ((List.finRange n).map (fun v => (R.rot v).length))

/-- Sorted list of face boundary lengths of a rotation system. -/
def RotationSystem.faceSizes {n m : ℕ} (R : RotationSystem n m) : List ℕ :=
  sortNatList (R.traceFaces.map List.length)

/-- Check if list `xs` is a cyclic shift of list `ys`. -/
def isCyclicShift {α : Type*} [DecidableEq α] (xs ys : List α) : Bool :=
  if xs.length != ys.length then false
  else
    let k := ys.length
    (List.range k).any (fun shift => xs == ys.drop shift ++ ys.take shift)

/-- Verify whether a vertex map `vmap : Fin n → Fin n` with explicit induced edge bijection
`emap : Fin m → Fin m` and orientation flip flags `eflip : Fin m → Bool` is a sphere reflection
of the embedded plane map `R` (bijective on vertices and edges, endpoint-preserving, and reversing
the cyclic dart order at every vertex). -/
def RotationSystem.isSphereReflectionCert {n m : ℕ} (R : RotationSystem n m)
    (vmap : Fin n → Fin n) (emap : Fin m → Fin m) (eflip : Fin m → Bool) : Bool :=
  let vBij := (List.finRange n).all (fun v => (List.finRange n).any (fun u => vmap u == v))
  let eBij := (List.finRange m).all (fun e => (List.finRange m).any (fun e' => emap e' == e))
  let endsOk := (List.finRange m).all (fun e =>
    let (u, v) := R.edges e
    let (u', v') := R.edges (emap e)
    if eflip e then (vmap u == v' && vmap v == u') else (vmap u == u' && vmap v == v'))
  let rotRevOk := (List.finRange n).all (fun u =>
    let mapped := (R.rot u).map (fun d => (emap d.1, xor d.2 (eflip d.1)))
    isCyclicShift mapped (R.rot (vmap u)).reverse)
  vBij && eBij && endsOk && rotRevOk

/-- Exact vertex-bijection sphere reflection check (matching `is_sphere_reflection` in
`recompute.py` for simple-edge maps): checks every vertex's cyclic dart list reverses under `vmap`. -/
def RotationSystem.hasSimpleSphereReflection {n m : ℕ} (R : RotationSystem n m)
    (vmap : Fin n → Fin n) : Bool :=
  let findDart (nu nv : Fin n) : Option (Dart m) :=
    ((List.finRange m).findSome? (fun e =>
      let (u, v) := R.edges e
      if u == nu && v == nv then some (e, false)
      else if v == nu && u == nv then some (e, true)
      else none))
  let vBij := (List.finRange n).all (fun v => (List.finRange n).any (fun u => vmap u == v))
  let dartImg? (d : Dart m) : Option (Dart m) :=
    let (u, v) := R.edges d.1
    if d.2 then findDart (vmap v) (vmap u) else findDart (vmap u) (vmap v)
  let edgesOk := (List.finRange m).all (fun e =>
    match dartImg? (e, false) with
    | some _ => true
    | none => false)
  let edgeImgs := (List.finRange m).filterMap (fun e => (dartImg? (e, false)).map Prod.fst)
  let eBij := edgeImgs.length == m && (List.finRange m).all (fun e => e ∈ edgeImgs)
  let rotRevOk := (List.finRange n).all (fun u =>
    match (R.rot u).mapM dartImg? with
    | some mapped => isCyclicShift mapped (R.rot (vmap u)).reverse
    | none => false)
  vBij && edgesOk && eBij && rotRevOk

/-! ### 4. Adams's Bigon-Chain Bound (BCB) and General-`t` Nerve Bound -/

/-- Conservative upper-rounded per-twist-region weight `w_cons(k)` in Adams's Theorem 3.1.
Decimal weights for `k = 3, 4` are rounded strictly UP (`7.855`, `9.2376`). -/
noncomputable def bcbWeightCons (v3 v8 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => v8
  | 2 => 6 * v3
  | 3 => (7855 : ℝ) / 1000
  | 4 => (92376 : ℝ) / 10000
  | _ + 5 => 10 * v3

/-- Conservative lower-rounded subtraction constant `α_cons(max a)` in Adams's Theorem 3.1.
Decimal constants are rounded strictly DOWN (`15.4971`, `10.087`, `10.2872`, `12.110`). -/
noncomputable def bcbCutCons (v3 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (154971 : ℝ) / 10000
  | 2 => 11 * v3
  | 3 => (10087 : ℝ) / 1000
  | 4 => (102872 : ℝ) / 10000
  | _ + 5 => (12110 : ℝ) / 1000

/-- Printed-digit per-twist-region weight in Adams's Theorem 3.1 (`7.8549`, `9.2375`). -/
noncomputable def bcbWeightPrint (v3 v8 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => v8
  | 2 => 6 * v3
  | 3 => (78549 : ℝ) / 10000
  | 4 => (92375 : ℝ) / 10000
  | _ + 5 => 10 * v3

/-- Printed-digit subtraction constant in Adams's Theorem 3.1 (`15.4972`, `10.088`, `10.2873`, `12.111`). -/
noncomputable def bcbCutPrint (v3 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (154972 : ℝ) / 10000
  | 2 => 11 * v3
  | 3 => (10088 : ℝ) / 1000
  | 4 => (102873 : ℝ) / 10000
  | _ + 5 => (12111 : ℝ) / 1000

/-- Maximum twist-region crossing count `max_e a_e` over a finite edge type `E`. -/
def maxTwist {E : Type*} [Fintype E] (a : E → ℕ) : ℕ :=
  Finset.univ.sup a

/-- Conservative Adams bigon-chain volume upper bound `∑_e w_cons(a_e) - α_cons(max_e a_e)`. -/
noncomputable def bcbUpper {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ :=
  (∑ e : E, bcbWeightCons v3 v8 (a e)) - bcbCutCons v3 (maxTwist a)

/-- Printed-digit Adams bigon-chain volume upper bound. -/
noncomputable def bcbPrinted {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ :=
  (∑ e : E, bcbWeightPrint v3 v8 (a e)) - bcbCutPrint v3 (maxTwist a)

theorem bcbWeightPrint_le_cons (v3 v8 : ℝ) (k : ℕ) :
    bcbWeightPrint v3 v8 k ≤ bcbWeightCons v3 v8 k := by
  match k with
  | 0 => simp [bcbWeightPrint, bcbWeightCons]
  | 1 => simp [bcbWeightPrint, bcbWeightCons]
  | 2 => simp [bcbWeightPrint, bcbWeightCons]
  | 3 => unfold bcbWeightPrint bcbWeightCons; norm_num
  | 4 => unfold bcbWeightPrint bcbWeightCons; norm_num
  | k + 5 => simp [bcbWeightPrint, bcbWeightCons]

theorem bcbCutCons_le_print (v3 : ℝ) (k : ℕ) :
    bcbCutCons v3 k ≤ bcbCutPrint v3 k := by
  match k with
  | 0 => simp [bcbCutCons, bcbCutPrint]
  | 1 => unfold bcbCutCons bcbCutPrint; norm_num
  | 2 => simp [bcbCutCons, bcbCutPrint]
  | 3 => unfold bcbCutCons bcbCutPrint; norm_num
  | 4 => unfold bcbCutCons bcbCutPrint; norm_num
  | k + 5 => unfold bcbCutCons bcbCutPrint; norm_num

/-- Every decision made by the conservative BCB (`bcbUpper`) is strictly conservative
relative to the printed-digit Adams BCB (`bcbPrinted`). -/
theorem bcbPrinted_le_bcbUpper {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) :
    bcbPrinted v3 v8 a ≤ bcbUpper v3 v8 a := by
  unfold bcbPrinted bcbUpper
  have h1 : ∑ e : E, bcbWeightPrint v3 v8 (a e) ≤ ∑ e : E, bcbWeightCons v3 v8 (a e) :=
    Finset.sum_le_sum (fun e _ => bcbWeightPrint_le_cons v3 v8 (a e))
  have h2 : bcbCutCons v3 (maxTwist a) ≤ bcbCutPrint v3 (maxTwist a) :=
    bcbCutCons_le_print v3 (maxTwist a)
  linarith

/-- General-`t` nerve upper bound expression `2 (6t - 2 - D) G`. -/
noncomputable def nerveBound (G : ℝ) (t D : ℕ) : ℝ :=
  2 * ((6 * t - 2 - D : ℤ) : ℝ) * G

end KnotVolume
