/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.TutteEuler
public import KnotVolume.TutteIso

import KnotVolume.Tactics

/-!
# Duality, Deletion–Contraction Dichotomy, and Inductive Completeness for Tutte's Census

Pure finite-combinatorics proof of Tutte's deletion–contraction recursion for rooted nonseparable
planar maps (`E ≥ 2`):
* `planarNonsep_ne_self`: every vertex of a nonseparable planar map (`E ≥ 2`) has degree `≥ 2`;
* `dualPerm_preserves_planarNonsep`: the dual `σ ↦ σ ∘ α` preserves `PlanarNonsep` for `E ≥ 2`
  (proved from the connected Euler inequality `V + F ≤ E + 2` and submap restriction);
* `delLast` and `del_or_dual_del_planarNonsep`: for `2 ≤ E`, deleting or contracting the last
  edge of any `PlanarNonsep` map on `E + 1` edges yields a `PlanarNonsep` map on `E` edges;
* `insEdgePerm_delLast_eq` and `sameOrb_facePerm_delLast`: exact reconstruction from `delLast`;
* `base2_complete`: uniqueness of the 2-edge rooted nonseparable planar map `([2, 3, 0, 1], 0)`;
* `level_complete_step`: given completeness of level `E ≥ 2` and `checkStep E src dst wit = true`,
  every rooted nonseparable planar map on `E + 1` edges is `RootedIso` to an entry of `dst`.
-/

@[expose] public section

namespace KnotVolume
namespace Tutte

open Finset Sweep

/-! ### 1. Basic structural facts for `PlanarNonsep` -/

theorem planarNonsep_parts {E : ℕ} {σ : Equiv.Perm (Dart E)} (h : PlanarNonsep σ) :
    isDartConnected σ = true ∧
    numVertices σ + numFaces σ = E + 2 ∧
    isLoopless σ = true ∧
    hasNoCutVertex σ = true := by
  unfold PlanarNonsep isPlanarNonsepB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem planarNonsep_of_parts {E : ℕ} {σ : Equiv.Perm (Dart E)}
    (hc : isDartConnected σ = true)
    (he : numVertices σ + numFaces σ = E + 2)
    (hl : isLoopless σ = true)
    (hn : hasNoCutVertex σ = true) : PlanarNonsep σ := by
  unfold PlanarNonsep isPlanarNonsepB
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hc, he⟩, hl⟩, hn⟩

theorem dart_to_vertex_path {E : ℕ} {σ : Equiv.Perm (Dart E)} {x y : Dart E}
    (h : Relation.ReflTransGen (fun u v => σ u = v ∨ oppositeDart u = v) x y) :
    Relation.ReflTransGen (VertexAdj σ (fun _ => true)) (vertexOf σ x) (vertexOf σ y) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hstep ih =>
    rcases hstep with rfl | rfl
    · have hveq : vertexOf σ (σ u) = vertexOf σ u :=
        (orbitLabel_eq_iff_sameOrb σ (σ u) u).2 (sameOrb_symm (sameOrb_apply_right σ u))
      rwa [hveq]
    · rcases u with ⟨e, b⟩
      cases b
      · exact .tail ih ⟨e, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact .tail ih ⟨e, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem vertex_to_dart_path {E : ℕ} {σ : Equiv.Perm (Dart E)} {ok : Fin E → Bool}
    {x y : Dart E}
    (h : Relation.ReflTransGen (VertexAdj σ ok) (vertexOf σ x) (vertexOf σ y)) :
    Relation.ReflTransGen
      (fun u v => σ u = v ∨ (ok u.1 = true ∧ oppositeDart u = v)) x y := by
  have hsame_path : ∀ a b : Dart E, SameOrb σ a b →
      Relation.ReflTransGen (fun u v => σ u = v ∨ (ok u.1 = true ∧ oppositeDart u = v)) a b := by
    intro a b ⟨k, hk⟩
    subst hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact .tail ih (Or.inl rfl)
  -- Generalize to arbitrary target vertex v
  suffices ∀ v, Relation.ReflTransGen (VertexAdj σ ok) (vertexOf σ x) v →
      ∀ z : Dart E, vertexOf σ z = v →
        Relation.ReflTransGen
          (fun u v => σ u = v ∨ (ok u.1 = true ∧ oppositeDart u = v)) x z from
    this (vertexOf σ y) h y rfl
  intro v hv
  induction hv with
  | refl =>
    intro z hz
    exact hsame_path x z ((orbitLabel_eq_iff_sameOrb σ x z).1 hz.symm)
  | tail _ hstep ih =>
    rename_i u w
    intro z hz
    rcases hstep with ⟨e, hok, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hp1 := ih (e, false) h1
      have hp2 : Relation.ReflTransGen
          (fun u v => σ u = v ∨ (ok u.1 = true ∧ oppositeDart u = v)) (e, false) (e, true) :=
        .single (Or.inr ⟨hok, rfl⟩)
      have hp3 := hsame_path (e, true) z ((orbitLabel_eq_iff_sameOrb σ (e, true) z).1 (h2.trans hz.symm))
      exact (hp1.trans hp2).trans hp3
    · have hp1 := ih (e, true) h1
      have hp2 : Relation.ReflTransGen
          (fun u v => σ u = v ∨ (ok u.1 = true ∧ oppositeDart u = v)) (e, true) (e, false) :=
        .single (Or.inr ⟨hok, rfl⟩)
      have hp3 := hsame_path (e, false) z ((orbitLabel_eq_iff_sameOrb σ (e, false) z).1 (h2.trans hz.symm))
      exact (hp1.trans hp2).trans hp3

/-- Every vertex of a `PlanarNonsep` map with `E ≥ 2` has degree `≥ 2` (so `σ d ≠ d`). -/
theorem planarNonsep_ne_self {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) (d : Dart E) : σ d ≠ d := by
  obtain ⟨_, _, hloop, hncv⟩ := planarNonsep_parts h
  rw [isLoopless_iff] at hloop
  rw [hasNoCutVertex_iff] at hncv
  intro hfix
  have hfix_iter : ∀ k, σ^[k] d = d := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hsame_eq : ∀ d', SameOrb σ d d' → d' = d := by
    intro d' ⟨k, hk⟩; rw [hfix_iter k] at hk; exact hk.symm
  rcases d with ⟨e, b⟩
  set u := vertexOf σ (e, b)
  set v := vertexOf σ (e, !b)
  have huv : u ≠ v := by
    intro heq
    have hsm := (orbitLabel_eq_iff_sameOrb σ (e, b) (e, !b)).1 heq
    cases b
    · exact hloop e hsm
    · exact hloop e (sameOrb_symm hsm)
  -- Pick another edge e' ≠ e (since E ≥ 2)
  have hex_e' : ∃ e' : Fin E, e' ≠ e := by
    by_cases h0 : e.val = 0
    · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
  obtain ⟨e', he'⟩ := hex_e'
  -- One endpoint of e' has vertex w ≠ v
  have hex_w : ∃ d' : Dart E, d'.1 = e' ∧ vertexOf σ d' ≠ v := by
    by_cases h0 : vertexOf σ (e', false) = v
    · refine ⟨(e', true), rfl, fun h1 => hloop e' ?_⟩
      exact (orbitLabel_eq_iff_sameOrb σ (e', false) (e', true)).1 (h0.trans h1.symm)
    · exact ⟨(e', false), rfl, h0⟩
  obtain ⟨d', hd'e, hdwv⟩ := hex_w
  set w := vertexOf σ d'
  have huw : u ≠ w := by
    intro heq
    have hd'_eq : d' = (e, b) := hsame_eq d' ((orbitLabel_eq_iff_sameOrb σ (e, b) d').1 heq)
    exact he' (hd'e.symm.trans (congrArg Prod.fst hd'_eq))
  -- By hasNoCutVertex at v, there is a path from u to w avoiding v
  have hpath := hncv v (vertexOf_mem_vertexIds σ (e, !b)) u (vertexOf_mem_vertexIds σ (e, b))
    w (vertexOf_mem_vertexIds σ d') huv hdwv
  -- Extract the first edge of the path out of u
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨_, hstep, _⟩
  · exact huw heq
  · rcases hstep with ⟨e₁, hok₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hd1 : (e₁, false) = (e, b) :=
        hsame_eq (e₁, false) ((orbitLabel_eq_iff_sameOrb σ (e, b) (e₁, false)).1 h1.symm)
      have he1 : e₁ = e := congrArg Prod.fst hd1
      have hb : b = false := (congrArg Prod.snd hd1).symm
      subst he1; subst hb
      simp [v] at hok₁
    · have hd1 : (e₁, true) = (e, b) :=
        hsame_eq (e₁, true) ((orbitLabel_eq_iff_sameOrb σ (e, b) (e₁, true)).1 h1.symm)
      have he1 : e₁ = e := congrArg Prod.fst hd1
      have hb : b = true := (congrArg Prod.snd hd1).symm
      subst he1; subst hb
      simp [v] at hok₁

/-! ### 2. Generic edge deletion and the 5-line face-cycle identity -/

/-- Canonical equivalence `{d : Dart E // d.1 ≠ e} ≃ ({e' : Fin E // e' ≠ e} × Bool)`. -/
def delEdgeEquiv {E : ℕ} (e : Fin E) :
    {d : Dart E // d.1 ≠ e} ≃ ({e' : Fin E // e' ≠ e} × Bool) where
  toFun d := (⟨d.1.1, d.2⟩, d.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv d := by rcases d with ⟨⟨_, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

/-- Deleting edge `e` from `σ : Equiv.Perm (Dart E)` as a permutation on `{e' // e' ≠ e} × Bool`. -/
noncomputable def delEdgePerm {E : ℕ} (σ : Equiv.Perm (Dart E)) (e : Fin E) :
    Equiv.Perm ({e' : Fin E // e' ≠ e} × Bool) :=
  (delEdgeEquiv e).permCongr (inducePerm σ (fun d => d.1 ≠ e))

theorem delEdgePerm_connected {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) (e : Fin E) :
    ∀ x y : {e' : Fin E // e' ≠ e} × Bool,
      Relation.ReflTransGen
        (fun u v => delEdgePerm σ e u = v ∨ (u.1, !u.2) = v) x y := by
  obtain ⟨hconn, _, hloop, hncv⟩ := planarNonsep_parts h
  rw [isDartConnected_iff (by omega)] at hconn
  rw [isLoopless_iff] at hloop
  rw [hasNoCutVertex_iff] at hncv
  set u₀ := vertexOf σ (e, false)
  set v₀ := vertexOf σ (e, true)
  have huv : u₀ ≠ v₀ := fun heq => hloop e ((orbitLabel_eq_iff_sameOrb σ _ _).1 heq)
  -- First show u₀ and v₀ are still connected in σ avoiding edge e!
  have huv_avoid : Relation.ReflTransGen (VertexAdj σ (fun e' => e' != e)) u₀ v₀ := by
    -- Since deg(u₀) ≥ 2, σ (e, false) ≠ (e, false), and by looplessness its edge e₁ ≠ e
    have hne := planarNonsep_ne_self hE h (e, false)
    set d₁ := σ (e, false)
    have hd1_e : d₁.1 ≠ e := by
      intro heq
      rcases hval : σ (e, false) with ⟨e₁, b₁⟩
      have heq' : e₁ = e := by simpa [d₁, hval] using heq
      subst e₁
      cases b₁
      · exact hne hval
      · exact hloop e ⟨1, hval⟩
    have hd1_u : vertexOf σ d₁ = u₀ :=
      (orbitLabel_eq_iff_sameOrb σ d₁ (e, false)).2 (sameOrb_symm (sameOrb_apply_right σ (e, false)))
    set w := vertexOf σ (oppositeDart d₁)
    have hwu : w ≠ u₀ := by
      intro heq
      have hsame : SameOrb σ (oppositeDart d₁) d₁ :=
        (orbitLabel_eq_iff_sameOrb σ _ _).1 (heq.trans hd1_u.symm)
      rcases d₁ with ⟨e₁, b₁⟩
      cases b₁
      · exact hloop e₁ (sameOrb_symm hsame)
      · exact hloop e₁ hsame
    have hstep1 : VertexAdj σ (fun e' => e' != e) u₀ w := by
      rcases d₁ with ⟨e₁, b₁⟩
      dsimp only at hd1_e
      cases b₁
      · exact ⟨e₁, by simp [hd1_e], Or.inl ⟨hd1_u, rfl⟩⟩
      · exact ⟨e₁, by simp [hd1_e], Or.inr ⟨hd1_u, rfl⟩⟩
    by_cases hwv : w = v₀
    · exact .single (hwv ▸ hstep1)
    · -- Path from w to v₀ avoiding vertex u₀ (hence avoiding edge e!)
      have hp := hncv u₀ (vertexOf_mem_vertexIds σ (e, false)) w (vertexOf_mem_vertexIds σ _)
        v₀ (vertexOf_mem_vertexIds σ (e, true)) hwu huv.symm
      have hp' : Relation.ReflTransGen (VertexAdj σ (fun e' => e' != e)) w v₀ := by
        refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hp
        rcases hab with ⟨e', hok, hdir⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        have he'e : e' ≠ e := fun heq => by subst heq; exact hok.1 rfl
        exact ⟨e', by simp [he'e], hdir⟩
      exact .head hstep1 hp'
  -- Hence every pair of vertices in σ is connected avoiding edge e
  have hall_v : ∀ a b : Dart E,
      Relation.ReflTransGen (VertexAdj σ (fun e' => e' != e)) (vertexOf σ a) (vertexOf σ b) := by
    intro a b
    suffices ∀ v, Relation.ReflTransGen (VertexAdj σ (fun _ => true)) (vertexOf σ a) v →
        Relation.ReflTransGen (VertexAdj σ (fun e' => e' != e)) (vertexOf σ a) v from
      this (vertexOf σ b) (dart_to_vertex_path (hconn a b))
    intro v hp
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e', _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · by_cases hee : e' = e
        · subst hee; rw [← h2]; exact (h1 ▸ ih).trans huv_avoid
        · exact .tail ih ⟨e', by simp [hee], Or.inl ⟨h1, h2⟩⟩
      · by_cases hee : e' = e
        · subst hee; rw [← h2]; exact (h1 ▸ ih).trans (vertexReach_symm huv_avoid)
        · exact .tail ih ⟨e', by simp [hee], Or.inr ⟨h1, h2⟩⟩
  -- Transport vertex path to dart path of delEdgePerm
  have hsame_del : ∀ a b : {e' : Fin E // e' ≠ e} × Bool,
      SameOrb (delEdgePerm σ e) a b →
      Relation.ReflTransGen (fun u v => delEdgePerm σ e u = v ∨ (u.1, !u.2) = v) a b := by
    intro a b ⟨k, hk⟩; subst hk
    induction k with
    | zero => exact .refl
    | succ k ih => rw [Function.iterate_succ_apply']; exact .tail ih (Or.inl rfl)
  have hsame_iff : ∀ a b : {e' : Fin E // e' ≠ e} × Bool,
      SameOrb (delEdgePerm σ e) a b ↔ SameOrb σ ((delEdgeEquiv e).symm a).1 ((delEdgeEquiv e).symm b).1 := by
    intro a b
    have hiter : ∀ k (z : {d : Dart E // d.1 ≠ e}),
        (delEdgePerm σ e)^[k] (delEdgeEquiv e z) =
          delEdgeEquiv e ((inducePerm σ (fun d => d.1 ≠ e))^[k] z) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [delEdgePerm, Equiv.permCongr_apply]
    rw [← sameOrb_inducePerm_iff σ (fun d => d.1 ≠ e)]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply (delEdgeEquiv e).injective
      rw [← hiter, Equiv.apply_symm_apply, hk, Equiv.apply_symm_apply]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := hiter k ((delEdgeEquiv e).symm a)
      rw [Equiv.apply_symm_apply, hk, Equiv.apply_symm_apply] at h1
      exact h1
  intro x y
  set sx := ((delEdgeEquiv e).symm x).1
  set sy := ((delEdgeEquiv e).symm y).1
  suffices ∀ v, Relation.ReflTransGen (VertexAdj σ (fun e' => e' != e)) (vertexOf σ sx) v →
      ∀ z : {e' : Fin E // e' ≠ e} × Bool, vertexOf σ ((delEdgeEquiv e).symm z).1 = v →
        Relation.ReflTransGen
          (fun u v => delEdgePerm σ e u = v ∨ (u.1, !u.2) = v) x z from
    this (vertexOf σ sy) (hall_v sx sy) y rfl
  intro v hv
  induction hv with
  | refl =>
    intro z hz
    exact hsame_del x z ((hsame_iff x z).2 ((orbitLabel_eq_iff_sameOrb σ sx _).1 hz.symm))
  | tail _ hstep ih =>
    intro z hz
    rcases hstep with ⟨e', hok, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have he' : e' ≠ e := by simpa using hok
      let a0 : {e' : Fin E // e' ≠ e} × Bool := (⟨e', he'⟩, false)
      let a1 : {e' : Fin E // e' ≠ e} × Bool := (⟨e', he'⟩, true)
      have hp1 := ih a0 h1
      have hp2 : Relation.ReflTransGen
          (fun u v => delEdgePerm σ e u = v ∨ (u.1, !u.2) = v) a0 a1 := .single (Or.inr rfl)
      have hp3 := hsame_del a1 z ((hsame_iff a1 z).2
        ((orbitLabel_eq_iff_sameOrb σ _ _).1 (h2.trans hz.symm)))
      exact (hp1.trans hp2).trans hp3
    · have he' : e' ≠ e := by simpa using hok
      let a0 : {e' : Fin E // e' ≠ e} × Bool := (⟨e', he'⟩, false)
      let a1 : {e' : Fin E // e' ≠ e} × Bool := (⟨e', he'⟩, true)
      have hp1 := ih a1 h1
      have hp2 : Relation.ReflTransGen
          (fun u v => delEdgePerm σ e u = v ∨ (u.1, !u.2) = v) a1 a0 := .single (Or.inr rfl)
      have hp3 := hsame_del a0 z ((hsame_iff a0 z).2
        ((orbitLabel_eq_iff_sameOrb σ _ _).1 (h2.trans hz.symm)))
      exact (hp1.trans hp2).trans hp3

/-- **Core 5-line identity**: the face permutation of `delEdgePerm σ e` is literally the induced
permutation of `facePerm σ * Equiv.swap (e, false) (e, true)` on `{d // d.1 ≠ e}`! -/
theorem delEdgePerm_face_eq {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) (e : Fin E) :
    delEdgePerm σ e * edgeAlpha {e' : Fin E // e' ≠ e} =
      (delEdgeEquiv e).permCongr
        (inducePerm (facePerm σ * Equiv.swap (e, false) (e, true)) (fun d => d.1 ≠ e)) := by
  obtain ⟨_, _, hloop, _⟩ := planarNonsep_parts h
  rw [isLoopless_iff] at hloop
  set d₀ : Dart E := (e, false)
  set d₁ : Dart E := (e, true)
  set s : Dart E → Prop := fun d => d.1 ≠ e
  set ψ := facePerm σ * Equiv.swap d₀ d₁
  have hsd0_s : s (σ d₀) := by
    intro heq
    have hne := planarNonsep_ne_self hE h d₀
    rcases hval : σ d₀ with ⟨e', b'⟩
    have heq' : e' = e := by simpa [hval] using heq
    subst e'
    cases b'
    · exact hne hval
    · exact hloop e ⟨1, hval⟩
  have hsd1_s : s (σ d₁) := by
    intro heq
    have hne := planarNonsep_ne_self hE h d₁
    rcases hval : σ d₁ with ⟨e', b'⟩
    have heq' : e' = e := by simpa [hval] using heq
    subst e'
    cases b'
    · exact hloop e (sameOrb_symm ⟨1, hval⟩)
    · exact hne hval
  have hψ0 : ψ d₀ = σ d₀ := by
    change σ (oppositeDart (Equiv.swap d₀ d₁ d₀)) = σ d₀
    rw [Equiv.swap_apply_left]; rfl
  have hψ1 : ψ d₁ = σ d₁ := by
    change σ (oppositeDart (Equiv.swap d₀ d₁ d₁)) = σ d₁
    rw [Equiv.swap_apply_right]; rfl
  have hψ_s : ∀ x : Dart E, s x → ψ x = σ (oppositeDart x) := by
    intro x hx
    have h0 : x ≠ d₀ := fun h => hx (congrArg Prod.fst h)
    have h1 : x ≠ d₁ := fun h => hx (congrArg Prod.fst h)
    change σ (oppositeDart (Equiv.swap d₀ d₁ x)) = σ (oppositeDart x)
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  refine Equiv.ext fun p => ?_
  apply (delEdgeEquiv e).symm.injective
  apply Subtype.ext
  -- LHS: (inducePerm σ s ⟨oppositeDart x, hx⟩).1
  set x : Dart E := ((delEdgeEquiv e).symm p).1
  have hx : s x := ((delEdgeEquiv e).symm p).2
  have hopp_s : s (oppositeDart x) := hx
  have hlhs : ((delEdgeEquiv e).symm
      ((delEdgePerm σ e * edgeAlpha {e' : Fin E // e' ≠ e}) p)).1 =
      (inducePerm σ s ⟨oppositeDart x, hopp_s⟩).1 := by
    rcases p with ⟨⟨e', he'⟩, b⟩
    change ((delEdgeEquiv e).symm
      (delEdgeEquiv e (inducePerm σ s ⟨(e', !b), he'⟩))).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hrhs : ((delEdgeEquiv e).symm
      ((delEdgeEquiv e).permCongr (inducePerm ψ s) p)).1 =
      (inducePerm ψ s ⟨x, hx⟩).1 := by
    simp [Equiv.permCongr_apply, x]
  rw [hlhs, hrhs]
  have hψx : ψ x = σ (oppositeDart x) := hψ_s x hx
  by_cases h1 : s (σ (oppositeDart x))
  · rw [inducePerm_eq_of_mem σ s ⟨oppositeDart x, hopp_s⟩ h1,
      inducePerm_eq_of_mem ψ s ⟨x, hx⟩ (hψx.symm ▸ h1), hψx]
  · -- σ (oppositeDart x) is either d₀ or d₁!
    have hcase : σ (oppositeDart x) = d₀ ∨ σ (oppositeDart x) = d₁ := by
      have heq : (σ (oppositeDart x)).1 = e := by
        by_contra hne; exact h1 hne
      rcases hval : σ (oppositeDart x) with ⟨e', b'⟩
      rw [hval] at heq; dsimp only at heq; subst heq
      cases b' <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcase with h0 | h1'
    · -- First return of σ from oppositeDart x is 2 (hitting d₀ then σ d₀ ∈ s)
      have hk_σ : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ = 2 := by
        have hpos := firstReturn_pos σ s ⟨oppositeDart x, hopp_s⟩
        have hne1 : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ ≠ 1 := by
          intro h1eq
          have hm := firstReturn_mem σ s ⟨oppositeDart x, hopp_s⟩
          rw [h1eq, Function.iterate_one] at hm; exact h1 hm
        have hle2 : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ ≤ 2 := by
          by_contra hgt
          exact firstReturn_min σ s ⟨oppositeDart x, hopp_s⟩ (j := 2) (by omega) (by omega)
            (show s (σ (σ (oppositeDart x))) by rw [h0]; exact hsd0_s)
        omega
      have hk_ψ : firstReturn ψ s ⟨x, hx⟩ = 2 := by
        have hpos := firstReturn_pos ψ s ⟨x, hx⟩
        have hne1 : firstReturn ψ s ⟨x, hx⟩ ≠ 1 := by
          intro h1eq
          have hm := firstReturn_mem ψ s ⟨x, hx⟩
          rw [h1eq, Function.iterate_one, hψx] at hm; exact h1 hm
        have hle2 : firstReturn ψ s ⟨x, hx⟩ ≤ 2 := by
          by_contra hgt
          exact firstReturn_min ψ s ⟨x, hx⟩ (j := 2) (by omega) (by omega)
            (show s (ψ (ψ x)) by rw [hψx, h0, hψ0]; exact hsd0_s)
        omega
      rw [inducePerm_apply_val, inducePerm_apply_val, hk_σ, hk_ψ]
      show σ (σ (oppositeDart x)) = ψ (ψ x)
      rw [hψx, h0, hψ0]
    · have hk_σ : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ = 2 := by
        have hpos := firstReturn_pos σ s ⟨oppositeDart x, hopp_s⟩
        have hne1 : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ ≠ 1 := by
          intro h1eq
          have hm := firstReturn_mem σ s ⟨oppositeDart x, hopp_s⟩
          rw [h1eq, Function.iterate_one] at hm; exact h1 hm
        have hle2 : firstReturn σ s ⟨oppositeDart x, hopp_s⟩ ≤ 2 := by
          by_contra hgt
          exact firstReturn_min σ s ⟨oppositeDart x, hopp_s⟩ (j := 2) (by omega) (by omega)
            (show s (σ (σ (oppositeDart x))) by rw [h1']; exact hsd1_s)
        omega
      have hk_ψ : firstReturn ψ s ⟨x, hx⟩ = 2 := by
        have hpos := firstReturn_pos ψ s ⟨x, hx⟩
        have hne1 : firstReturn ψ s ⟨x, hx⟩ ≠ 1 := by
          intro h1eq
          have hm := firstReturn_mem ψ s ⟨x, hx⟩
          rw [h1eq, Function.iterate_one, hψx] at hm; exact h1 hm
        have hle2 : firstReturn ψ s ⟨x, hx⟩ ≤ 2 := by
          by_contra hgt
          exact firstReturn_min ψ s ⟨x, hx⟩ (j := 2) (by omega) (by omega)
            (show s (ψ (ψ x)) by rw [hψx, h1', hψ1]; exact hsd1_s)
        omega
      rw [inducePerm_apply_val, inducePerm_apply_val, hk_σ, hk_ψ]
      show σ (σ (oppositeDart x)) = ψ (ψ x)
      rw [hψx, h1', hψ1]

theorem delEdgePerm_counts {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) (e : Fin E) :
    cycleCount (delEdgePerm σ e) = numVertices σ ∧
    cycleCount (delEdgePerm σ e * edgeAlpha {e' : Fin E // e' ≠ e}) =
      cycleCount (facePerm σ * Equiv.swap (e, false) (e, true)) := by
  obtain ⟨_, _, hloop, _⟩ := planarNonsep_parts h
  rw [isLoopless_iff] at hloop
  set d₀ : Dart E := (e, false)
  set d₁ : Dart E := (e, true)
  set s : Dart E → Prop := fun d => d.1 ≠ e
  have hsd0_s : s (σ d₀) := by
    intro heq
    have hne := planarNonsep_ne_self hE h d₀
    rcases hval : σ d₀ with ⟨e', b'⟩
    have heq' : e' = e := by simpa [hval] using heq
    subst e'
    cases b'
    · exact hne hval
    · exact hloop e ⟨1, hval⟩
  have hsd1_s : s (σ d₁) := by
    intro heq
    have hne := planarNonsep_ne_self hE h d₁
    rcases hval : σ d₁ with ⟨e', b'⟩
    have heq' : e' = e := by simpa [hval] using heq
    subst e'
    cases b'
    · exact hloop e (sameOrb_symm ⟨1, hval⟩)
    · exact hne hval
  have hcard_all : ∀ (p : Equiv.Perm (Dart E)),
      (∀ d : Dart E, ∃ d' : Dart E, s d' ∧ SameOrb p d d') →
      cycleCount (inducePerm p s) = cycleCount p := by
    intro p hall
    rw [cycleCount_inducePerm]
    unfold cycleCount
    refine Nat.card_congr
      { toFun := Subtype.val
        invFun := fun c => ⟨c, Quotient.inductionOn c fun d =>
          let ⟨d', hs', hsame⟩ := hall d
          ⟨d', hs', Quotient.sound (sameOrb_symm hsame)⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  constructor
  · unfold delEdgePerm
    rw [cycleCount_congr_equiv, numVertices_eq_cycleCount]
    refine hcard_all σ fun d => ?_
    by_cases hd : s d
    · exact ⟨d, hd, sameOrb_refl σ d⟩
    · have hcase : d = d₀ ∨ d = d₁ := by
        have heq : d.1 = e := by by_contra hne; exact hd hne
        rcases d with ⟨e', b'⟩; dsimp only at heq; subst heq
        cases b' <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hcase with rfl | rfl
      · exact ⟨σ d₀, hsd0_s, sameOrb_apply_right σ d₀⟩
      · exact ⟨σ d₁, hsd1_s, sameOrb_apply_right σ d₁⟩
  · rw [delEdgePerm_face_eq hE h e, cycleCount_congr_equiv]
    set ψ := facePerm σ * Equiv.swap d₀ d₁
    have hψ0 : ψ d₀ = σ d₀ := by
      change σ (oppositeDart (Equiv.swap d₀ d₁ d₀)) = σ d₀; rw [Equiv.swap_apply_left]; rfl
    have hψ1 : ψ d₁ = σ d₁ := by
      change σ (oppositeDart (Equiv.swap d₀ d₁ d₁)) = σ d₁; rw [Equiv.swap_apply_right]; rfl
    refine hcard_all ψ fun d => ?_
    by_cases hd : s d
    · exact ⟨d, hd, sameOrb_refl ψ d⟩
    · have hcase : d = d₀ ∨ d = d₁ := by
        have heq : d.1 = e := by by_contra hne; exact hd hne
        rcases d with ⟨e', b'⟩; dsimp only at heq; subst heq
        cases b' <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hcase with rfl | rfl
      · exact ⟨σ d₀, hsd0_s, hψ0 ▸ sameOrb_apply_right ψ d₀⟩
      · exact ⟨σ d₁, hsd1_s, hψ1 ▸ sameOrb_apply_right ψ d₁⟩

/-! ### 3. Duality preserves `PlanarNonsep` (`E ≥ 2`) -/

theorem isLoopless_dualPerm {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) : isLoopless (dualPerm σ) = true := by
  obtain ⟨_, heuler, _, _⟩ := planarNonsep_parts h
  rw [isLoopless_iff]
  intro e hsame
  have hne : (e, false) ≠ (e, true) := by simp
  haveI : Nonempty {e' : Fin E // e' ≠ e} := by
    by_cases h0 : e.val = 0
    · exact ⟨⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩⟩
  have he_le := euler_le_of_connected (delEdgePerm σ e) (delEdgePerm_connected hE h e)
  obtain ⟨hV, hF⟩ := delEdgePerm_counts hE h e
  have hcard : Fintype.card {e' : Fin E // e' ≠ e} = E - 1 := by
    have h1 : Fintype.card {e' : Fin E // e' ≠ e} = (Finset.univ.erase e).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.1 hx).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
  have hF_split : cycleCount (facePerm σ * Equiv.swap (e, false) (e, true)) = numFaces σ + 1 := by
    rw [cycleCount_mul_swap_of_sameOrb (facePerm σ) hne hsame, numFaces_eq_cycleCount]
  rw [hV, hF, hF_split, hcard] at he_le
  omega

theorem hasNoCutVertex_dualPerm {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) : hasNoCutVertex (dualPerm σ) = true := by
  classical
  obtain ⟨hconn, heuler, hloop, hncv⟩ := planarNonsep_parts h
  have hloop_d : isLoopless (dualPerm σ) = true := isLoopless_dualPerm hE h
  have hconn_d : isDartConnected (dualPerm σ) = true := by
    rw [isDartConnected_dualPerm (by omega)]; exact hconn
  rw [isLoopless_iff] at hloop hloop_d
  rw [hasNoCutVertex_iff] at hncv ⊢
  -- Suppose for contradiction that dualPerm σ (= facePerm σ) has a cut vertex fStar
  by_contra hcut
  push_neg at hcut
  obtain ⟨fStar, hfStar_mem, fA, hfA_mem, fB, hfB_mem, hfA_ne, hfB_ne, hnot_reach⟩ := hcut
  -- Let ok_f be the edges not incident to fStar in dualPerm σ
  let ok_f : Fin E → Bool := fun e =>
    vertexOf (dualPerm σ) (e, false) != fStar && vertexOf (dualPerm σ) (e, true) != fStar
  let R := Relation.ReflTransGen (VertexAdj (dualPerm σ) ok_f)
  -- R is an equivalence relation on Finset F_rem = (vertexIds (dualPerm σ)).toFinset.erase fStar
  let F_all : Finset ℕ := (vertexIds (dualPerm σ)).toFinset
  let F_rem : Finset ℕ := F_all.erase fStar
  let compOf (f : ℕ) : Finset ℕ := F_rem.filter fun g => R f g
  let comps : Finset (Finset ℕ) := F_rem.image compOf
  -- Each component C ∈ comps is nonempty and disjoint from distinct components
  have hR_symm : ∀ a b, R a b → R b a := fun _ _ hab => vertexReach_symm hab
  have hR_trans : ∀ a b c, R a b → R b c → R a c := fun _ _ _ h1 h2 => h1.trans h2
  have hcomp_self : ∀ f ∈ F_rem, f ∈ compOf f := fun f hf =>
    Finset.mem_filter.2 ⟨hf, .refl⟩
  have hcomp_eq_of_R : ∀ f g, R f g → compOf f = compOf g := by
    intro f g hfg
    ext x; simp only [compOf, Finset.mem_filter]
    exact ⟨fun ⟨hx, hfx⟩ => ⟨hx, hR_trans g f x (hR_symm f g hfg) hfx⟩,
           fun ⟨hx, hgx⟩ => ⟨hx, hR_trans f g x hfg hgx⟩⟩
  have hcomp_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.1 h2
    have h1x : R f₁ x := (Finset.mem_filter.1 hx1).2
    have h2x : R f₂ x := (Finset.mem_filter.1 hx2).2
    exact hne (hcomp_eq_of_R f₁ f₂ (hR_trans f₁ x f₂ h1x (hR_symm f₂ x h2x)))
  have hcomp_ne_AB : compOf fA ≠ compOf fB := by
    intro heq
    have hB_in : fB ∈ compOf fA := by
      rw [heq]; exact hcomp_self fB (Finset.mem_erase.2 ⟨hfB_ne, List.mem_toFinset.2 hfB_mem⟩)
    exact hnot_reach (Finset.mem_filter.1 hB_in).2
  have hk_ge2 : 2 ≤ comps.card := by
    have hA_in : compOf fA ∈ comps :=
      Finset.mem_image_of_mem compOf (Finset.mem_erase.2 ⟨hfA_ne, List.mem_toFinset.2 hfA_mem⟩)
    have hB_in : compOf fB ∈ comps :=
      Finset.mem_image_of_mem compOf (Finset.mem_erase.2 ⟨hfB_ne, List.mem_toFinset.2 hfB_mem⟩)
    have hsub : ({compOf fA, compOf fB} : Finset (Finset ℕ)) ⊆ comps := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({compOf fA, compOf fB} : Finset (Finset ℕ)).card = 2 :=
      Finset.card_pair hcomp_ne_AB
    exact hcard2 ▸ Finset.card_le_card hsub
  -- Partition Fin E by edgeSet C = {e : Fin E | faceOf σ (e, false) ∈ C ∨ faceOf σ (e, true) ∈ C}
  let edgeSet (C : Finset ℕ) : Finset (Fin E) :=
    Finset.univ.filter fun e => faceOf σ (e, false) ∈ C ∨ faceOf σ (e, true) ∈ C
  -- Every edge e belongs to a UNIQUE C ∈ comps!
  have hedge_unique : ∀ e : Fin E, ∃! C ∈ comps, e ∈ edgeSet C := by
    intro e
    have hne_end : faceOf σ (e, false) ≠ faceOf σ (e, true) := fun heq =>
      hloop_d e ((orbitLabel_eq_iff_sameOrb (dualPerm σ) _ _).1 heq)
    -- At least one end of e is ≠ fStar
    have hex_rem : ∃ b : Bool, faceOf σ (e, b) ∈ F_rem := by
      by_cases h0 : faceOf σ (e, false) = fStar
      · refine ⟨true, Finset.mem_erase.2 ⟨fun h1 => hne_end (h0.trans h1.symm),
          List.mem_toFinset.2 (vertexOf_mem_vertexIds (dualPerm σ) (e, true))⟩⟩
      · exact ⟨false, Finset.mem_erase.2 ⟨h0,
          List.mem_toFinset.2 (vertexOf_mem_vertexIds (dualPerm σ) (e, false))⟩⟩
    obtain ⟨b₀, hb₀⟩ := hex_rem
    refine ⟨compOf (faceOf σ (e, b₀)),
      ⟨Finset.mem_image_of_mem compOf hb₀, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩⟩, ?_⟩
    · cases b₀
      · exact Or.inl (hcomp_self _ hb₀)
      · exact Or.inr (hcomp_self _ hb₀)
    · rintro C' ⟨hC'_mem, heC'⟩
      have he_or := (Finset.mem_filter.1 heC').2
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hC'_mem
      -- If both ends of e are ≠ fStar, ok_f e = true so they are R-related!
      have hboth : ∀ b : Bool, faceOf σ (e, b) ∈ compOf f' →
          compOf f' = compOf (faceOf σ (e, b₀)) := by
        intro b hb_in
        have hRf : R f' (faceOf σ (e, b)) := (Finset.mem_filter.1 hb_in).2
        by_cases hbb : b = b₀
        · subst hbb; exact hcomp_eq_of_R f' _ hRf
        · have hb_ne : faceOf σ (e, b) ≠ fStar :=
            (Finset.mem_erase.1 (Finset.mem_filter.1 hb_in).1).1
          have hb0_ne : faceOf σ (e, b₀) ≠ fStar := (Finset.mem_erase.1 hb₀).1
          have hok_e : ok_f e = true := by
            simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq]
            have hvd : ∀ d, vertexOf (dualPerm σ) d = faceOf σ d := fun _ => rfl
            simp only [hvd]
            cases b <;> cases b₀ <;> simp_all
          have hadj : VertexAdj (dualPerm σ) ok_f (faceOf σ (e, b)) (faceOf σ (e, b₀)) := by
            cases b <;> cases b₀ <;> first
              | exact absurd rfl hbb
              | exact ⟨e, hok_e, Or.inl ⟨rfl, rfl⟩⟩
              | exact ⟨e, hok_e, Or.inr ⟨rfl, rfl⟩⟩
          exact hcomp_eq_of_R f' _ (hR_trans f' _ _ hRf (.single hadj))
      rcases he_or with h0 | h1
      · exact hboth false h0
      · exact hboth true h1
  -- For each C ∈ comps, edgeSet C is nonempty AND contains an edge meeting fStar!
  have hedge_fStar : ∀ C ∈ comps,
      ∃ e ∈ edgeSet C, faceOf σ (e, false) = fStar ∨ faceOf σ (e, true) = fStar := by
    intro C hC
    obtain ⟨f, hf_rem, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨df, hdf⟩ := (mem_vertexIds_iff (dualPerm σ) f).1
      (List.mem_toFinset.1 (Finset.mem_erase.1 hf_rem).2)
    obtain ⟨ds, hds⟩ := (mem_vertexIds_iff (dualPerm σ) fStar).1 hfStar_mem
    have hpath_d := (isDartConnected_iff (by omega) (dualPerm σ)).1 hconn_d df ds
    have hpath_v := dart_to_vertex_path hpath_d
    rw [hdf, hds] at hpath_v
    -- Walk along hpath_v from f ∈ compOf f to fStar ∉ compOf f; find first step leaving compOf f!
    have hex_exit : ∃ u v, u ∈ compOf f ∧ v ∉ compOf f ∧
        VertexAdj (dualPerm σ) (fun _ => true) u v := by
      have hf_in : f ∈ compOf f := hcomp_self f hf_rem
      have hfs_out : fStar ∉ compOf f := fun hm =>
        (Finset.mem_erase.1 (Finset.mem_filter.1 hm).1).1 rfl
      suffices ∀ w, Relation.ReflTransGen (VertexAdj (dualPerm σ) (fun _ => true)) f w →
          w ∉ compOf f →
          ∃ u v, u ∈ compOf f ∧ v ∉ compOf f ∧ VertexAdj (dualPerm σ) (fun _ => true) u v from
        this fStar hpath_v hfs_out
      intro w hw
      induction hw with
      | refl => intro hnot; exact absurd hf_in hnot
      | @tail a b _ hstep ih =>
        intro hb_out
        by_cases ha : a ∈ compOf f
        · exact ⟨a, b, ha, hb_out, hstep⟩
        · exact ih ha
    obtain ⟨u, v, hu_in, hv_out, ⟨e, _, hdir⟩⟩ := hex_exit
    have hv_eq : v = fStar := by
      by_contra hv_ne
      have hu_ne : u ≠ fStar := (Finset.mem_erase.1 (Finset.mem_filter.1 hu_in).1).1
      have hok_e : ok_f e = true := by
        simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq]
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [h1]; exact hu_ne, by rw [h2]; exact hv_ne⟩
        · exact ⟨by rw [h2]; exact hv_ne, by rw [h1]; exact hu_ne⟩
      have hv_rem : v ∈ F_rem := by
        refine Finset.mem_erase.2 ⟨hv_ne, List.mem_toFinset.2 ?_⟩
        rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2] <;> exact vertexOf_mem_vertexIds _ _
      have hv_in : v ∈ compOf f := Finset.mem_filter.2
        ⟨hv_rem, hR_trans f u v (Finset.mem_filter.1 hu_in).2 (.single ⟨e, hok_e, hdir⟩)⟩
      exact hv_out hv_in
    subst hv_eq
    have hvd : ∀ d, vertexOf (dualPerm σ) d = faceOf σ d := fun _ => rfl
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hvd] at h1 h2
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, Or.inl (h1.symm ▸ hu_in)⟩, Or.inr h2⟩
    · rw [hvd] at h1 h2
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, Or.inr (h1.symm ▸ hu_in)⟩, Or.inl h2⟩
  -- For each C ∈ comps, build the induced submap σ_C on edgeSet C × Bool and apply Euler!
  -- Vertices of σ meeting edgeSet C:
  let V_all : Finset ℕ := (vertexIds σ).toFinset
  let V_of (C : Finset ℕ) : Finset ℕ :=
    V_all.filter fun v => ∃ e ∈ edgeSet C, vertexOf σ (e, false) = v ∨ vertexOf σ (e, true) = v
  have heuler_C : ∀ C ∈ comps, (V_of C).card + (C.card + 1) ≤ (edgeSet C).card + 2 := by
    intro C hC
    obtain ⟨e₀, he₀_mem, he₀_fStar⟩ := hedge_fStar C hC
    let ι := {e : Fin E // e ∈ edgeSet C}
    haveI : Nonempty ι := ⟨⟨e₀, he₀_mem⟩⟩
    let eqC : {d : Dart E // d.1 ∈ edgeSet C} ≃ (ι × Bool) :=
      { toFun := fun d => (⟨d.1.1, d.2⟩, d.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let σC : Equiv.Perm (ι × Bool) := eqC.permCongr (inducePerm σ (fun d => d.1 ∈ edgeSet C))
    -- Crucial pointwise fact: on any dart d with faceOf σ d ∈ C,
    -- (σC * edgeAlpha ι) agrees with facePerm σ!
    have hface_mem_E : ∀ d : Dart E, faceOf σ d ∈ C → d.1 ∈ edgeSet C := by
      intro d hd
      rcases d with ⟨e, b⟩
      cases b
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ e, Or.inl hd⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ e, Or.inr hd⟩
    have hface_step : ∀ p : ι × Bool, faceOf σ (p.1.1, p.2) ∈ C →
        ((σC * edgeAlpha ι) p).1.1 = (facePerm σ (p.1.1, p.2)).1 ∧
        ((σC * edgeAlpha ι) p).2 = (facePerm σ (p.1.1, p.2)).2 := by
      intro p hp
      set d : Dart E := (p.1.1, p.2)
      have hfd_in : faceOf σ (facePerm σ d) ∈ C := by
        have heq : faceOf σ (facePerm σ d) = faceOf σ d :=
          (orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).2 (sameOrb_symm (sameOrb_apply_right _ d))
        rwa [heq]
      have hfd_E : (facePerm σ d).1 ∈ edgeSet C := hface_mem_E (facePerm σ d) hfd_in
      have hstep_ind : (inducePerm σ (fun x => x.1 ∈ edgeSet C) ⟨oppositeDart d, p.1.2⟩).1 =
          facePerm σ d := by
        exact inducePerm_eq_of_mem σ (fun x => x.1 ∈ edgeSet C) ⟨oppositeDart d, p.1.2⟩ hfd_E
      have h1 : (eqC.symm ((σC * edgeAlpha ι) p)).1 = facePerm σ d := by
        rcases p with ⟨⟨e, he⟩, b⟩
        simpa [σC, eqC, edgeAlpha, Equiv.permCongr_apply, oppositeDart, d] using hstep_ind
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    -- Helper: SameOrb (σC * edgeAlpha ι) matches SameOrb (facePerm σ) for darts on faces in C
    have hface_iter : ∀ k (p : ι × Bool), faceOf σ (p.1.1, p.2) ∈ C →
        (((σC * edgeAlpha ι)^[k] p).1.1, ((σC * edgeAlpha ι)^[k] p).2) =
          (facePerm σ)^[k] (p.1.1, p.2) := by
      intro k
      induction k with
      | zero => intro p _; rfl
      | succ k ih =>
        intro p hp
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hp_k : faceOf σ (((σC * edgeAlpha ι)^[k] p).1.1, ((σC * edgeAlpha ι)^[k] p).2) ∈ C := by
          rw [ih p hp]
          have heq : faceOf σ ((facePerm σ)^[k] (p.1.1, p.2)) = faceOf σ (p.1.1, p.2) :=
            (orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).2 (sameOrb_symm ⟨k, rfl⟩)
          rwa [heq]
        have hs := hface_step ((σC * edgeAlpha ι)^[k] p) hp_k
        exact Prod.ext (hs.1.trans (congrArg Prod.fst (congrArg (facePerm σ) (ih p hp))))
          (hs.2.trans (congrArg Prod.snd (congrArg (facePerm σ) (ih p hp))))
    -- 1. Show σC is connected!
    have hconn_C : ∀ x y : ι × Bool,
        Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) x y := by
      -- First note: every (σC * edgeAlpha ι)-step is 2 steps of (σC or edgeAlpha)!
      have hφ_reach : ∀ a b : ι × Bool, SameOrb (σC * edgeAlpha ι) a b →
          Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) a b := by
        intro a b ⟨k, hk⟩; subst hk
        induction k with
        | zero => exact .refl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have h1 : Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v)
              ((σC * edgeAlpha ι)^[k] a) (edgeAlpha ι ((σC * edgeAlpha ι)^[k] a)) :=
            .single (Or.inr rfl)
          have h2 : Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v)
              (edgeAlpha ι ((σC * edgeAlpha ι)^[k] a))
              ((σC * edgeAlpha ι) ((σC * edgeAlpha ι)^[k] a)) :=
            .single (Or.inl rfl)
          exact (ih.trans h1).trans h2
      -- Every dart p : ι × Bool either has face in C, or its oppositeDart has face in C!
      have hto_C : ∀ p : ι × Bool, ∃ p' : ι × Bool,
          faceOf σ (p'.1.1, p'.2) ∈ C ∧
          Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) p p' ∧
          Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) p' p := by
        intro p
        by_cases hp : faceOf σ (p.1.1, p.2) ∈ C
        · exact ⟨p, hp, .refl, .refl⟩
        · have hmem := (Finset.mem_filter.1 p.1.2).2
          have hopp : faceOf σ (p.1.1, !p.2) ∈ C := by
            rcases p with ⟨e, b⟩; cases b <;> simp_all
          exact ⟨(p.1, !p.2), hopp, .single (Or.inr rfl),
            .single (Or.inr (by rcases p with ⟨e, b⟩; simp))⟩
      -- Any two darts p, q with faceOf ∈ C are connected because C is a single R-component!
      have hC_conn : ∀ p q : ι × Bool,
          faceOf σ (p.1.1, p.2) ∈ C → faceOf σ (q.1.1, q.2) ∈ C →
          Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) p q := by
        intro p q hp hq
        obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.1 hC
        have hRpq : R (faceOf σ (p.1.1, p.2)) (faceOf σ (q.1.1, q.2)) :=
          hR_trans _ f₀ _ (hR_symm _ _ (Finset.mem_filter.1 hp).2) (Finset.mem_filter.1 hq).2
        suffices ∀ f, R (faceOf σ (p.1.1, p.2)) f →
            ∀ r : ι × Bool, faceOf σ (r.1.1, r.2) = f →
              Relation.ReflTransGen (fun u v => σC u = v ∨ (u.1, !u.2) = v) p r from
          this _ hRpq q rfl
        intro f hf
        induction hf with
        | refl =>
          intro r hr
          obtain ⟨k, hk⟩ := (orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).1 hr.symm
          have hiter_eq := hface_iter k p hp
          have hr_eq : (σC * edgeAlpha ι)^[k] p = r := by
            rcases r with ⟨⟨er, her⟩, br⟩
            have h1 := hiter_eq.trans hk
            exact Prod.ext (Subtype.ext (by simpa using congrArg Prod.fst h1))
              (by simpa using congrArg Prod.snd h1)
          exact hφ_reach p r ⟨k, hr_eq⟩
        | @tail u v hprev hstep ih =>
          intro r hr
          have hfu : R f₀ u := hR_trans f₀ _ u (Finset.mem_filter.1 hp).2 hprev
          have hfv : R f₀ v := hR_trans f₀ _ v (Finset.mem_filter.1 hp).2 (hprev.tail hstep)
          have hu_in : u ∈ compOf f₀ := by
            refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, List.mem_toFinset.2 ?_⟩, hfu⟩
            · rcases hstep with ⟨e', hok', ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                rw [← h1]; exact hok'.1
              · simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                rw [← h1]; exact hok'.2
            · rcases hstep with ⟨e', _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;>
                rw [← h1] <;> exact vertexOf_mem_vertexIds _ _
          have hv_in : v ∈ compOf f₀ := by
            refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, List.mem_toFinset.2 ?_⟩, hfv⟩
            · rcases hstep with ⟨e', hok', ⟨_, h2⟩ | ⟨_, h2⟩⟩
              · simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                rw [← h2]; exact hok'.2
              · simp only [ok_f, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                rw [← h2]; exact hok'.1
            · rcases hstep with ⟨e', _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;>
                rw [← h2] <;> exact vertexOf_mem_vertexIds _ _
          have hvd : ∀ d, vertexOf (dualPerm σ) d = faceOf σ d := fun _ => rfl
          rcases hstep with ⟨e', _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [hvd] at h1 h2
            have he'_E : e' ∈ edgeSet (compOf f₀) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ e', Or.inl (h1.symm ▸ hu_in)⟩
            let a0 : ι × Bool := (⟨e', he'_E⟩, false)
            let a1 : ι × Bool := (⟨e', he'_E⟩, true)
            have hp0 := ih a0 h1
            have hp1 : Relation.ReflTransGen
                (fun u v => σC u = v ∨ (u.1, !u.2) = v) a0 a1 := .single (Or.inr rfl)
            obtain ⟨k, hk⟩ := (orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).1 (h2.trans hr.symm)
            have hit := hface_iter k a1 (h2.symm ▸ hv_in)
            have hr_eq : (σC * edgeAlpha ι)^[k] a1 = r := by
              rcases r with ⟨⟨er, her⟩, br⟩
              have h1' := hit.trans hk
              exact Prod.ext (Subtype.ext (by simpa using congrArg Prod.fst h1'))
                (by simpa using congrArg Prod.snd h1')
            exact (hp0.trans hp1).trans (hφ_reach a1 r ⟨k, hr_eq⟩)
          · rw [hvd] at h1 h2
            have he'_E : e' ∈ edgeSet (compOf f₀) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ e', Or.inr (h1.symm ▸ hu_in)⟩
            let a0 : ι × Bool := (⟨e', he'_E⟩, false)
            let a1 : ι × Bool := (⟨e', he'_E⟩, true)
            have hp0 := ih a1 h1
            have hp1 : Relation.ReflTransGen
                (fun u v => σC u = v ∨ (u.1, !u.2) = v) a1 a0 := .single (Or.inr rfl)
            obtain ⟨k, hk⟩ := (orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).1 (h2.trans hr.symm)
            have hit := hface_iter k a0 (h2.symm ▸ hv_in)
            have hr_eq : (σC * edgeAlpha ι)^[k] a0 = r := by
              rcases r with ⟨⟨er, her⟩, br⟩
              have h1' := hit.trans hk
              exact Prod.ext (Subtype.ext (by simpa using congrArg Prod.fst h1'))
                (by simpa using congrArg Prod.snd h1')
            exact (hp0.trans hp1).trans (hφ_reach a0 r ⟨k, hr_eq⟩)
      intro x y
      obtain ⟨x', hx', hxx', _⟩ := hto_C x
      obtain ⟨y', hy', _, hy'y⟩ := hto_C y
      exact (hxx'.trans (hC_conn x' y' hx' hy')).trans hy'y
    -- 2. Apply connected Euler inequality to σC
    have heul := euler_le_of_connected σC hconn_C
    -- 3. Count vertices of σC: cycleCount σC = (V_of C).card
    have hV_eq : cycleCount σC = (V_of C).card := by
      unfold σC
      rw [cycleCount_congr_equiv, cycleCount_inducePerm]
      have hcardV : (V_of C).card = Nat.card {v : ℕ // v ∈ V_of C} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hcardV]
      refine Nat.card_congr
        { toFun := fun q =>
            ⟨vertexOf σ (Classical.choose q.2), by
              have hsp := Classical.choose_spec q.2
              refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ?_⟩
              rcases hval : Classical.choose q.2 with ⟨e', b'⟩
              refine ⟨e', by simpa [hval] using hsp.1, ?_⟩
              cases b' <;> simp [hval]⟩
          invFun := fun v =>
            let h := (Finset.mem_filter.1 v.2).2
            let e' := Classical.choose h
            let he' := Classical.choose_spec h
            let d' : Dart E := if vertexOf σ (e', false) = v.1 then (e', false) else (e', true)
            ⟨Quotient.mk (sameOrbSetoid σ) d', ⟨d', by dsimp only [d']; split_ifs <;> exact he'.1, rfl⟩⟩
          left_inv := fun q => by
            apply Subtype.ext
            dsimp only
            have hq := Classical.choose_spec q.2
            set v0 := vertexOf σ (Classical.choose q.2)
            have hv0 : v0 ∈ V_of C := by
              refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ?_⟩
              rcases hval : Classical.choose q.2 with ⟨e', b'⟩
              refine ⟨e', by simpa [hval] using hq.1, ?_⟩
              cases b'
              · exact Or.inl (by simp [v0, hval])
              · exact Or.inr (by simp [v0, hval])
            have he' := Classical.choose_spec (Finset.mem_filter.1 hv0).2
            set e' := Classical.choose (Finset.mem_filter.1 hv0).2
            set d' : Dart E := if vertexOf σ (e', false) = v0 then (e', false) else (e', true)
            have hd'v : vertexOf σ d' = v0 := by
              by_cases h0 : vertexOf σ (e', false) = v0
              · simp [d', h0]
              · simp only [d', h0, ↓reduceIte]
                exact he'.2.resolve_left h0
            have hsame : SameOrb σ d' (Classical.choose q.2) :=
              (orbitLabel_eq_iff_sameOrb σ _ _).1 hd'v
            exact (Quotient.sound hsame).trans hq.2
          right_inv := fun v => by
            apply Subtype.ext
            dsimp only
            set h := (Finset.mem_filter.1 v.2).2
            set e' := Classical.choose h
            set he' := Classical.choose_spec h
            set d' : Dart E := if vertexOf σ (e', false) = v.1 then (e', false) else (e', true)
            have hd'v : vertexOf σ d' = v.1 := by
              by_cases h0 : vertexOf σ (e', false) = v.1
              · simp [d', h0]
              · simp only [d', h0, ↓reduceIte]; exact he'.2.resolve_left h0
            have hsp := Classical.choose_spec (show ∃ a : Dart E, a.1 ∈ edgeSet C ∧
                Quotient.mk (sameOrbSetoid σ) a = Quotient.mk (sameOrbSetoid σ) d' from
              ⟨d', by dsimp only [d']; split_ifs <;> exact he'.1, rfl⟩)
            have hsame : SameOrb σ (Classical.choose _) d' := Quotient.exact hsp.2
            exact ((orbitLabel_eq_iff_sameOrb σ _ _).2 hsame).trans hd'v }
    -- 4. Lower bound on faces of σC: C.card + 1 ≤ cycleCount (σC * edgeAlpha ι)
    have hF_ge : C.card + 1 ≤ cycleCount (σC * edgeAlpha ι) := by
      -- Inject Option {f // f ∈ C} into Quotient (sameOrbSetoid (σC * edgeAlpha ι)):
      -- some f ↦ cycle of any dart on face f; none ↦ cycle of the dart of e₀ on fStar!
      let dStar : ι × Bool :=
        if faceOf σ (e₀, false) = fStar then (⟨e₀, he₀_mem⟩, false) else (⟨e₀, he₀_mem⟩, true)
      have hdStar_f : faceOf σ (dStar.1.1, dStar.2) = fStar := by
        by_cases h0 : faceOf σ (e₀, false) = fStar
        · simp [dStar, h0]
        · simp only [dStar, h0, ↓reduceIte]; exact he₀_fStar.resolve_left h0
      have hf_dart : ∀ f ∈ C, ∃ p : ι × Bool, faceOf σ (p.1.1, p.2) = f := by
        intro f hf
        obtain ⟨f₀, _, hCeq⟩ := Finset.mem_image.1 hC
        have hf_rem : f ∈ F_rem := by rw [← hCeq] at hf; exact (Finset.mem_filter.1 hf).1
        obtain ⟨d, hd⟩ := (mem_vertexIds_iff (dualPerm σ) f).1
          (List.mem_toFinset.1 (Finset.mem_erase.1 hf_rem).2)
        have hd' : faceOf σ d = f := hd
        have hdE : d.1 ∈ edgeSet C := hface_mem_E d (hd'.symm ▸ hf)
        exact ⟨(⟨d.1, hdE⟩, d.2), hd'⟩
      let injF : Option {f : ℕ // f ∈ C} → Quotient (sameOrbSetoid (σC * edgeAlpha ι)) :=
        fun
        | none => Quotient.mk _ dStar
        | some f => Quotient.mk _ (Classical.choose (hf_dart f.1 f.2))
      have hinj : Function.Injective injF := by
        intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some fb =>
            exfalso
            have hsame : SameOrb (σC * edgeAlpha ι) dStar (Classical.choose (hf_dart fb.1 fb.2)) :=
              Quotient.exact hab
            obtain ⟨k, hk⟩ := sameOrb_symm hsame
            have hfb := Classical.choose_spec (hf_dart fb.1 fb.2)
            have hit := hface_iter k (Classical.choose (hf_dart fb.1 fb.2)) (hfb.symm ▸ fb.2)
            rw [hk] at hit
            have hf_eq : faceOf σ (dStar.1.1, dStar.2) = fb.1 := by
              rw [hit]; unfold faceOf
              rw [(orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).2 (sameOrb_symm ⟨k, rfl⟩)]
              exact hfb
            rw [hdStar_f] at hf_eq
            obtain ⟨f₀, _, hCeq⟩ := Finset.mem_image.1 hC
            have hfb_mem : fb.1 ∈ compOf f₀ := hCeq.symm ▸ fb.2
            exact (Finset.mem_erase.1 (Finset.mem_filter.1 hfb_mem).1).1 hf_eq.symm
        | some fa =>
          cases b with
          | none =>
            exfalso
            have hsame : SameOrb (σC * edgeAlpha ι) (Classical.choose (hf_dart fa.1 fa.2)) dStar :=
              Quotient.exact hab
            obtain ⟨k, hk⟩ := hsame
            have hfa := Classical.choose_spec (hf_dart fa.1 fa.2)
            have hit := hface_iter k (Classical.choose (hf_dart fa.1 fa.2)) (hfa.symm ▸ fa.2)
            rw [hk] at hit
            have hf_eq : faceOf σ (dStar.1.1, dStar.2) = fa.1 := by
              rw [hit]; unfold faceOf
              rw [(orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).2 (sameOrb_symm ⟨k, rfl⟩)]
              exact hfa
            rw [hdStar_f] at hf_eq
            obtain ⟨f₀, _, hCeq⟩ := Finset.mem_image.1 hC
            have hfa_mem : fa.1 ∈ compOf f₀ := hCeq.symm ▸ fa.2
            exact (Finset.mem_erase.1 (Finset.mem_filter.1 hfa_mem).1).1 hf_eq.symm
          | some fb =>
            congr 1; apply Subtype.ext
            have hsame : SameOrb (σC * edgeAlpha ι)
                (Classical.choose (hf_dart fa.1 fa.2)) (Classical.choose (hf_dart fb.1 fb.2)) :=
              Quotient.exact hab
            obtain ⟨k, hk⟩ := hsame
            have hfa := Classical.choose_spec (hf_dart fa.1 fa.2)
            have hfb := Classical.choose_spec (hf_dart fb.1 fb.2)
            have hit := hface_iter k (Classical.choose (hf_dart fa.1 fa.2)) (hfa.symm ▸ fa.2)
            rw [hk] at hit
            have h1 : faceOf σ ((Classical.choose (hf_dart fb.1 fb.2)).1.1,
                (Classical.choose (hf_dart fb.1 fb.2)).2) = fa.1 := by
              rw [hit]; unfold faceOf
              rw [(orbitLabel_eq_iff_sameOrb (facePerm σ) _ _).2 (sameOrb_symm ⟨k, rfl⟩)]
              exact hfa
            exact h1.symm.trans hfb
      haveI : Finite (Quotient (sameOrbSetoid (σC * edgeAlpha ι))) := Quotient.finite _
      have hle := Nat.card_le_card_of_injective injF hinj
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe] at hle
      exact hle
    have hcard_ι : Fintype.card ι = (edgeSet C).card := Fintype.card_coe (edgeSet C)
    rw [hV_eq, hcard_ι] at heul
    omega
  -- Sum heuler_C over all C ∈ comps and apply pigeonhole to find a cut vertex v₀ of σ!
  have hsum_euler :
      ∑ C ∈ comps, ((V_of C).card + (C.card + 1)) ≤ ∑ C ∈ comps, ((edgeSet C).card + 2) :=
    Finset.sum_le_sum fun C hC => heuler_C C hC
  -- Sum of |edgeSet C| = E
  have hsum_E : ∑ C ∈ comps, (edgeSet C).card = E := by
    have hdisj : (comps : Set (Finset ℕ)).PairwiseDisjoint edgeSet := by
      intro C₁ h1 C₂ h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      exact hne ((hedge_unique e).unique ⟨h1, he1⟩ ⟨h2, he2⟩)
    rw [← Finset.card_biUnion hdisj]
    have hunion : comps.biUnion edgeSet = Finset.univ := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨C, ⟨hC, heC⟩, _⟩ := hedge_unique e
      exact ⟨C, hC, heC⟩
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  -- Sum of |C| = numFaces σ - 1
  have hsum_F : ∑ C ∈ comps, C.card + 1 = numFaces σ := by
    have hdisj : (comps : Set (Finset ℕ)).PairwiseDisjoint id := fun C₁ h1 C₂ h2 hne =>
      hcomp_disj C₁ h1 C₂ h2 hne
    change (∑ C ∈ comps, (id C).card) + 1 = numFaces σ
    rw [← Finset.card_biUnion hdisj]
    have hunion : comps.biUnion id = F_rem := by
      ext f; simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨C, hC, hfC⟩
        obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.1 hC
        exact (Finset.mem_filter.1 hfC).1
      · intro hf
        exact ⟨compOf f, Finset.mem_image_of_mem compOf hf, hcomp_self f hf⟩
    rw [hunion]
    have hnodup_F : (vertexIds (dualPerm σ)).Nodup := by
      unfold vertexIds
      exact ((allDarts_nodup E).filter _).map dartCode_injective
    have hf_all_card : F_all.card = numFaces σ := by
      change (vertexIds (dualPerm σ)).toFinset.card = (vertexIds (dualPerm σ)).length
      exact List.toFinset_card_of_nodup hnodup_F
    have hfs_in : fStar ∈ F_all := List.mem_toFinset.2 hfStar_mem
    have hcard_rem : F_rem.card + 1 = F_all.card := Finset.card_erase_add_one hfs_in
    omega
  -- Define m(v) = #{C ∈ comps | v ∈ V_of C}, S = {v ∈ V_all | 2 ≤ m(v)}
  let mult (v : ℕ) : ℕ := (comps.filter fun C => v ∈ V_of C).card
  let S : Finset ℕ := V_all.filter fun v => 2 ≤ mult v
  -- Every v ∈ V_all has mult v ≥ 1
  have hmult_pos : ∀ v ∈ V_all, 1 ≤ mult v := by
    intro v hv
    obtain ⟨d, hd⟩ := (mem_vertexIds_iff σ v).1 (List.mem_toFinset.1 hv)
    obtain ⟨C, ⟨hC, hdC⟩, _⟩ := hedge_unique d.1
    have hvC : v ∈ V_of C := by
      refine Finset.mem_filter.2 ⟨hv, ⟨d.1, hdC, ?_⟩⟩
      rcases d with ⟨e, b⟩; cases b <;> [exact Or.inl hd; exact Or.inr hd]
    exact Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, hvC⟩⟩
  -- Double counting: ∑ C ∈ comps, |V_of C| = ∑ v ∈ V_all, mult v
  have hsum_V : ∑ C ∈ comps, (V_of C).card = ∑ v ∈ V_all, mult v := by
    have h1 : ∀ C ∈ comps, (V_of C).card = ∑ v ∈ V_all, if v ∈ V_of C then 1 else 0 := by
      intro C _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.1 h).1, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [mult, Finset.sum_boole]
  -- V_all.card = numVertices σ
  have hV_all_card : V_all.card = numVertices σ := by
    have hnodup_V : (vertexIds σ).Nodup := by
      unfold vertexIds
      exact ((allDarts_nodup E).filter _).map dartCode_injective
    exact List.toFinset_card_of_nodup hnodup_V
  -- ∑ v ∈ V_all, mult v = numVertices σ + ∑ v ∈ S, (mult v - 1)
  have hsum_V_split : ∑ v ∈ V_all, mult v = numVertices σ + ∑ v ∈ S, (mult v - 1) := by
    have hsplit : ∑ v ∈ V_all, mult v =
        ∑ v ∈ V_all, 1 + ∑ v ∈ V_all, (mult v - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hmult_pos v hv; omega
    rw [hsplit, Finset.sum_const, smul_eq_mul, mul_one, hV_all_card]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvS => ?_
    have h1 := hmult_pos v hv
    simp only [S, Finset.mem_filter, hv, true_and, not_le] at hvS
    omega
  -- Therefore ∑ v ∈ S, (mult v - 1) ≤ comps.card - 1, and S.card ≤ ∑ v ∈ S, (mult v - 1)
  have hS_excess : ∑ v ∈ S, (mult v - 1) + 1 ≤ comps.card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      hsum_E, hsum_V, hsum_V_split] at hsum_euler
    omega
  have hS_card_le : S.card ≤ ∑ v ∈ S, (mult v - 1) := by
    calc S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, (mult v - 1) := Finset.sum_le_sum fun v hv => by
          have := (Finset.mem_filter.1 hv).2; omega
  -- Double counting on S: ∑ C ∈ comps, |(V_of C) ∩ S| = ∑ v ∈ S, mult v ≤ 2 * comps.card - 2
  have hsum_inter : ∑ C ∈ comps, (V_of C ∩ S).card = ∑ v ∈ S, mult v := by
    have h1 : ∀ C ∈ comps, (V_of C ∩ S).card = ∑ v ∈ S, if v ∈ V_of C then 1 else 0 := by
      intro C _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [mult, Finset.sum_boole]
  have hsum_S_lt : ∑ C ∈ comps, (V_of C ∩ S).card < 2 * comps.card := by
    rw [hsum_inter]
    have hsplit : ∑ v ∈ S, mult v = S.card + ∑ v ∈ S, (mult v - 1) := by
      have : ∑ v ∈ S, mult v = ∑ v ∈ S, 1 + ∑ v ∈ S, (mult v - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have := (Finset.mem_filter.1 hv).2; omega
      simpa using this
    omega
  -- By pigeonhole, some C₀ ∈ comps has |(V_of C₀) ∩ S| ≤ 1!
  have hex_C0 : ∃ C₀ ∈ comps, (V_of C₀ ∩ S).card ≤ 1 := by
    by_contra hall
    push_neg at hall
    have hge : 2 * comps.card ≤ ∑ C ∈ comps, (V_of C ∩ S).card := by
      calc 2 * comps.card = ∑ _C ∈ comps, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ comps, (V_of C ∩ S).card := Finset.sum_le_sum fun C hC => hall C hC
    omega
  obtain ⟨C₀, hC₀_mem, hC₀_le1⟩ := hex_C0
  -- Also |(V_of C₀) ∩ S| ≥ 1 because σ is connected and there is another component C₁ ≠ C₀!
  have hex_C1 : ∃ C₁ ∈ comps, C₁ ≠ C₀ := by
    by_contra hno
    push_neg at hno
    have hsub : comps ⊆ {C₀} := fun C hC => Finset.mem_singleton.2 (hno C hC)
    have := Finset.card_le_card hsub; simp at this; omega
  obtain ⟨C₁, hC₁_mem, hC₁_ne⟩ := hex_C1
  obtain ⟨e₀, he₀, _⟩ := hedge_fStar C₀ hC₀_mem
  obtain ⟨e₁, he₁, _⟩ := hedge_fStar C₁ hC₁_mem
  -- Pick a vertex v₀ ∈ V_of C₀ ∩ S (or any vertex of V_of C₀ if empty, giving even easier disconnect!)
  -- First note: |V_of C₀| ≥ 2 (the two endpoints of e₀ are distinct by isLoopless σ)
  have hu0_ne : vertexOf σ (e₀, false) ≠ vertexOf σ (e₀, true) := fun heq =>
    hloop e₀ ((orbitLabel_eq_iff_sameOrb σ _ _).1 heq)
  have hv0_in_C0 : vertexOf σ (e₀, false) ∈ V_of C₀ :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ⟨e₀, he₀, Or.inl rfl⟩⟩
  have hv1_in_C0 : vertexOf σ (e₀, true) ∈ V_of C₀ :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ⟨e₀, he₀, Or.inr rfl⟩⟩
  -- Pick v₀ ∈ V_of C₀ such that V_of C₀ ∩ S ⊆ {v₀}!
  have hex_v0 : ∃ v₀ ∈ V_of C₀, ∀ v ∈ V_of C₀ ∩ S, v = v₀ := by
    by_cases hemp : (V_of C₀ ∩ S).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hemp
      have hcard1 : (V_of C₀ ∩ S).card = 1 := by
        have := Finset.card_pos.2 ⟨v₀, hv₀⟩; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard1
      have hv0_eq : v₀ = w := by rw [hw] at hv₀; exact Finset.mem_singleton.1 hv₀
      subst hv0_eq
      exact ⟨v₀, (Finset.mem_inter.1 hv₀).1, fun v hv => by rw [hw] at hv; exact Finset.mem_singleton.1 hv⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨vertexOf σ (e₀, false), hv0_in_C0, fun v hv => by rw [hemp] at hv; exact absurd hv (Finset.notMem_empty v)⟩
  obtain ⟨v₀, hv₀_C0, hv₀_uniq⟩ := hex_v0
  -- Pick a vertex a ∈ V_of C₀ with a ≠ v₀
  have hex_a : ∃ a ∈ V_of C₀, a ≠ v₀ := by
    by_cases h0 : vertexOf σ (e₀, false) = v₀
    · exact ⟨vertexOf σ (e₀, true), hv1_in_C0, fun h1 => hu0_ne (h0.trans h1.symm)⟩
    · exact ⟨vertexOf σ (e₀, false), hv0_in_C0, h0⟩
  obtain ⟨a, ha_C0, ha_ne⟩ := hex_a
  -- Pick a vertex b ∈ V_of C₁ with b ≠ v₀ (so b ∉ V_of C₀!)
  have hu1_ne : vertexOf σ (e₁, false) ≠ vertexOf σ (e₁, true) := fun heq =>
    hloop e₁ ((orbitLabel_eq_iff_sameOrb σ _ _).1 heq)
  have hex_b : ∃ b ∈ V_of C₁, b ≠ v₀ := by
    have hb0 : vertexOf σ (e₁, false) ∈ V_of C₁ :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ⟨e₁, he₁, Or.inl rfl⟩⟩
    have hb1 : vertexOf σ (e₁, true) ∈ V_of C₁ :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 (vertexOf_mem_vertexIds σ _), ⟨e₁, he₁, Or.inr rfl⟩⟩
    by_cases h0 : vertexOf σ (e₁, false) = v₀
    · exact ⟨vertexOf σ (e₁, true), hb1, fun h1 => hu1_ne (h0.trans h1.symm)⟩
    · exact ⟨vertexOf σ (e₁, false), hb0, h0⟩
  obtain ⟨b, hb_C1, hb_ne⟩ := hex_b
  have hb_not_C0 : b ∉ V_of C₀ := by
    intro hb0
    have hmult_b : 2 ≤ mult b := by
      have hsub : ({C₀, C₁} : Finset (Finset ℕ)) ⊆ comps.filter (fun C => b ∈ V_of C) := by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hC₀_mem, hb0⟩
        · exact Finset.mem_filter.2 ⟨hC₁_mem, hb_C1⟩
      have h2 : ({C₀, C₁} : Finset (Finset ℕ)).card = 2 := Finset.card_pair hC₁_ne.symm
      exact h2 ▸ Finset.card_le_card hsub
    have hbS : b ∈ S := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb0).1, hmult_b⟩
    exact hb_ne (hv₀_uniq b (Finset.mem_inter.2 ⟨hb0, hbS⟩))
  -- Now by hasNoCutVertex σ at v₀, there is a path from a to b avoiding v₀!
  have hpath_ab := hncv v₀ (List.mem_toFinset.1 (Finset.mem_filter.1 hv₀_C0).1)
    a (List.mem_toFinset.1 (Finset.mem_filter.1 ha_C0).1)
    b (List.mem_toFinset.1 (Finset.mem_filter.1 hb_C1).1) ha_ne hb_ne
  -- Yet EVERY step avoiding v₀ stays inside V_of C₀!
  have hstay : ∀ x, Relation.ReflTransGen
      (VertexAdj σ (fun e => vertexOf σ (e, false) != v₀ && vertexOf σ (e, true) != v₀)) a x →
      x ∈ V_of C₀ := by
    intro x hx
    induction hx with
    | refl => exact ha_C0
    | @tail u w _ hstep ih =>
      rcases hstep with ⟨e, hok, hdir⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      have hu_ne : u ≠ v₀ := by
        rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [rw [← h1]; rw [← h1]] <;> [exact hok.1; exact hok.2]
      obtain ⟨C', ⟨hC'_mem, heC'⟩, _⟩ := hedge_unique e
      have hu_C' : u ∈ V_of C' := by
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ih).1, ⟨e, heC', ?_⟩⟩
        rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
      have hC'_eq : C' = C₀ := by
        by_contra hne
        have hmult_u : 2 ≤ mult u := by
          have hsub : ({C₀, C'} : Finset (Finset ℕ)) ⊆ comps.filter (fun C => u ∈ V_of C) := by
            intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
            rcases hC with rfl | rfl
            · exact Finset.mem_filter.2 ⟨hC₀_mem, ih⟩
            · exact Finset.mem_filter.2 ⟨hC'_mem, hu_C'⟩
          have h2 : ({C₀, C'} : Finset (Finset ℕ)).card = 2 := Finset.card_pair (Ne.symm hne)
          exact h2 ▸ Finset.card_le_card hsub
        have huS : u ∈ S := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ih).1, hmult_u⟩
        exact hu_ne (hv₀_uniq u (Finset.mem_inter.2 ⟨ih, huS⟩))
      subst hC'_eq
      refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, ⟨e, heC', ?_⟩⟩
      · rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2] <;> exact vertexOf_mem_vertexIds _ _
      · rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]
  exact hb_not_C0 (hstay b hpath_ab)

/-- **Duality preserves `PlanarNonsep`** for all `E ≥ 2`. -/
theorem dualPerm_preserves_planarNonsep {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart E)}
    (h : PlanarNonsep σ) : PlanarNonsep (dualPerm σ) := by
  obtain ⟨hconn, heuler, _, _⟩ := planarNonsep_parts h
  refine planarNonsep_of_parts ?_ ?_ (isLoopless_dualPerm hE h) (hasNoCutVertex_dualPerm hE h)
  · rw [isDartConnected_dualPerm (by omega)]; exact hconn
  · rw [numVertices_dualPerm, numFaces_dualPerm]; omega

/-! ### 4. Deletion of last edge (`delLast`), contraction dichotomy, and `insEdgePerm` reconstruction -/

/-- Equivalence `{e' : Fin (E + 1) // e' ≠ Fin.last E} ≃ Fin E`. -/
def delLastEdgeEquiv (E : ℕ) : {e' : Fin (E + 1) // e' ≠ Fin.last E} ≃ Fin E where
  toFun e := ⟨e.1.val, by
    have hlt := e.1.isLt
    have hne : e.1.val ≠ E := fun h => e.2 (Fin.ext h)
    omega⟩
  invFun e := ⟨e.castSucc, Fin.castSucc_ne_last e⟩
  left_inv e := by rcases e with ⟨⟨v, hv⟩, hne⟩; rfl
  right_inv e := by rcases e with ⟨v, hv⟩; rfl

/-- Equivalence `{d : Dart (E + 1) // d.1 ≠ Fin.last E} ≃ Dart E`. -/
def delLastDartEquiv (E : ℕ) : {d : Dart (E + 1) // d.1 ≠ Fin.last E} ≃ Dart E where
  toFun d := (delLastEdgeEquiv E ⟨d.1.1, d.2⟩, d.1.2)
  invFun d := ⟨castDart d, Fin.castSucc_ne_last d.1⟩
  left_inv d := by rcases d with ⟨⟨⟨v, hv⟩, b⟩, hne⟩; rfl
  right_inv d := by rcases d with ⟨⟨v, hv⟩, b⟩; rfl

/-- Delete the last edge `Fin.last E` from `σ : Equiv.Perm (Dart (E + 1))`. -/
noncomputable def delLast {E : ℕ} (σ : Equiv.Perm (Dart (E + 1))) : Equiv.Perm (Dart E) :=
  (delLastDartEquiv E).permCongr (inducePerm σ (fun d => d.1 ≠ Fin.last E))

theorem delLast_eq_delEdgePerm {E : ℕ} (σ : Equiv.Perm (Dart (E + 1))) :
    delLast σ =
      ((delLastEdgeEquiv E).prodCongr (Equiv.refl Bool)).permCongr (delEdgePerm σ (Fin.last E)) := by
  refine Equiv.ext fun d => ?_
  rcases d with ⟨⟨v, hv⟩, b⟩
  rfl

theorem sameOrb_delLast_iff {E : ℕ} (σ : Equiv.Perm (Dart (E + 1))) (x y : Dart E) :
    SameOrb (delLast σ) x y ↔ SameOrb σ (castDart x) (castDart y) := by
  have hiter : ∀ k (z : {d : Dart (E + 1) // d.1 ≠ Fin.last E}),
      (delLast σ)^[k] (delLastDartEquiv E z) =
        delLastDartEquiv E ((inducePerm σ (fun d => d.1 ≠ Fin.last E))^[k] z) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [delLast, Equiv.permCongr_apply]
  have hx : delLastDartEquiv E ⟨castDart x, Fin.castSucc_ne_last x.1⟩ = x := rfl
  have hy : delLastDartEquiv E ⟨castDart y, Fin.castSucc_ne_last y.1⟩ = y := rfl
  rw [← sameOrb_inducePerm_iff σ (fun d => d.1 ≠ Fin.last E)
    ⟨castDart x, Fin.castSucc_ne_last x.1⟩ ⟨castDart y, Fin.castSucc_ne_last y.1⟩]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply (delLastDartEquiv E).injective
    rw [← hiter, hx, hk, hy]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 := hiter k ⟨castDart x, Fin.castSucc_ne_last x.1⟩
    rw [hx, hk, hy] at h1; exact h1

theorem delLast_basic {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart (E + 1))}
    (h : PlanarNonsep σ) :
    isDartConnected (delLast σ) = true ∧
    isLoopless (delLast σ) = true ∧
    numVertices (delLast σ) + numFaces (delLast σ) = E + 2 ∧
    ∃ (a b : Dart E),
      castDart a = σ (lastDart0 E) ∧
      castDart b = σ (lastDart1 E) ∧
      a ≠ b ∧
      SameOrb (facePerm (delLast σ)) a b ∧
      insEdgePerm (delLast σ) a b = σ := by
  obtain ⟨_, heuler, hloop, _⟩ := planarNonsep_parts h
  have hloop_d := isLoopless_dualPerm (by omega) h
  rw [isLoopless_iff] at hloop hloop_d
  set d₀ := lastDart0 E
  set d₁ := lastDart1 E
  set eEq := (delLastEdgeEquiv E).prodCongr (Equiv.refl Bool)
  -- Connectedness from delEdgePerm_connected transported along eEq
  have hconn_del : isDartConnected (delLast σ) = true := by
    rw [isDartConnected_iff (by omega)]
    intro x y
    have hp := delEdgePerm_connected (by omega) h (Fin.last E) (eEq.symm x) (eEq.symm y)
    have hstep_map : ∀ u v,
        Relation.ReflTransGen
          (fun a b => delEdgePerm σ (Fin.last E) a = b ∨ (a.1, !a.2) = b) u v →
        Relation.ReflTransGen
          (fun a b => delLast σ a = b ∨ oppositeDart a = b) (eEq u) (eEq v) := by
      intro u v hrel
      induction hrel with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        rcases hstep with rfl | rfl
        · refine .tail ih (Or.inl ?_)
          rw [delLast_eq_delEdgePerm]
          change eEq (delEdgePerm σ (Fin.last E) (eEq.symm (eEq a))) =
            eEq (delEdgePerm σ (Fin.last E) a)
          rw [Equiv.symm_apply_apply]
        · refine .tail ih (Or.inr ?_)
          rcases a with ⟨⟨e', he'⟩, b'⟩; rfl
    simpa using hstep_map (eEq.symm x) (eEq.symm y) hp
  -- Looplessness from sameOrb_delLast_iff
  have hloop_del : isLoopless (delLast σ) = true := by
    rw [isLoopless_iff]
    intro e hsame
    rw [sameOrb_delLast_iff] at hsame
    exact hloop e.castSucc hsame
  -- Euler count from delEdgePerm_counts + ¬ SameOrb (facePerm σ) d₀ d₁
  have hface_eq : facePerm (delLast σ) =
      (delLastDartEquiv E).permCongr
        (inducePerm (facePerm σ * Equiv.swap d₀ d₁) (fun d => d.1 ≠ Fin.last E)) := by
    have h1 := delEdgePerm_face_eq (by omega) h (Fin.last E)
    have hl : facePerm (delLast σ) =
        eEq.permCongr (delEdgePerm σ (Fin.last E) * edgeAlpha {e' : Fin (E + 1) // e' ≠ Fin.last E}) := by
      refine Equiv.ext fun ⟨e, b⟩ => ?_
      change delLast σ (oppositeDart (e, b)) =
        eEq (delEdgePerm σ (Fin.last E) (edgeAlpha _ (eEq.symm (e, b))))
      rw [delLast_eq_delEdgePerm]
      rfl
    rw [hl, h1]
    refine Equiv.ext fun ⟨⟨v, hv⟩, b⟩ => ?_; rfl
  have heuler_del : numVertices (delLast σ) + numFaces (delLast σ) = E + 2 := by
    obtain ⟨hV, hF⟩ := delEdgePerm_counts (by omega) h (Fin.last E)
    have hV' : numVertices (delLast σ) = numVertices σ := by
      rw [numVertices_eq_cycleCount, delLast_eq_delEdgePerm, cycleCount_congr_equiv, hV]
    have hF' : numFaces (delLast σ) = cycleCount (facePerm σ * Equiv.swap d₀ d₁) := by
      rw [numFaces_eq_cycleCount]
      have hl : facePerm (delLast σ) =
          eEq.permCongr (delEdgePerm σ (Fin.last E) * edgeAlpha {e' : Fin (E + 1) // e' ≠ Fin.last E}) := by
        refine Equiv.ext fun ⟨e, b⟩ => ?_
        change delLast σ (oppositeDart (e, b)) =
          eEq (delEdgePerm σ (Fin.last E) (edgeAlpha _ (eEq.symm (e, b))))
        rw [delLast_eq_delEdgePerm]
        rfl
      rw [hl, cycleCount_congr_equiv, hF]; rfl
    have hmerge : cycleCount (facePerm σ * Equiv.swap d₀ d₁) + 1 = numFaces σ := by
      rw [numFaces_eq_cycleCount]
      exact cycleCount_mul_swap_of_not_sameOrb (facePerm σ) (hloop_d (Fin.last E))
    omega
  -- Extract a, b : Dart E with castDart a = σ d₀ and castDart b = σ d₁
  have hsd0_ne : (σ d₀).1 ≠ Fin.last E := by
    intro heq
    have hne := planarNonsep_ne_self (by omega) h d₀
    rcases hval : σ d₀ with ⟨e', b'⟩
    rw [hval] at heq; dsimp only at heq; subst heq
    cases b'
    · exact hne hval
    · exact hloop (Fin.last E) ⟨1, hval⟩
  have hsd1_ne : (σ d₁).1 ≠ Fin.last E := by
    intro heq
    have hne := planarNonsep_ne_self (by omega) h d₁
    rcases hval : σ d₁ with ⟨e', b'⟩
    rw [hval] at heq; dsimp only at heq; subst heq
    cases b'
    · exact hloop (Fin.last E) (sameOrb_symm ⟨1, hval⟩)
    · exact hne hval
  let a : Dart E := delLastDartEquiv E ⟨σ d₀, hsd0_ne⟩
  let b : Dart E := delLastDartEquiv E ⟨σ d₁, hsd1_ne⟩
  have ha_eq : castDart a = σ d₀ := by
    rcases hval : σ d₀ with ⟨⟨v, hv⟩, bd⟩
    have hne : v ≠ E := fun heq => hsd0_ne (by rw [hval]; exact Fin.ext heq)
    simp [a, delLastDartEquiv, delLastEdgeEquiv, castDart, hval]
  have hb_eq : castDart b = σ d₁ := by
    rcases hval : σ d₁ with ⟨⟨v, hv⟩, bd⟩
    have hne : v ≠ E := fun heq => hsd1_ne (by rw [hval]; exact Fin.ext heq)
    simp [b, delLastDartEquiv, delLastEdgeEquiv, castDart, hval]
  have hab : a ≠ b := fun heq =>
    lastDart0_ne_lastDart1 E (σ.injective (ha_eq.symm.trans ((congrArg castDart heq).trans hb_eq)))
  -- SameOrb (facePerm (delLast σ)) a b from SameOrb (facePerm σ * swap d₀ d₁) d₀ d₁
  have hsame_face : SameOrb (facePerm (delLast σ)) a b := by
    set ψ := facePerm σ * Equiv.swap d₀ d₁
    have hψ_ab : SameOrb ψ d₀ d₁ := (sameOrb_mul_swap_of_not_sameOrb (facePerm σ) (hloop_d (Fin.last E))).1
    have hψ0 : ψ d₀ = σ d₀ := by
      change σ (oppositeDart (Equiv.swap d₀ d₁ d₀)) = σ d₀; rw [Equiv.swap_apply_left]; rfl
    have hψ1 : ψ d₁ = σ d₁ := by
      change σ (oppositeDart (Equiv.swap d₀ d₁ d₁)) = σ d₁; rw [Equiv.swap_apply_right]; rfl
    have hψ_sd : SameOrb ψ (σ d₀) (σ d₁) :=
      sameOrb_trans (sameOrb_symm (hψ0 ▸ sameOrb_apply_right ψ d₀))
        (sameOrb_trans hψ_ab (hψ1 ▸ sameOrb_apply_right ψ d₁))
    have hind : SameOrb (inducePerm ψ (fun d => d.1 ≠ Fin.last E))
        ⟨σ d₀, hsd0_ne⟩ ⟨σ d₁, hsd1_ne⟩ :=
      (sameOrb_inducePerm_iff ψ (fun d => d.1 ≠ Fin.last E) _ _).2 hψ_sd
    obtain ⟨k, hk⟩ := hind
    have hiter : ∀ m (z : {d : Dart (E + 1) // d.1 ≠ Fin.last E}),
        (facePerm (delLast σ))^[m] (delLastDartEquiv E z) =
          delLastDartEquiv E ((inducePerm ψ (fun d => d.1 ≠ Fin.last E))^[m] z) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hface_eq]
        simp [Equiv.permCongr_apply]
    exact ⟨k, (hiter k ⟨σ d₀, hsd0_ne⟩).trans (congrArg (delLastDartEquiv E) hk)⟩
  -- Reconstruction: insEdgePerm (delLast σ) a b = σ!
  have hrec : insEdgePerm (delLast σ) a b = σ := by
    have ha0 : castDart a ≠ d₀ := castDart_ne_lastDart0 a
    have ha1 : castDart a ≠ d₁ := castDart_ne_lastDart1 a
    have hb0 : castDart b ≠ d₀ := castDart_ne_lastDart0 b
    have hb1 : castDart b ≠ d₁ := castDart_ne_lastDart1 b
    have hab' : castDart a ≠ castDart b := fun h => hab (castDart_injective h)
    have h01 : d₀ ≠ d₁ := lastDart0_ne_lastDart1 E
    refine Equiv.ext fun d => ?_
    unfold insEdgePerm
    rcases dart_succ_cases d with ⟨d', rfl⟩ | rfl | rfl
    · simp only [Equiv.Perm.mul_apply, liftPerm_castDart]
      have hd'_s : (castDart d').1 ≠ Fin.last E := Fin.castSucc_ne_last d'.1
      have hdel_val : castDart (delLast σ d') =
          (inducePerm σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩).1 := by
        have h1 : delLast σ d' =
            delLastDartEquiv E (inducePerm σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩) := by
          simp [delLast, Equiv.permCongr_apply, delLastDartEquiv]
        rw [h1]
        rcases inducePerm σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ with ⟨⟨⟨v, hv⟩, bd⟩, hne⟩
        simp [delLastDartEquiv, delLastEdgeEquiv, castDart]
      rw [hdel_val]
      by_cases hσ_s : (σ (castDart d')).1 ≠ Fin.last E
      · rw [inducePerm_eq_of_mem σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ hσ_s]
        have hne0 : σ (castDart d') ≠ d₀ := fun h => hσ_s (congrArg Prod.fst h)
        have hne1 : σ (castDart d') ≠ d₁ := fun h => hσ_s (congrArg Prod.fst h)
        have hnea : σ (castDart d') ≠ castDart a := fun h =>
          hd'_s (congrArg Prod.fst (σ.injective (h.trans ha_eq)))
        have hneb : σ (castDart d') ≠ castDart b := fun h =>
          hd'_s (congrArg Prod.fst (σ.injective (h.trans hb_eq)))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hneb, Equiv.swap_apply_of_ne_of_ne hne0 hnea]
      · have hcase : σ (castDart d') = d₀ ∨ σ (castDart d') = d₁ := by
          have heq : (σ (castDart d')).1 = Fin.last E := by by_contra hne; exact hσ_s hne
          rcases hval : σ (castDart d') with ⟨e', b'⟩
          rw [hval] at heq; dsimp only at heq; subst heq
          cases b' <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcase with h0 | h1
        · have hk2 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ = 2 := by
            have hpos := firstReturn_pos σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩
            have hne1 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ ≠ 1 := by
              intro h1e
              have hm := firstReturn_mem σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩
              rw [h1e, Function.iterate_one] at hm; exact hσ_s hm
            have hle2 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ ≤ 2 := by
              by_contra hgt
              exact firstReturn_min σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ (j := 2)
                (by omega) (by omega)
                (show (σ (σ (castDart d'))).1 ≠ Fin.last E by rw [h0]; exact hsd0_ne)
            omega
          rw [inducePerm_apply_val, hk2]
          change (Equiv.swap d₀ (castDart a)) ((Equiv.swap d₁ (castDart b)) (σ (σ (castDart d')))) = _
          rw [h0, ← ha_eq, Equiv.swap_apply_of_ne_of_ne ha1 hab', Equiv.swap_apply_right]
        · have hk2 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ = 2 := by
            have hpos := firstReturn_pos σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩
            have hne1 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ ≠ 1 := by
              intro h1e
              have hm := firstReturn_mem σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩
              rw [h1e, Function.iterate_one] at hm; exact hσ_s hm
            have hle2 : firstReturn σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ ≤ 2 := by
              by_contra hgt
              exact firstReturn_min σ (fun x => x.1 ≠ Fin.last E) ⟨castDart d', hd'_s⟩ (j := 2)
                (by omega) (by omega)
                (show (σ (σ (castDart d'))).1 ≠ Fin.last E by rw [h1]; exact hsd1_ne)
            omega
          rw [inducePerm_apply_val, hk2]
          change (Equiv.swap d₀ (castDart a)) ((Equiv.swap d₁ (castDart b)) (σ (σ (castDart d')))) = _
          rw [h1, ← hb_eq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm ha1.symm]
    · simp only [Equiv.Perm.mul_apply, liftPerm_lastDart0]
      rw [Equiv.swap_apply_of_ne_of_ne h01 hb0.symm, Equiv.swap_apply_left, ha_eq]
    · simp only [Equiv.Perm.mul_apply, liftPerm_lastDart1]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hab'.symm, hb_eq]
  exact ⟨hconn_del, hloop_del, heuler_del, a, b, ha_eq, hb_eq, hab, hsame_face, hrec⟩

/-- **Deletion–Contraction Dichotomy**: for `2 ≤ E` and `PlanarNonsep σ` on `E + 1` edges,
either `delLast σ` or `delLast (dualPerm σ)` is `PlanarNonsep`. -/
theorem del_or_dual_del_planarNonsep {E : ℕ} (hE : 2 ≤ E) {σ : Equiv.Perm (Dart (E + 1))}
    (h : PlanarNonsep σ) :
    PlanarNonsep (delLast σ) ∨ PlanarNonsep (delLast (dualPerm σ)) := by
  classical
  obtain ⟨hconn_del, hloop_del, heuler_del, _⟩ := delLast_basic hE h
  by_cases hncv_del : hasNoCutVertex (delLast σ) = true
  · exact Or.inl (planarNonsep_of_parts hconn_del heuler_del hloop_del hncv_del)
  · right
    -- Strategy: prove PlanarNonsep (dualPerm (delLast (dualPerm σ))), then apply duality!
    set σd := dualPerm σ
    have hσd : PlanarNonsep σd := dualPerm_preserves_planarNonsep (by omega) h
    obtain ⟨hconn_dd, _, heuler_dd, _⟩ := delLast_basic hE hσd
    set con := dualPerm (delLast σd)
    have hcon_conn : isDartConnected con = true := by
      rw [isDartConnected_dualPerm (by omega)]; exact hconn_dd
    have hcon_euler : numVertices con + numFaces con = E + 2 := by
      rw [numVertices_dualPerm, numFaces_dualPerm]; omega
    -- Extract the cut vertex w of delLast σ separating some x, y!
    rw [hasNoCutVertex_iff] at hncv_del
    push_neg at hncv_del
    obtain ⟨w, hw_mem, x, hx_mem, y, hy_mem, hxw, hyw, hxy_no⟩ := hncv_del
    -- Lift vertices of delLast σ to vertices of σ via SameOrb (delLast σ) ↔ SameOrb σ ∘ castDart!
    obtain ⟨_, _, hloop, hncv⟩ := planarNonsep_parts h
    rw [isLoopless_iff] at hloop
    rw [hasNoCutVertex_iff] at hncv
    set d₀ := lastDart0 E
    set d₁ := lastDart1 E
    set u₀ := vertexOf σ d₀
    set v₀ := vertexOf σ d₁
    have huv : u₀ ≠ v₀ := fun heq => hloop (Fin.last E) ((orbitLabel_eq_iff_sameOrb σ _ _).1 heq)
    -- Map any vertex id z of delLast σ to its σ-vertex id `liftV z`
    have hlift_dart : ∀ z ∈ vertexIds (delLast σ), ∃ d : Dart E, vertexOf (delLast σ) d = z :=
      fun z hz => (mem_vertexIds_iff (delLast σ) z).1 hz
    obtain ⟨dw, hdw⟩ := hlift_dart w hw_mem
    obtain ⟨dx, hdx⟩ := hlift_dart x hx_mem
    obtain ⟨dy, hdy⟩ := hlift_dart y hy_mem
    set W := vertexOf σ (castDart dw)
    -- Helper: two darts of Dart E have same delLast-vertex iff their castDarts have same σ-vertex
    have hsame_v : ∀ a b : Dart E,
        vertexOf (delLast σ) a = vertexOf (delLast σ) b ↔
        vertexOf σ (castDart a) = vertexOf σ (castDart b) := by
      intro a b
      unfold vertexOf
      rw [orbitLabel_eq_iff_sameOrb, orbitLabel_eq_iff_sameOrb, sameOrb_delLast_iff]
    -- Helper: any vertex path in σ avoiding W and avoiding Fin.last E projects to a delLast path avoiding w!
    have hproj_path : ∀ a b : Dart E,
        Relation.ReflTransGen
          (VertexAdj σ (fun e =>
            decide (e ≠ Fin.last E) &&
            (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
          (vertexOf σ (castDart a)) (vertexOf σ (castDart b)) →
        Relation.ReflTransGen
          (VertexAdj (delLast σ)
            (fun e => vertexOf (delLast σ) (e, false) != w && vertexOf (delLast σ) (e, true) != w))
          (vertexOf (delLast σ) a) (vertexOf (delLast σ) b) := by
      intro a b hp
      suffices ∀ V, Relation.ReflTransGen
          (VertexAdj σ (fun e =>
            decide (e ≠ Fin.last E) &&
            (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
          (vertexOf σ (castDart a)) V →
          ∀ c : Dart E, vertexOf σ (castDart c) = V →
            Relation.ReflTransGen
              (VertexAdj (delLast σ)
                (fun e => vertexOf (delLast σ) (e, false) != w && vertexOf (delLast σ) (e, true) != w))
              (vertexOf (delLast σ) a) (vertexOf (delLast σ) c) from
        this _ hp b rfl
      intro V hV
      induction hV with
      | refl =>
        intro c hc
        have heq := (hsame_v a c).2 hc.symm
        rw [heq]
      | @tail U V' _ hstep ih =>
        intro c hc
        rcases hstep with ⟨e, hok, hdir⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
        let e' : Fin E := delLastEdgeEquiv E ⟨e, hok.1⟩
        have he'_cast : e'.castSucc = e := by
          rcases e with ⟨val, hlt⟩
          have hne : val ≠ E := fun hv => hok.1 (Fin.ext hv)
          exact Fin.ext rfl
        have hok' : (vertexOf (delLast σ) (e', false) != w &&
            vertexOf (delLast σ) (e', true) != w) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          constructor
          · intro h0; apply hok.2.1
            have : vertexOf σ (castDart (e', false)) = W :=
              (hsame_v (e', false) dw).1 (h0.trans hdw.symm)
            simpa [castDart, he'_cast] using this
          · intro h1; apply hok.2.2
            have : vertexOf σ (castDart (e', true)) = W :=
              (hsame_v (e', true) dw).1 (h1.trans hdw.symm)
            simpa [castDart, he'_cast] using this
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp1 := ih (e', false) (by simpa [castDart, he'_cast] using h1)
          have hce : vertexOf (delLast σ) (e', true) = vertexOf (delLast σ) c :=
            (hsame_v (e', true) c).2 (by simpa [castDart, he'_cast] using h2.trans hc.symm)
          exact hce ▸ hp1.tail ⟨e', hok', Or.inl ⟨rfl, rfl⟩⟩
        · have hp1 := ih (e', true) (by simpa [castDart, he'_cast] using h1)
          have hce : vertexOf (delLast σ) (e', false) = vertexOf (delLast σ) c :=
            (hsame_v (e', false) c).2 (by simpa [castDart, he'_cast] using h2.trans hc.symm)
          exact hce ▸ hp1.tail ⟨e', hok', Or.inr ⟨rfl, rfl⟩⟩
    -- 1. Show W ≠ u₀ and W ≠ v₀ (if W = u₀, every edge of σ \ W already avoids Fin.last E, contradicting hncv!)
    have hWu : W ≠ u₀ := by
      intro hEq
      have hX_ne : vertexOf σ (castDart dx) ≠ W := fun h1 => hxw (hdx.symm.trans (((hsame_v dx dw).2 h1).trans hdw))
      have hY_ne : vertexOf σ (castDart dy) ≠ W := fun h1 => hyw (hdy.symm.trans (((hsame_v dy dw).2 h1).trans hdw))
      have hp := hncv W (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dx))
        (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dy)) (vertexOf_mem_vertexIds σ _) hX_ne hY_ne
      have hp' : Relation.ReflTransGen
          (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
            (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
          (vertexOf σ (castDart dx)) (vertexOf σ (castDart dy)) := by
        refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hp
        rcases hab with ⟨e, hok, hdir⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        have he_ne : e ≠ Fin.last E := by
          intro heq; subst heq; exact hok.1 hEq.symm
        exact ⟨e, by simp [he_ne, hok.1, hok.2], hdir⟩
      have hxy := hproj_path dx dy hp'
      rw [hdx, hdy] at hxy; exact hxy_no hxy
    have hWv : W ≠ v₀ := by
      intro hEq
      have hX_ne : vertexOf σ (castDart dx) ≠ W := fun h1 => hxw (hdx.symm.trans (((hsame_v dx dw).2 h1).trans hdw))
      have hY_ne : vertexOf σ (castDart dy) ≠ W := fun h1 => hyw (hdy.symm.trans (((hsame_v dy dw).2 h1).trans hdw))
      have hp := hncv W (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dx))
        (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dy)) (vertexOf_mem_vertexIds σ _) hX_ne hY_ne
      have hp' : Relation.ReflTransGen
          (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
            (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
          (vertexOf σ (castDart dx)) (vertexOf σ (castDart dy)) := by
        refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hp
        rcases hab with ⟨e, hok, hdir⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        have he_ne : e ≠ Fin.last E := by
          intro heq; subst heq; exact hok.2 hEq.symm
        exact ⟨e, by simp [he_ne, hok.1, hok.2], hdir⟩
      have hxy := hproj_path dx dy hp'
      rw [hdx, hdy] at hxy; exact hxy_no hxy
    -- 2. Show u₀ and v₀ are NOT connected in σ avoiding W and avoiding Fin.last E!
    have huv_no : ¬ Relation.ReflTransGen
        (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
          (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W))) u₀ v₀ := by
      intro huv_p
      have hX_ne : vertexOf σ (castDart dx) ≠ W := fun h1 => hxw (hdx.symm.trans (((hsame_v dx dw).2 h1).trans hdw))
      have hY_ne : vertexOf σ (castDart dy) ≠ W := fun h1 => hyw (hdy.symm.trans (((hsame_v dy dw).2 h1).trans hdw))
      have hp := hncv W (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dx))
        (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart dy)) (vertexOf_mem_vertexIds σ _) hX_ne hY_ne
      -- Replace any step along Fin.last E by huv_p (or its reverse)!
      have hp' : Relation.ReflTransGen
          (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
            (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
          (vertexOf σ (castDart dx)) (vertexOf σ (castDart dy)) := by
        suffices ∀ v, Relation.ReflTransGen
            (VertexAdj σ (fun e => vertexOf σ (e, false) != W && vertexOf σ (e, true) != W))
            (vertexOf σ (castDart dx)) v →
            Relation.ReflTransGen
              (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
                (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)))
              (vertexOf σ (castDart dx)) v from
          this _ hp
        intro v hvp
        induction hvp with
        | refl => exact .refl
        | @tail a b _ hstep ih =>
          rcases hstep with ⟨e, hok, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · by_cases hee : e = Fin.last E
            · subst hee; rw [← h2]; exact (h1 ▸ ih).trans huv_p
            · exact .tail ih ⟨e, by simpa [hee] using hok, Or.inl ⟨h1, h2⟩⟩
          · by_cases hee : e = Fin.last E
            · subst hee; rw [← h2]; exact (h1 ▸ ih).trans (vertexReach_symm huv_p)
            · exact .tail ih ⟨e, by simpa [hee] using hok, Or.inr ⟨h1, h2⟩⟩
      have hxy := hproj_path dx dy hp'
      rw [hdx, hdy] at hxy; exact hxy_no hxy
    -- 3. Characterize SameOrb of con = dualPerm (delLast (dualPerm σ))!
    -- By delEdgePerm_face_eq applied to σd = dualPerm σ,
    -- con = facePerm (delLast σd) = (delLastDartEquiv E).permCongr (inducePerm (σ * swap d₀ d₁) s)!
    have hcon_eq : con =
        (delLastDartEquiv E).permCongr
          (inducePerm (σ * Equiv.swap d₀ d₁) (fun d => d.1 ≠ Fin.last E)) := by
      have hface_σd : facePerm σd = σ := by
        refine Equiv.ext fun ⟨e, b⟩ => ?_; simp [σd, facePerm, dualPerm, alphaPerm, oppositeDart]
      have h1 := delEdgePerm_face_eq (by omega) hσd (Fin.last E)
      rw [hface_σd] at h1
      set eEq := (delLastEdgeEquiv E).prodCongr (Equiv.refl Bool)
      have hl : con =
          eEq.permCongr (delEdgePerm σd (Fin.last E) * edgeAlpha {e' : Fin (E + 1) // e' ≠ Fin.last E}) := by
        refine Equiv.ext fun ⟨e, b⟩ => ?_
        change delLast σd (oppositeDart (e, b)) =
          eEq (delEdgePerm σd (Fin.last E) (edgeAlpha _ (eEq.symm (e, b))))
        rw [delLast_eq_delEdgePerm]
        rfl
      rw [hl, h1]
      refine Equiv.ext fun ⟨⟨v, hv⟩, b⟩ => ?_; rfl
    have hsame_con : ∀ a b : Dart E,
        SameOrb con a b ↔ SameOrb (σ * Equiv.swap d₀ d₁) (castDart a) (castDart b) := by
      intro a b
      have hiter : ∀ k (z : {d : Dart (E + 1) // d.1 ≠ Fin.last E}),
          con^[k] (delLastDartEquiv E z) =
            delLastDartEquiv E ((inducePerm (σ * Equiv.swap d₀ d₁) (fun d => d.1 ≠ Fin.last E))^[k] z) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcon_eq]
          simp [Equiv.permCongr_apply]
      rw [← sameOrb_inducePerm_iff (σ * Equiv.swap d₀ d₁) (fun d => d.1 ≠ Fin.last E)
        ⟨castDart a, Fin.castSucc_ne_last a.1⟩ ⟨castDart b, Fin.castSucc_ne_last b.1⟩]
      have hx : delLastDartEquiv E ⟨castDart a, Fin.castSucc_ne_last a.1⟩ = a := rfl
      have hy : delLastDartEquiv E ⟨castDart b, Fin.castSucc_ne_last b.1⟩ = b := rfl
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; apply (delLastDartEquiv E).injective; rw [← hiter, hx, hk, hy]
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; have h1 := hiter k ⟨castDart a, Fin.castSucc_ne_last a.1⟩; rw [hx, hk, hy] at h1; exact h1
    obtain ⟨hq_ab, hq_in, hq_out⟩ := sameOrb_mul_swap_of_not_sameOrb σ (hloop (Fin.last E))
    -- 4. Prove isLoopless con = true (no edge e' ≠ Fin.last E is parallel to Fin.last E!)
    have hcon_loop : isLoopless con = true := by
      rw [isLoopless_iff]
      intro e hsame
      rw [hsame_con] at hsame
      -- Either (e.castSucc, false) and (e.castSucc, true) were in same σ-orbit (contradicts hloop),
      -- or one is in u₀ and the other is in v₀ (giving a 1-edge path u₀ → v₀ avoiding W and Fin.last E, contradicting huv_no!)
      by_cases h0u : SameOrb σ (e.castSucc, false) d₀
      · have h1_in : SameOrb (σ * Equiv.swap d₀ d₁) (e.castSucc, true) d₀ :=
          sameOrb_trans (sameOrb_symm hsame) ((hq_in _).2 (Or.inl h0u))
        rcases (hq_in _).1 h1_in with h1u | h1v
        · exact hloop e.castSucc (sameOrb_trans h0u (sameOrb_symm h1u))
        · apply huv_no
          have h0eq : vertexOf σ (e.castSucc, false) = u₀ := (orbitLabel_eq_iff_sameOrb σ _ _).2 h0u
          have h1eq : vertexOf σ (e.castSucc, true) = v₀ := (orbitLabel_eq_iff_sameOrb σ _ _).2 h1v
          exact .single ⟨e.castSucc, by simp [Fin.castSucc_ne_last e, h0eq, h1eq, hWu.symm, hWv.symm],
            Or.inl ⟨h0eq, h1eq⟩⟩
      · by_cases h0v : SameOrb σ (e.castSucc, false) d₁
        · have h1_in : SameOrb (σ * Equiv.swap d₀ d₁) (e.castSucc, true) d₀ :=
            sameOrb_trans (sameOrb_symm hsame) ((hq_in _).2 (Or.inr h0v))
          rcases (hq_in _).1 h1_in with h1u | h1v
          · apply huv_no
            have h0eq : vertexOf σ (e.castSucc, false) = v₀ := (orbitLabel_eq_iff_sameOrb σ _ _).2 h0v
            have h1eq : vertexOf σ (e.castSucc, true) = u₀ := (orbitLabel_eq_iff_sameOrb σ _ _).2 h1u
            exact .single ⟨e.castSucc, by simp [Fin.castSucc_ne_last e, h0eq, h1eq, hWu.symm, hWv.symm],
              Or.inr ⟨h1eq, h0eq⟩⟩
          · exact hloop e.castSucc (sameOrb_trans h0v (sameOrb_symm h1v))
        · exact hloop e.castSucc ((hq_out _ _ h0u h0v).1 hsame)
    -- 5. Prove hasNoCutVertex con = true!
    have hcon_ncv : hasNoCutVertex con = true := by
      rw [hasNoCutVertex_iff]
      intro z hz a ha b hb haz hbz
      obtain ⟨dz, hdz⟩ := (mem_vertexIds_iff con z).1 hz
      obtain ⟨da, hda⟩ := (mem_vertexIds_iff con a).1 ha
      obtain ⟨db, hdb⟩ := (mem_vertexIds_iff con b).1 hb
      -- Helper: any path in σ avoiding {σ-vertices in z} projects to a path in con avoiding z!
      have hproj_con : ∀ p q : Dart E,
          Relation.ReflTransGen
            (VertexAdj σ (fun e =>
              decide (e = Fin.last E) ||
              (decide (¬ SameOrb (σ * Equiv.swap d₀ d₁) (e, false) (castDart dz)) &&
               decide (¬ SameOrb (σ * Equiv.swap d₀ d₁) (e, true) (castDart dz)))))
            (vertexOf σ (castDart p)) (vertexOf σ (castDart q)) →
          Relation.ReflTransGen
            (VertexAdj con (fun e => vertexOf con (e, false) != z && vertexOf con (e, true) != z))
            (vertexOf con p) (vertexOf con q) := by
        intro p q hp
        -- Quotient map from σ-vertices (represented by darts) to con-vertices
        have hq_to_con : ∀ d1 d2 : Dart E,
            SameOrb σ (castDart d1) (castDart d2) → vertexOf con d1 = vertexOf con d2 := by
          intro d1 d2 h12
          unfold vertexOf
          rw [orbitLabel_eq_iff_sameOrb, hsame_con]
          by_cases h1u : SameOrb σ (castDart d1) d₀
          · exact sameOrb_trans ((hq_in _).2 (Or.inl h1u))
              (sameOrb_symm ((hq_in _).2 (Or.inl (sameOrb_trans (sameOrb_symm h12) h1u))))
          · by_cases h1v : SameOrb σ (castDart d1) d₁
            · exact sameOrb_trans ((hq_in _).2 (Or.inr h1v))
                (sameOrb_symm ((hq_in _).2 (Or.inr (sameOrb_trans (sameOrb_symm h12) h1v))))
            · exact (hq_out _ _ h1u h1v).2 h12
        -- Every dart of Dart (E+1) has a Dart E in the same σ-orbit (since deg ≥ 2 and loopless!)
        have hrepr : ∀ V ∈ vertexIds σ, ∃ c : Dart E, vertexOf σ (castDart c) = V := by
          intro V hV
          obtain ⟨d, hd⟩ := (mem_vertexIds_iff σ V).1 hV
          by_cases hne : d.1 ≠ Fin.last E
          · exact ⟨delLastDartEquiv E ⟨d, hne⟩, by
              have hc : castDart (delLastDartEquiv E ⟨d, hne⟩) = d := by
                rcases d with ⟨⟨v, hv⟩, bd⟩; simp [castDart, delLastDartEquiv, delLastEdgeEquiv]
              rwa [hc]⟩
          · have hsd_ne : (σ d).1 ≠ Fin.last E := by
              intro hsame_e
              have hd_e : d.1 = Fin.last E := by by_contra h'; exact hne h'
              have hne_s := planarNonsep_ne_self (by omega) h d
              rcases d with ⟨e1, b1⟩; dsimp only at hd_e; subst hd_e
              rcases hval : σ (Fin.last E, b1) with ⟨e2, b2⟩
              rw [hval] at hsame_e; dsimp only at hsame_e; subst hsame_e
              cases b1 <;> cases b2
              · exact hne_s hval
              · exact hloop (Fin.last E) ⟨1, hval⟩
              · exact hloop (Fin.last E) (sameOrb_symm ⟨1, hval⟩)
              · exact hne_s hval
            refine ⟨delLastDartEquiv E ⟨σ d, hsd_ne⟩, ?_⟩
            have hc : castDart (delLastDartEquiv E ⟨σ d, hsd_ne⟩) = σ d := by
              have hgen : ∀ z : {x : Dart (E + 1) // x.1 ≠ Fin.last E},
                  castDart (delLastDartEquiv E z) = z.1 := by
                rintro ⟨⟨⟨v, hv⟩, bd⟩, hne⟩; rfl
              exact hgen ⟨σ d, hsd_ne⟩
            rw [hc]; unfold vertexOf
            rw [(orbitLabel_eq_iff_sameOrb σ (σ d) d).2 (sameOrb_symm (sameOrb_apply_right σ d))]
            exact hd
        suffices ∀ V, Relation.ReflTransGen
            (VertexAdj σ (fun e =>
              decide (e = Fin.last E) ||
              (decide (¬ SameOrb (σ * Equiv.swap d₀ d₁) (e, false) (castDart dz)) &&
               decide (¬ SameOrb (σ * Equiv.swap d₀ d₁) (e, true) (castDart dz)))))
            (vertexOf σ (castDart p)) V →
            ∀ c : Dart E, vertexOf σ (castDart c) = V →
              Relation.ReflTransGen
                (VertexAdj con (fun e => vertexOf con (e, false) != z && vertexOf con (e, true) != z))
                (vertexOf con p) (vertexOf con c) from
          this _ hp q rfl
        intro V hV
        induction hV with
        | refl =>
          intro c hc
          rw [hq_to_con p c ((orbitLabel_eq_iff_sameOrb σ _ _).1 hc.symm)]
        | @tail U V' _ hstep ih =>
          intro c hc
          rcases hstep with ⟨e, hok, hdir⟩
          by_cases hee : e = Fin.last E
          · -- Step across Fin.last E joins u₀ and v₀, which are the SAME vertex in con!
            subst hee
            obtain ⟨cu, hcu⟩ := hrepr U (by rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [← h1] <;> exact vertexOf_mem_vertexIds _ _)
            have hp1 := ih cu hcu
            have hsame_uv : SameOrb (σ * Equiv.swap d₀ d₁) (castDart cu) (castDart c) := by
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hcu0 : SameOrb σ (castDart cu) d₀ := (orbitLabel_eq_iff_sameOrb σ _ _).1 (hcu.trans h1.symm)
                have hc1 : SameOrb σ (castDart c) d₁ := (orbitLabel_eq_iff_sameOrb σ _ _).1 (hc.trans h2.symm)
                exact sameOrb_trans ((hq_in _).2 (Or.inl hcu0)) (sameOrb_symm ((hq_in _).2 (Or.inr hc1)))
              · have hcu1 : SameOrb σ (castDart cu) d₁ := (orbitLabel_eq_iff_sameOrb σ _ _).1 (hcu.trans h1.symm)
                have hc0 : SameOrb σ (castDart c) d₀ := (orbitLabel_eq_iff_sameOrb σ _ _).1 (hc.trans h2.symm)
                exact sameOrb_trans ((hq_in _).2 (Or.inr hcu1)) (sameOrb_symm ((hq_in _).2 (Or.inl hc0)))
            have hveq : vertexOf con cu = vertexOf con c :=
              (orbitLabel_eq_iff_sameOrb con cu c).2 ((hsame_con cu c).2 hsame_uv)
            rwa [hveq] at hp1
          · simp only [hee, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
            let e' : Fin E := delLastEdgeEquiv E ⟨e, hee⟩
            have he'_cast : e'.castSucc = e := by
              rcases e with ⟨val, hlt⟩; exact Fin.ext rfl
            have hok' : (vertexOf con (e', false) != z && vertexOf con (e', true) != z) = true := by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
              constructor
              · intro h0; apply hok.1
                have hs := (hsame_con (e', false) dz).1 ((orbitLabel_eq_iff_sameOrb con _ _).1 (h0.trans hdz.symm))
                simpa [castDart, he'_cast] using hs
              · intro h1; apply hok.2
                have hs := (hsame_con (e', true) dz).1 ((orbitLabel_eq_iff_sameOrb con _ _).1 (h1.trans hdz.symm))
                simpa [castDart, he'_cast] using hs
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp1 := ih (e', false) (by simpa [castDart, he'_cast] using h1)
              have hce : vertexOf con (e', true) = vertexOf con c :=
                hq_to_con (e', true) c ((orbitLabel_eq_iff_sameOrb σ (castDart (e', true)) (castDart c)).1
                  (show orbitLabel σ (castDart (e', true)) = orbitLabel σ (castDart c) by
                    simpa [castDart, he'_cast, vertexOf] using h2.trans hc.symm))
              exact hce ▸ hp1.tail ⟨e', hok', Or.inl ⟨rfl, rfl⟩⟩
            · have hp1 := ih (e', true) (by simpa [castDart, he'_cast] using h1)
              have hce : vertexOf con (e', false) = vertexOf con c :=
                hq_to_con (e', false) c ((orbitLabel_eq_iff_sameOrb σ (castDart (e', false)) (castDart c)).1
                  (show orbitLabel σ (castDart (e', false)) = orbitLabel σ (castDart c) by
                    simpa [castDart, he'_cast, vertexOf] using h2.trans hc.symm))
              exact hce ▸ hp1.tail ⟨e', hok', Or.inr ⟨rfl, rfl⟩⟩
      -- Case split on whether z is the merged vertex uv or a vertex Z ∉ {u₀, v₀}!
      by_cases hz_uv : SameOrb (σ * Equiv.swap d₀ d₁) (castDart dz) d₀
      · -- z = uv! Suppose for contradiction a and b are NOT connected in con \ {uv}!
        by_contra hab_no
        -- Let ok_uv be edges of σ avoiding both u₀ and v₀
        let ok_uv : Fin (E + 1) → Bool := fun e =>
          vertexOf σ (e, false) != u₀ && vertexOf σ (e, true) != u₀ &&
          vertexOf σ (e, false) != v₀ && vertexOf σ (e, true) != v₀
        -- Note: W ∉ {u₀, v₀}, A := vertexOf σ (castDart da) ∉ {u₀, v₀}, B := vertexOf σ (castDart db) ∉ {u₀, v₀}
        have hnot_uv : ∀ d : Dart E, vertexOf con d ≠ z →
            vertexOf σ (castDart d) ≠ u₀ ∧ vertexOf σ (castDart d) ≠ v₀ := by
          intro d hdz'
          have hns : ¬ SameOrb (σ * Equiv.swap d₀ d₁) (castDart d) d₀ := by
            intro hs; apply hdz'
            rw [← hdz]
            exact (orbitLabel_eq_iff_sameOrb con d dz).2
              ((hsame_con d dz).2 (sameOrb_trans hs (sameOrb_symm hz_uv)))
          have hns' : ¬ (SameOrb σ (castDart d) d₀ ∨ SameOrb σ (castDart d) d₁) :=
            fun hor => hns ((hq_in (castDart d)).2 hor)
          push Not at hns'
          exact ⟨fun h1 => hns'.1 ((orbitLabel_eq_iff_sameOrb σ _ _).1 h1),
                 fun h2 => hns'.2 ((orbitLabel_eq_iff_sameOrb σ _ _).1 h2)⟩
        have hA_not := hnot_uv da (hda.symm ▸ haz)
        have hB_not := hnot_uv db (hdb.symm ▸ hbz)
        -- Every ok_uv path projects to a con-path avoiding z!
        have huv_proj : ∀ p q : Dart E,
            Relation.ReflTransGen (VertexAdj σ ok_uv)
              (vertexOf σ (castDart p)) (vertexOf σ (castDart q)) →
            Relation.ReflTransGen
              (VertexAdj con (fun e => vertexOf con (e, false) != z && vertexOf con (e, true) != z))
              (vertexOf con p) (vertexOf con q) := by
          intro p q hp
          refine hproj_con p q (Relation.ReflTransGen.mono (fun u v hst => ?_) _ _ hp)
          rcases hst with ⟨e, hok, hdir⟩
          simp only [ok_uv, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
          refine ⟨e, ?_, hdir⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          right
          constructor
          · intro h0
            have h0' := sameOrb_trans h0 hz_uv
            rcases (hq_in _).1 h0' with hu | hv
            · exact hok.1.1.1 ((orbitLabel_eq_iff_sameOrb σ _ _).2 hu)
            · exact hok.1.2 ((orbitLabel_eq_iff_sameOrb σ _ _).2 hv)
          · intro h1
            have h1' := sameOrb_trans h1 hz_uv
            rcases (hq_in _).1 h1' with hu | hv
            · exact hok.1.1.2 ((orbitLabel_eq_iff_sameOrb σ _ _).2 hu)
            · exact hok.2 ((orbitLabel_eq_iff_sameOrb σ _ _).2 hv)
        -- Thus A and B are NOT connected in σ \ {u₀, v₀}, so W cannot be connected to BOTH A and B in σ \ {u₀, v₀}!
        have hAB_no : ¬ Relation.ReflTransGen (VertexAdj σ ok_uv)
            (vertexOf σ (castDart da)) (vertexOf σ (castDart db)) := by
          intro hp; have := huv_proj da db hp; rw [hda, hdb] at this; exact hab_no this
        -- Pick target T ∈ {A, B} NOT connected to W in σ \ {u₀, v₀}!
        have hex_T : ∃ T ∈ vertexIds σ, T ≠ u₀ ∧ T ≠ v₀ ∧
            ¬ Relation.ReflTransGen (VertexAdj σ ok_uv) W T := by
          by_cases hWA : Relation.ReflTransGen (VertexAdj σ ok_uv) W (vertexOf σ (castDart da))
          · refine ⟨vertexOf σ (castDart db), vertexOf_mem_vertexIds σ _, hB_not.1, hB_not.2,
              fun hWB => hAB_no ((vertexReach_symm hWA).trans hWB)⟩
          · exact ⟨vertexOf σ (castDart da), vertexOf_mem_vertexIds σ _, hA_not.1, hA_not.2, hWA⟩
        obtain ⟨T, hT_mem, hTu, hTv, hWT_no⟩ := hex_T
        -- The component of T in σ \ {u₀, v₀} avoids W, connects to u₀ (since v₀ is not a cut vertex!),
        -- and connects to v₀ (since u₀ is not a cut vertex!), giving a path u₀ → T-comp → v₀ avoiding W and Fin.last E!
        have hreach_end : ∀ end1 end2 : ℕ,
            ((end1 = u₀ ∧ end2 = v₀) ∨ (end1 = v₀ ∧ end2 = u₀)) →
            ∃ S1, Relation.ReflTransGen (VertexAdj σ ok_uv) T S1 ∧
              VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
                (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W)) S1 end1 := by
          intro end1 end2 hpair
          have he1_mem : end1 ∈ vertexIds σ := by
            rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact vertexOf_mem_vertexIds σ _
          have he2_mem : end2 ∈ vertexIds σ := by
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact vertexOf_mem_vertexIds σ _
          have hTe2 : T ≠ end2 := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
          have he1e2 : end1 ≠ end2 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
          have hp := hncv end2 he2_mem T hT_mem end1 he1_mem hTe2 he1e2
          -- Walk hp from T until the FIRST vertex equal to end1!
          have hex_hit : ∃ S1, Relation.ReflTransGen (VertexAdj σ ok_uv) T S1 ∧
              ∃ e : Fin (E + 1),
                vertexOf σ (e, false) ≠ end2 ∧ vertexOf σ (e, true) ≠ end2 ∧
                ((vertexOf σ (e, false) = S1 ∧ vertexOf σ (e, true) = end1) ∨
                 (vertexOf σ (e, true) = S1 ∧ vertexOf σ (e, false) = end1)) := by
            have hTe1 : T ≠ end1 := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
            -- Prove: for any Y reached from T avoiding end2, EITHER Y is reached via ok_uv,
            -- OR there exists a first-hit witness (S1, e) to end1!
            have hwalk : ∀ Y, Relation.ReflTransGen
                (VertexAdj σ (fun e => vertexOf σ (e, false) != end2 && vertexOf σ (e, true) != end2)) T Y →
                Relation.ReflTransGen (VertexAdj σ ok_uv) T Y ∨
                ∃ S1, Relation.ReflTransGen (VertexAdj σ ok_uv) T S1 ∧
                  ∃ e : Fin (E + 1),
                    vertexOf σ (e, false) ≠ end2 ∧ vertexOf σ (e, true) ≠ end2 ∧
                    ((vertexOf σ (e, false) = S1 ∧ vertexOf σ (e, true) = end1) ∨
                     (vertexOf σ (e, true) = S1 ∧ vertexOf σ (e, false) = end1)) := by
              intro Y hY
              induction hY with
              | refl => exact Or.inl .refl
              | @tail A B _ hstep ih =>
                rcases ih with hTA_ok | hwit
                · rcases hstep with ⟨e, hok, hdir⟩
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
                  by_cases hB : B = end1
                  · subst hB
                    exact Or.inr ⟨A, hTA_ok, e, hok.1, hok.2, hdir⟩
                  · by_cases hA : A = end1
                    · -- Impossible if A = end1 because every ok_uv edge avoids end1 and T ≠ end1!
                      exfalso
                      have hne_end1 : ∀ Z, Relation.ReflTransGen (VertexAdj σ ok_uv) T Z → Z ≠ end1 := by
                        intro Z hTZ
                        induction hTZ with
                        | refl => exact hTe1
                        | @tail _ Z' _ hst' _ =>
                          rcases hst' with ⟨e', hok', hdir'⟩
                          simp only [ok_uv, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · rcases hdir' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2]
                            · exact hok'.1.1.2
                            · exact hok'.1.1.1
                          · rcases hdir' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2]
                            · exact hok'.2
                            · exact hok'.1.2
                      exact hne_end1 A hTA_ok hA
                    · left
                      refine hTA_ok.tail ⟨e, ?_, hdir⟩
                      simp only [ok_uv, Bool.and_eq_true, bne_iff_ne, ne_eq]
                      have hne_e1_0 : vertexOf σ (e, false) ≠ end1 := by
                        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1.symm ▸ hA; exact h2.symm ▸ hB]
                      have hne_e1_1 : vertexOf σ (e, true) ≠ end1 := by
                        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2.symm ▸ hB; exact h1.symm ▸ hA]
                      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨⟨⟨hne_e1_0, hne_e1_1⟩, hok.1⟩, hok.2⟩
                      · exact ⟨⟨⟨hok.1, hok.2⟩, hne_e1_0⟩, hne_e1_1⟩
                · exact Or.inr hwit
            rcases hwalk end1 hp with hok1 | hwit
            · exfalso
              have hne_end1 : ∀ Z, Relation.ReflTransGen (VertexAdj σ ok_uv) T Z → Z ≠ end1 := by
                intro Z hTZ
                induction hTZ with
                | refl => exact hTe1
                | @tail _ Z' _ hst' _ =>
                  rcases hst' with ⟨e', hok', hdir'⟩
                  simp only [ok_uv, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rcases hdir' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2]
                    · exact hok'.1.1.2
                    · exact hok'.1.1.1
                  · rcases hdir' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [← h2]
                    · exact hok'.2
                    · exact hok'.1.2
              exact hne_end1 end1 hok1 rfl
            · exact hwit
          obtain ⟨S1, hTS1, e, he0, he1, hdir⟩ := hex_hit
          have hS1_neW : S1 ≠ W := fun heq => hWT_no (vertexReach_symm (heq ▸ hTS1))
          have he1_neW : end1 ≠ W := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hWu.symm; exact hWv.symm]
          have he_ne_last : e ≠ Fin.last E := by
            intro heq; subst heq
            rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact he1 rfl
            · exact he0 rfl
          refine ⟨S1, hTS1, ⟨e, ?_, hdir⟩⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
          refine ⟨he_ne_last, ?_, ?_⟩ <;>
            · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | (rw [h1]; exact hS1_neW) | (rw [h2]; exact he1_neW)
        obtain ⟨Su, hTSu, hSu_u⟩ := hreach_end u₀ v₀ (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨Sv, hTSv, hSv_v⟩ := hreach_end v₀ u₀ (Or.inr ⟨rfl, rfl⟩)
        -- Every ok_uv path starting at T stays in T's component, so avoids W AND avoids Fin.last E!
        have hok_to_avoid : ∀ X Y, Relation.ReflTransGen (VertexAdj σ ok_uv) T X →
            Relation.ReflTransGen (VertexAdj σ ok_uv) X Y →
            Relation.ReflTransGen
              (VertexAdj σ (fun e => decide (e ≠ Fin.last E) &&
                (vertexOf σ (e, false) != W && vertexOf σ (e, true) != W))) X Y := by
          intro X Y hTX hXY
          induction hXY with
          | refl => exact .refl
          | @tail A B hXA hstep ih =>
            rcases hstep with ⟨e, hok, hdir⟩
            simp only [ok_uv, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
            have hA_neW : A ≠ W := fun heq => hWT_no (vertexReach_symm (heq ▸ (hTX.trans hXA)))
            have hB_neW : B ≠ W := fun heq => hWT_no (vertexReach_symm (heq ▸ (hTX.trans (hXA.tail ⟨e, by simp [ok_uv, hok], hdir⟩))))
            have he_ne : e ≠ Fin.last E := fun heq => by subst heq; exact hok.1.1.1 rfl
            refine .tail ih ⟨e, ?_, hdir⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
            refine ⟨he_ne, ?_, ?_⟩ <;>
              · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | (rw [h1]; exact hA_neW) | (rw [h2]; exact hB_neW)
        have hp_uT := vertexReach_symm (hok_to_avoid T Su .refl hTSu)
        have hp_Tv := hok_to_avoid T Sv .refl hTSv
        exact huv_no (((Relation.ReflTransGen.single (vertexAdj_symm hSu_u)).trans hp_uT).trans
          (hp_Tv.trans (.single hSv_v)))
      · -- z is NOT the merged vertex uv! Let Z := vertexOf σ (castDart dz) ∉ {u₀, v₀}.
        set Z := vertexOf σ (castDart dz)
        have hZ_not : ¬ SameOrb σ (castDart dz) d₀ ∧ ¬ SameOrb σ (castDart dz) d₁ := by
          have hns : ¬ (SameOrb σ (castDart dz) d₀ ∨ SameOrb σ (castDart dz) d₁) :=
            fun hor => hz_uv ((hq_in (castDart dz)).2 hor)
          push Not at hns; exact hns
        have hA_neZ : vertexOf σ (castDart da) ≠ Z := by
          intro h1; apply haz
          have hs := (hq_out (castDart dz) (castDart da) hZ_not.1 hZ_not.2).2
            (sameOrb_symm ((orbitLabel_eq_iff_sameOrb σ _ _).1 h1))
          rw [← hda, ← hdz]
          exact (orbitLabel_eq_iff_sameOrb con da dz).2 ((hsame_con da dz).2 (sameOrb_symm hs))
        have hB_neZ : vertexOf σ (castDart db) ≠ Z := by
          intro h1; apply hbz
          have hs := (hq_out (castDart dz) (castDart db) hZ_not.1 hZ_not.2).2
            (sameOrb_symm ((orbitLabel_eq_iff_sameOrb σ _ _).1 h1))
          rw [← hdb, ← hdz]
          exact (orbitLabel_eq_iff_sameOrb con db dz).2 ((hsame_con db dz).2 (sameOrb_symm hs))
        have hp := hncv Z (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart da))
          (vertexOf_mem_vertexIds σ _) (vertexOf σ (castDart db)) (vertexOf_mem_vertexIds σ _) hA_neZ hB_neZ
        have hp' := hproj_con da db (Relation.ReflTransGen.mono (fun u v hst => by
          rcases hst with ⟨e, hok, hdir⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
          refine ⟨e, ?_, hdir⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          right
          constructor
          · intro hs
            exact hok.1 ((orbitLabel_eq_iff_sameOrb σ _ _).2
              (sameOrb_symm ((hq_out (castDart dz) (e, false) hZ_not.1 hZ_not.2).1 (sameOrb_symm hs))))
          · intro hs
            exact hok.2 ((orbitLabel_eq_iff_sameOrb σ _ _).2
              (sameOrb_symm ((hq_out (castDart dz) (e, true) hZ_not.1 hZ_not.2).1 (sameOrb_symm hs))))) _ _ hp)
        rwa [hda, hdb] at hp'
    have hcon_pns : PlanarNonsep con :=
      planarNonsep_of_parts hcon_conn hcon_euler hcon_loop hcon_ncv
    have hdual_con : dualPerm con = delLast σd := by
      refine Equiv.ext fun ⟨e, b⟩ => ?_; simp [con, dualPerm, oppositeDart]
    rw [← hdual_con]
    exact dualPerm_preserves_planarNonsep hE hcon_pns

/-! ### 5. Root relabelling, `insEdgePerm` / `dualPerm` equivariance, base `E = 2`, and step completeness -/

/-- Conjugation by a `CommutesAlpha` dart permutation preserves `PlanarNonsep`. -/
theorem planarNonsep_conj {E : ℕ} (hE : 0 < E) {σ f : Equiv.Perm (Dart E)}
    (hf : CommutesAlpha f) (h : PlanarNonsep σ) : PlanarNonsep (f * σ * f⁻¹) := by
  obtain ⟨hconn, heuler, hloop, hncv⟩ := planarNonsep_parts h
  set σ' := f * σ * f⁻¹
  have hiter : ∀ k (d : Dart E), σ'^[k] (f d) = f (σ^[k] d) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [σ', Equiv.Perm.mul_apply]
  have hsame_iff : ∀ a b : Dart E, SameOrb σ' (f a) (f b) ↔ SameOrb σ a b := by
    intro a b; constructor
    · rintro ⟨k, hk⟩; exact ⟨k, f.injective ((hiter k a).symm.trans hk)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, (hiter k a).trans (congrArg f hk)⟩
  have hf_face : facePerm σ' = f * facePerm σ * f⁻¹ := by
    refine Equiv.ext fun d => ?_
    change f (σ (f⁻¹ (oppositeDart d))) = f (σ (oppositeDart (f⁻¹ d)))
    rw [CommutesAlpha.inv hf d]
  have hconn' : isDartConnected σ' = true := by
    rw [isDartConnected_iff hE] at hconn ⊢
    intro x y
    have hp := hconn (f⁻¹ x) (f⁻¹ y)
    have hmap : ∀ u v, Relation.ReflTransGen (fun a b => σ a = b ∨ oppositeDart a = b) u v →
        Relation.ReflTransGen (fun a b => σ' a = b ∨ oppositeDart a = b) (f u) (f v) := by
      intro u v hrel
      induction hrel with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        rcases hstep with rfl | rfl
        · exact .tail ih (Or.inl (by simp [σ', Equiv.Perm.mul_apply]))
        · exact .tail ih (Or.inr (hf a).symm)
    simpa [perm_apply_inv_self] using hmap (f⁻¹ x) (f⁻¹ y) hp
  have heuler' : numVertices σ' + numFaces σ' = E + 2 := by
    rw [numVertices_eq_cycleCount, numFaces_eq_cycleCount, hf_face,
      cycleCount_conj, cycleCount_conj, ← numVertices_eq_cycleCount, ← numFaces_eq_cycleCount]
    exact heuler
  have hloop' : isLoopless σ' = true := by
    rw [isLoopless_iff] at hloop ⊢
    intro e hs
    have hinv := CommutesAlpha.inv hf (e, false)
    have hne_same : SameOrb σ (f⁻¹ (e, false)) (oppositeDart (f⁻¹ (e, false))) := by
      rw [← hinv]
      have h1 : SameOrb σ' (f (f⁻¹ (e, false))) (f (f⁻¹ (e, true))) := by
        simpa [perm_apply_inv_self] using hs
      exact (hsame_iff _ _).1 h1
    rcases hval : f⁻¹ (e, false) with ⟨e', b'⟩
    rw [hval] at hne_same
    cases b'
    · exact hloop e' hne_same
    · exact hloop e' (sameOrb_symm hne_same)
  have hncv' : hasNoCutVertex σ' = true := by
    rw [hasNoCutVertex_iff] at hncv ⊢
    intro v hv u hu w hw huv hwv
    obtain ⟨dv, hdv⟩ := (mem_vertexIds_iff σ' v).1 hv
    obtain ⟨du, hdu⟩ := (mem_vertexIds_iff σ' u).1 hu
    obtain ⟨dw, hdw⟩ := (mem_vertexIds_iff σ' w).1 hw
    set V := vertexOf σ (f⁻¹ dv)
    set U := vertexOf σ (f⁻¹ du)
    set W := vertexOf σ (f⁻¹ dw)
    have hUV : U ≠ V := fun heq => huv (by
      have h1 := (orbitLabel_eq_iff_sameOrb σ _ _).1 heq
      have h2 := (hsame_iff (f⁻¹ du) (f⁻¹ dv)).2 h1
      simp only [perm_apply_inv_self] at h2
      rw [← hdu, ← hdv]; exact (orbitLabel_eq_iff_sameOrb σ' du dv).2 h2)
    have hWV : W ≠ V := fun heq => hwv (by
      have h1 := (orbitLabel_eq_iff_sameOrb σ _ _).1 heq
      have h2 := (hsame_iff (f⁻¹ dw) (f⁻¹ dv)).2 h1
      simp only [perm_apply_inv_self] at h2
      rw [← hdw, ← hdv]; exact (orbitLabel_eq_iff_sameOrb σ' dw dv).2 h2)
    have hp := hncv V (vertexOf_mem_vertexIds σ _) U (vertexOf_mem_vertexIds σ _)
      W (vertexOf_mem_vertexIds σ _) hUV hWV
    suffices ∀ X, Relation.ReflTransGen
        (VertexAdj σ (fun e => vertexOf σ (e, false) != V && vertexOf σ (e, true) != V)) U X →
        ∀ c : Dart E, vertexOf σ (f⁻¹ c) = X →
          Relation.ReflTransGen
            (VertexAdj σ' (fun e => vertexOf σ' (e, false) != v && vertexOf σ' (e, true) != v))
            (vertexOf σ' du) (vertexOf σ' c) by
      rw [← hdu, ← hdw]; exact this W hp dw rfl
    intro X hX
    induction hX with
    | refl =>
      intro c hc
      have h1 := (hsame_iff (f⁻¹ du) (f⁻¹ c)).2 ((orbitLabel_eq_iff_sameOrb σ _ _).1 hc.symm)
      simp only [perm_apply_inv_self] at h1
      have hveq : vertexOf σ' du = vertexOf σ' c := (orbitLabel_eq_iff_sameOrb σ' du c).2 h1
      rw [hveq]
    | @tail A B _ hstep ih =>
      intro c hc
      rcases hstep with ⟨e, hok, hdir⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      set f0 := f (e, false)
      set f1 := f (e, true)
      have hf1 : f1 = oppositeDart f0 := hf (e, false)
      set e' := f0.1
      have hok' : (vertexOf σ' (e', false) != v && vertexOf σ' (e', true) != v) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        have hcheck : ∀ b' : Bool, vertexOf σ' (e', b') ≠ v := by
          intro b' heq
          have hpair : (e', b') = f0 ∨ (e', b') = f1 := by
            rcases h0 : f0 with ⟨e0, b0⟩
            have he0 : e0 = e' := congrArg Prod.fst h0.symm
            have hf1' : f1 = (e0, !b0) := by rw [hf1, h0]; rfl
            rw [← he0, hf1']
            cases b0 <;> cases b' <;> simp
          have hs : SameOrb σ' (e', b') dv := (orbitLabel_eq_iff_sameOrb σ' _ _).1 (heq.trans hdv.symm)
          rcases hpair with hEq | hEq
          · rw [hEq] at hs
            have h1 : SameOrb σ (e, false) (f⁻¹ dv) :=
              (hsame_iff (e, false) (f⁻¹ dv)).1 (by simpa [f0, perm_apply_inv_self] using hs)
            exact hok.1 ((orbitLabel_eq_iff_sameOrb σ _ _).2 h1)
          · rw [hEq] at hs
            have h1 : SameOrb σ (e, true) (f⁻¹ dv) :=
              (hsame_iff (e, true) (f⁻¹ dv)).1 (by simpa [f1, perm_apply_inv_self] using hs)
            exact hok.2 ((orbitLabel_eq_iff_sameOrb σ _ _).2 h1)
        exact ⟨hcheck false, hcheck true⟩
      have hadj : VertexAdj σ' (fun e => vertexOf σ' (e, false) != v && vertexOf σ' (e, true) != v)
          (vertexOf σ' f0) (vertexOf σ' f1) := by
        rcases h0 : f0 with ⟨e0, b0⟩
        have he0 : e0 = e' := congrArg Prod.fst h0.symm
        have hf1' : f1 = (e0, !b0) := by rw [hf1, h0]; rfl
        rw [hf1']
        cases b0
        · exact ⟨e0, he0.symm ▸ hok', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨e0, he0.symm ▸ hok', Or.inr ⟨rfl, rfl⟩⟩
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp1 := ih f0 (by simpa [f0, perm_inv_apply_self] using h1)
        have hce : vertexOf σ' f1 = vertexOf σ' c := by
          have hs := (hsame_iff (e, true) (f⁻¹ c)).2
            ((orbitLabel_eq_iff_sameOrb σ _ _).1 (h2.trans hc.symm))
          simp only [perm_apply_inv_self] at hs
          exact (orbitLabel_eq_iff_sameOrb σ' f1 c).2 hs
        exact hce ▸ hp1.tail hadj
      · have hp1 := ih f1 (by simpa [f1, perm_inv_apply_self] using h1)
        have hce : vertexOf σ' f0 = vertexOf σ' c := by
          have hs := (hsame_iff (e, false) (f⁻¹ c)).2
            ((orbitLabel_eq_iff_sameOrb σ _ _).1 (h2.trans hc.symm))
          simp only [perm_apply_inv_self] at hs
          exact (orbitLabel_eq_iff_sameOrb σ' f0 c).2 hs
        exact hce ▸ hp1.tail (vertexAdj_symm hadj)
  exact planarNonsep_of_parts hconn' heuler' hloop' hncv'

/-- Relabel any root `r : Dart (E + 1)` to `lastDart0 E` via a `CommutesAlpha` permutation. -/
theorem relabel_root_to_lastDart0 {E : ℕ} (σ : Equiv.Perm (Dart (E + 1))) (r : Dart (E + 1)) :
    ∃ f : Equiv.Perm (Dart (E + 1)),
      CommutesAlpha f ∧
      RootedIso (σ, r) (f * σ * f⁻¹, lastDart0 E) := by
  rcases r with ⟨er, br⟩
  let f : Equiv.Perm (Dart (E + 1)) :=
    { toFun := fun d => (Equiv.swap er (Fin.last E) d.1, if br then !d.2 else d.2)
      invFun := fun d => (Equiv.swap er (Fin.last E) d.1, if br then !d.2 else d.2)
      left_inv := fun ⟨e, b⟩ => by
        refine Prod.ext (Equiv.swap_apply_self _ _ e) ?_
        cases br <;> simp
      right_inv := fun ⟨e, b⟩ => by
        refine Prod.ext (Equiv.swap_apply_self _ _ e) ?_
        cases br <;> simp }
  have hf_comm : CommutesAlpha f := by
    intro ⟨e, b⟩
    refine Prod.ext rfl ?_
    cases br <;> simp [f, oppositeDart]
  have hf_r : f (er, br) = lastDart0 E := by
    refine Prod.ext (Equiv.swap_apply_left er (Fin.last E)) ?_
    cases br <;> simp [f, lastDart0]
  refine ⟨f, hf_comm, f, hf_comm, fun d => ?_, hf_r⟩
  simp [Equiv.Perm.mul_apply]

theorem rootedIso_dualPerm {E : ℕ} {σ₁ σ₂ : Equiv.Perm (Dart E)} {r₁ r₂ : Dart E}
    (h : RootedIso (σ₁, r₁) (σ₂, r₂)) :
    RootedIso (dualPerm σ₁, r₁) (dualPerm σ₂, r₂) := by
  obtain ⟨f, hf, hσ, hr⟩ := h
  refine ⟨f, hf, fun d => ?_, hr⟩
  change f (σ₁ (oppositeDart d)) = σ₂ (oppositeDart (f d))
  rw [hσ (oppositeDart d), hf d]

theorem rootedIso_insEdgePerm {E : ℕ} {τ₁ τ₂ : Equiv.Perm (Dart E)} {a₁ a₂ : Dart E}
    {f : Equiv.Perm (Dart E)} (hf : CommutesAlpha f)
    (hτ : ∀ d, f (τ₁ d) = τ₂ (f d)) (ha : f a₁ = a₂) (b₁ : Dart E) :
    RootedIso (insEdgePerm τ₁ a₁ b₁, lastDart0 E)
      (insEdgePerm τ₂ a₂ (f b₁), lastDart0 E) := by
  let g : Equiv.Perm (Dart (E + 1)) := liftPerm f
  have hg_comm : CommutesAlpha g := by
    intro d
    rcases dart_succ_cases d with ⟨d', rfl⟩ | rfl | rfl
    · change liftPerm f (castDart (oppositeDart d')) = oppositeDart (liftPerm f (castDart d'))
      rw [liftPerm_castDart, liftPerm_castDart, hf d', castDart_oppositeDart]
    · change liftPerm f (lastDart1 E) = oppositeDart (liftPerm f (lastDart0 E))
      rw [liftPerm_lastDart1, liftPerm_lastDart0]; rfl
    · change liftPerm f (lastDart0 E) = oppositeDart (liftPerm f (lastDart1 E))
      rw [liftPerm_lastDart0, liftPerm_lastDart1]; rfl
  refine ⟨g, hg_comm, fun d => ?_, liftPerm_lastDart0 f⟩
  have hconj_swap : ∀ (x y z : Dart (E + 1)),
      g (Equiv.swap x y z) = Equiv.swap (g x) (g y) (g z) := by
    intro x y z
    by_cases hzx : z = x
    · subst hzx; simp
    · by_cases hzy : z = y
      · subst hzy; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy,
          Equiv.swap_apply_of_ne_of_ne (fun h => hzx (g.injective h)) (fun h => hzy (g.injective h))]
  unfold insEdgePerm
  simp only [Equiv.Perm.mul_apply]
  rw [hconj_swap, hconj_swap, liftPerm_lastDart0, liftPerm_lastDart1,
    liftPerm_castDart, liftPerm_castDart, ha]
  congr 2
  rcases dart_succ_cases d with ⟨d', rfl⟩ | rfl | rfl
  · simp [g, hτ d']
  · simp [g]
  · simp [g]

theorem rootedIso_facePerm_sameOrb {E : ℕ} {τ₁ τ₂ : Equiv.Perm (Dart E)} {f : Equiv.Perm (Dart E)}
    (hf : CommutesAlpha f) (hτ : ∀ d, f (τ₁ d) = τ₂ (f d)) {a b : Dart E}
    (hsame : SameOrb (facePerm τ₁) a b) :
    SameOrb (facePerm τ₂) (f a) (f b) := by
  have hiter : ∀ k d, f ((facePerm τ₁)^[k] d) = (facePerm τ₂)^[k] (f d) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih d]
      change f (τ₁ (oppositeDart _)) = τ₂ (oppositeDart (f _))
      rw [hτ, hf]
  obtain ⟨k, rfl⟩ := hsame
  exact ⟨k, (hiter k a).symm⟩

/-- **Base case `E = 2`**: every rooted nonseparable planar map on 2 edges is `RootedIso` to
`([2, 3, 0, 1], 0)`. -/
theorem base2_complete {σ : Equiv.Perm (Dart 2)} (h : PlanarNonsep σ) (r : Dart 2)
    {σ₀ : Equiv.Perm (Dart 2)} (h₀ : TableRepresents [2, 3, 0, 1] σ₀) :
    RootedIso (σ, r) (σ₀, dartOfCode (by decide) 0) := by
  obtain ⟨_, heuler, hloop, _⟩ := planarNonsep_parts h
  rw [isLoopless_iff] at hloop
  -- Every vertex has degree ≥ 2, so σ d ≠ d for all 4 darts!
  have hne_self : ∀ d : Dart 2, σ d ≠ d := planarNonsep_ne_self le_rfl h
  -- Distinctness of r, α r, σ r, α (σ r):
  set d0 := r
  set d1 := oppositeDart r
  set d2 := σ r
  set d3 := oppositeDart (σ r)
  have h01 : d0 ≠ d1 := by rcases r with ⟨e, b⟩; cases b <;> simp [d0, d1, oppositeDart]
  have h02 : d0 ≠ d2 := (hne_self d0).symm
  have h12 : d1 ≠ d2 := fun heq => by
    have hsm : SameOrb σ d0 d1 := ⟨1, heq.symm⟩
    rcases r with ⟨e, b⟩; cases b
    · exact hloop e hsm
    · exact hloop e (sameOrb_symm hsm)
  have h23 : d2 ≠ d3 := by
    rcases hd2 : σ r with ⟨e, b⟩
    cases b <;> simp [d2, d3, hd2, oppositeDart]
  have h03 : d0 ≠ d3 := fun heq => h12 (by
    have := congrArg oppositeDart heq
    simpa [d1, d3, oppositeDart] using this)
  have h13 : d1 ≠ d3 := fun heq => h02 (by
    have := congrArg oppositeDart heq
    simpa [d1, d3, oppositeDart] using this)
  -- Since there are only 4 darts in Dart 2, every dart is one of d0, d1, d2, d3!
  have hall4 : ∀ d : Dart 2, d = d0 ∨ d = d1 ∨ d = d2 ∨ d = d3 := by
    intro d
    by_contra hnone
    push_neg at hnone
    have hsub : ({d0, d1, d2, d3, d} : Finset (Dart 2)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, hnone.1.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, hnone.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [h23, hnone.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hnone.2.2.2.symm]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({d0, d1, d2, d3, d} : Finset (Dart 2))
    have hcard4 : Fintype.card (Dart 2) = 4 := by decide
    omega
  -- What can σ d2 be? Not d2 (hne_self), not d3 (loopless, since d2 and d3 are opposite!).
  -- If σ d2 = d1, then σ d1 cannot be d1 (hne_self), not d2 (σ d0 = d2), not d0 (else σ d3 = d3!),
  -- so σ d1 = d3 and σ d3 = d0 ⇒ σ is a 4-cycle ⇒ V = 1, contradicting loopless!
  -- Therefore σ d2 = d0, and hence σ d1 = d3 and σ d3 = d1!
  have hσ2 : σ d2 = d0 := by
    rcases hall4 (σ d2) with h20 | h21 | h22 | h23'
    · exact h20
    · exfalso
      have hsm : SameOrb σ d0 d1 := ⟨2, by show σ (σ r) = d1; exact h21⟩
      rcases r with ⟨e, b⟩; cases b
      · exact hloop e hsm
      · exact hloop e (sameOrb_symm hsm)
    · exact absurd h22 (hne_self d2)
    · exfalso
      have hsm : SameOrb σ d2 d3 := ⟨1, h23'⟩
      rcases hd2 : σ r with ⟨e, b⟩
      have hsm' : SameOrb σ (e, b) (e, !b) := by simpa [d2, d3, hd2, oppositeDart] using hsm
      cases b
      · exact hloop e hsm'
      · exact hloop e (sameOrb_symm hsm')
  have hσ1 : σ d1 = d3 := by
    rcases hall4 (σ d1) with h10 | h11 | h12' | h13'
    · exact absurd (σ.injective (h10.trans hσ2.symm)) h12
    · exact absurd h11 (hne_self d1)
    · exact absurd (σ.injective h12') h01.symm
    · exact h13'
  have hσ3 : σ d3 = d1 := by
    rcases hall4 (σ d3) with h30 | h31 | h32 | h33
    · exact absurd (σ.injective (h30.trans hσ2.symm)) h23.symm
    · exact h31
    · exact absurd (σ.injective h32) h03.symm
    · exact absurd h33 (hne_self d3)
  -- Explicit isomorphism f mapping d0 ↦ 0, d1 ↦ 1, d2 ↦ 2, d3 ↦ 3!
  let c0 : Dart 2 := (⟨0, by decide⟩, false)
  let c1 : Dart 2 := (⟨0, by decide⟩, true)
  let c2 : Dart 2 := (⟨1, by decide⟩, false)
  let c3 : Dart 2 := (⟨1, by decide⟩, true)
  have hσ0_0 : σ₀ c0 = c2 := dartCode_injective (by rw [h₀.2 c0]; decide)
  have hσ0_1 : σ₀ c1 = c3 := dartCode_injective (by rw [h₀.2 c1]; decide)
  have hσ0_2 : σ₀ c2 = c0 := dartCode_injective (by rw [h₀.2 c2]; decide)
  have hσ0_3 : σ₀ c3 = c1 := dartCode_injective (by rw [h₀.2 c3]; decide)
  have hc01 : c0 ≠ c1 := by decide
  have hc02 : c0 ≠ c2 := by decide
  have hc03 : c0 ≠ c3 := by decide
  have hc12 : c1 ≠ c2 := by decide
  have hc13 : c1 ≠ c3 := by decide
  have hc23 : c2 ≠ c3 := by decide
  have hopp0 : oppositeDart d0 = d1 := rfl
  have hopp1 : oppositeDart d1 = d0 := by rcases r with ⟨e, b⟩; cases b <;> rfl
  have hopp2 : oppositeDart d2 = d3 := rfl
  have hopp3 : oppositeDart d3 = d2 := by rcases hd2 : σ r with ⟨e, b⟩; cases b <;> simp [d2, d3, hd2, oppositeDart]
  let f : Equiv.Perm (Dart 2) :=
    { toFun := fun d => if d = d0 then c0 else if d = d1 then c1 else if d = d2 then c2 else c3
      invFun := fun c => if c = c0 then d0 else if c = c1 then d1 else if c = c2 then d2 else d3
      left_inv := fun d => by
        rcases hall4 d with hd | hd | hd | hd <;> rw [hd] <;>
          simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
            h12.symm, h13.symm, h23.symm, hc01, hc02, hc03, hc12, hc13, hc23,
            hc01.symm, hc02.symm, hc03.symm, hc12.symm, hc13.symm, hc23.symm]
      right_inv := fun c => by
        rcases c with ⟨⟨v, hv⟩, b⟩
        interval_cases v <;> cases b <;>
          simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
            h12.symm, h13.symm, h23.symm, c0, c1, c2, c3] }
  refine ⟨f, ?_, ?_, ?_⟩
  · intro d
    rcases hall4 d with hd | hd | hd | hd <;> rw [hd]
    · rw [hopp0]; simp [f, h01, h01.symm, c0, c1, oppositeDart]
    · rw [hopp1]; simp [f, h01, h01.symm, c0, c1, oppositeDart]
    · rw [hopp2]
      simp [f, h02, h03, h12, h13, h23, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
        c2, c3, oppositeDart]
    · rw [hopp3]
      simp [f, h02, h03, h12, h13, h23, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
        c2, c3, oppositeDart]
  · intro d
    rcases hall4 d with hd | hd | hd | hd <;> rw [hd]
    · change f d2 = σ₀ (f d0)
      simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, hσ0_0]
    · rw [hσ1]
      simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, hσ0_1]
    · rw [hσ2]
      simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, hσ0_2]
    · rw [hσ3]
      simp [f, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, hσ0_3]
  · simp [f, c0, dartOfCode]

/-- **Inductive completeness step**: if every `RootedPNS E` (`2 ≤ E`) is `RootedIso` to an entry
of `src`, and `checkStep E src dst wit = true`, then every `RootedPNS (E + 1)` is `RootedIso` to
an entry of `dst`. -/
theorem level_complete_step {E : ℕ} (hE : 2 ≤ E)
    {src dst : List (List ℕ × ℕ)} {wit : List (List (ℕ × ℕ))}
    {srcPerm : ∀ p ∈ src, Equiv.Perm (Dart E)}
    {dstPerm : ∀ p ∈ dst, Equiv.Perm (Dart (E + 1))}
    (hsrc_rep : ∀ p (hp : p ∈ src), TableRepresents p.1 (srcPerm p hp) ∧ p.2 < 2 * E)
    (hdst_rep : ∀ p (hp : p ∈ dst), TableRepresents p.1 (dstPerm p hp) ∧ p.2 < 2 * (E + 1))
    (hsrc_comp : ∀ (τ : Equiv.Perm (Dart E)), PlanarNonsep τ → ∀ r : Dart E,
      ∃ p, ∃ hp : p ∈ src, RootedIso (τ, r) (srcPerm p hp, dartOfCode (by omega) p.2))
    (hchk : checkStep E src dst wit = true)
    (σ : Equiv.Perm (Dart (E + 1))) (hσ : PlanarNonsep σ) (r : Dart (E + 1)) :
    ∃ p, ∃ hp : p ∈ dst, RootedIso (σ, r) (dstPerm p hp, dartOfCode (Nat.succ_pos E) p.2) := by
  -- 1. Relabel root r to lastDart0 E
  obtain ⟨f₀, hf₀, hiso₀⟩ := relabel_root_to_lastDart0 σ r
  set σ₁ := f₀ * σ * f₀⁻¹
  have hσ₁ : PlanarNonsep σ₁ := planarNonsep_conj (Nat.succ_pos E) hf₀ hσ
  -- Helper: handle any σ₂ with PlanarNonsep σ₂ and PlanarNonsep (delLast σ₂)
  have hhandle : ∀ (σ₂ : Equiv.Perm (Dart (E + 1))),
      PlanarNonsep σ₂ → PlanarNonsep (delLast σ₂) →
      (∃ p, ∃ hp : p ∈ dst,
        RootedIso (σ₂, lastDart0 E) (dstPerm p hp, dartOfCode (Nat.succ_pos E) p.2)) ∧
      (∃ p, ∃ hp : p ∈ dst,
        RootedIso (dualPerm σ₂, lastDart0 E) (dstPerm p hp, dartOfCode (Nat.succ_pos E) p.2)) := by
    intro σ₂ h₂ hdel₂
    obtain ⟨_, _, _, a, b, _, _, hab, hface_ab, hrec⟩ := delLast_basic hE h₂
    obtain ⟨q, hq_mem, ⟨g, hg_comm, hg_τ, hg_r⟩⟩ := hsrc_comp (delLast σ₂) hdel₂ a
    obtain ⟨hq_rep, hq_r_lt⟩ := hsrc_rep q hq_mem
    -- Extract checkParentRow for q from checkStep
    simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hlen_sw, hall_sw⟩ := hchk
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hq_mem
    have hidx_w : idx < wit.length := by omega
    have hzip_mem : (q, wit[idx]'hidx_w) ∈ src.zip wit := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidx_lt, hidx_w], by simp [hidx_eq]⟩
    have hrow_ok : checkParentRow E q.1 q.2 dst (wit[idx]'hidx_w) = true :=
      List.all_eq_true.1 hall_sw _ hzip_mem
    have hgb_ne : g b ≠ dartOfCode (by omega) q.2 := by
      have hgr : g a = dartOfCode (by omega) q.2 := hg_r
      rw [← hgr]; exact fun heq => hab.symm (g.injective heq)
    have hgb_face : ∃ k : ℕ, (facePerm (srcPerm q hq_mem))^[k] (dartOfCode (by omega) q.2) = g b := by
      have hgr : g a = dartOfCode (by omega) q.2 := hg_r
      rw [← hgr]
      exact rootedIso_facePerm_sameOrb hg_comm hg_τ hface_ab
    obtain ⟨⟨p1, hp1, hiso1⟩, ⟨p2, hp2, hiso2⟩⟩ :=
      checkParentRow_sound hq_rep hq_r_lt hdst_rep hrow_ok (g b) hgb_ne hgb_face
    have hins_iso : RootedIso (σ₂, lastDart0 E)
        (insEdgePerm (srcPerm q hq_mem) (dartOfCode (by omega) q.2) (g b), lastDart0 E) := by
      have htmp := rootedIso_insEdgePerm hg_comm hg_τ hg_r b
      rwa [hrec] at htmp
    exact ⟨⟨p1, hp1, RootedIso.trans hins_iso hiso1⟩,
      ⟨p2, hp2, RootedIso.trans (rootedIso_dualPerm hins_iso) hiso2⟩⟩
  -- 2. Apply deletion–contraction dichotomy to σ₁!
  rcases del_or_dual_del_planarNonsep hE hσ₁ with hdel | hdual_del
  · obtain ⟨⟨p, hp, hiso⟩, _⟩ := hhandle σ₁ hσ₁ hdel
    exact ⟨p, hp, RootedIso.trans hiso₀ hiso⟩
  · have hσ₁d : PlanarNonsep (dualPerm σ₁) := dualPerm_preserves_planarNonsep (by omega) hσ₁
    obtain ⟨_, ⟨p, hp, hiso⟩⟩ := hhandle (dualPerm σ₁) hσ₁d hdual_del
    have hdd : dualPerm (dualPerm σ₁) = σ₁ := by
      refine Equiv.ext fun ⟨e, b⟩ => ?_; simp [dualPerm, oppositeDart]
    rw [hdd] at hiso
    exact ⟨p, hp, RootedIso.trans hiso₀ hiso⟩

end Tutte
end KnotVolume

