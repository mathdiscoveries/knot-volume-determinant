/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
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
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-!
# Palomar Challenge: Volume--Determinant Inequality for Alternating Hyperbolic Knots with 7 or 8 Twist Regions (>= 17 Crossings)
Standalone Palomar challenge specification exposing the public definitions and all 16 compared
theorems of `KnotVolume` (the 8 original headline theorems preserved unchanged plus
`tutteCountSeven`, `tutteCountEight`, the 4 Tutte-free restatements,
`prop_t8_terminal_reduction`, and `paper_thm2_tj8_composed`) with zero proof-helper
leakage and zero tactic blocks inside definitions.
-/
@[expose] public section
namespace KnotVolume
open Finset
/-! ### Core Combinatorial and Analytic Definitions (`DefsAndMaps`) -/
inductive EdgeLabel where
  | bundle
  | path
  deriving DecidableEq, Repr
def isActiveBool {E : Type*} [DecidableEq E] (s : E → EdgeLabel) (T : Finset E) (e : E) : Bool :=
  match s e with
  | .bundle => decide (e ∈ T)
  | .path => decide (e ∉ T)
def activeSet {E : Type*} [Fintype E] [DecidableEq E] (s : E → EdgeLabel) (T : Finset E) : Finset E := Finset.univ.filter (fun e => isActiveBool s T e = true)
def treeTermNat {E : Type*} [Fintype E] [DecidableEq E] (s : E → EdgeLabel) (a : E → ℕ) (T : Finset E) : ℕ := ∏ e ∈ activeSet s T, a e
def weightedTauNat {E : Type*} [Fintype E] [DecidableEq E] (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) : ℕ := ∑ T ∈ trees, treeTermNat s a T
def treeTermReal {E : Type*} [Fintype E] [DecidableEq E] (s : E → EdgeLabel) (a : E → ℝ) (T : Finset E) : ℝ := ∏ e ∈ activeSet s T, a e
def weightedTauReal {E : Type*} [Fintype E] [DecidableEq E] (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℝ) : ℝ := ∑ T ∈ trees, treeTermReal s a T
structure FinMultigraph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n
def FinMultigraph.IsLoopless {n m : ℕ} (H : FinMultigraph n m) : Prop := ∀ e : Fin m, (H.endpoints e).1 ≠ (H.endpoints e).2
def FinMultigraph.adjOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) (u v : Fin n) : Prop := ∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨ ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u)
def FinMultigraph.ConnectedOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop := ∀ u v : Fin n, Relation.ReflTransGen (H.adjOn T) u v
def FinMultigraph.HasNoBridges {n m : ℕ} (H : FinMultigraph n m) : Prop := ∀ e : Fin m, H.ConnectedOn (Finset.univ.erase e)
def FinMultigraph.IsSpanningTree {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop := T.card + 1 = n ∧ H.ConnectedOn T
def FinMultigraph.adjOnBool {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) (u v : Fin n) : Bool := decide (∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨ ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u))
def FinMultigraph.reachSet {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (v₀ : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v₀}
  | k + 1 =>
      let prev := H.reachSet T v₀ k
      prev ∪ Finset.univ.filter (fun v => ∃ u ∈ prev, H.adjOnBool T u v = true)
def FinMultigraph.isConnectedBool {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => decide (H.reachSet T ⟨0, Nat.zero_lt_succ _⟩ (n) = Finset.univ)
def FinMultigraph.spanningTrees {n m : ℕ} (H : FinMultigraph n m) : Finset (Finset (Fin m)) :=
  match n with
  | 0 => ∅
  | k + 1 => (Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter (fun T => H.isConnectedBool T = true)
abbrev Dart (m : ℕ) := Fin m × Bool
def oppositeDart {m : ℕ} (d : Dart m) : Dart m := (d.1, !d.2)
structure RotationSystem (n m : ℕ) where
  edges : Fin m → Fin n × Fin n
  rot : Fin n → List (Dart m)
def RotationSystem.toMultigraph {n m : ℕ} (R : RotationSystem n m) : FinMultigraph n m := ⟨R.edges⟩
def cyclicNext? {α : Type*} [DecidableEq α] (cyc : List α) (d : α) : Option α :=
  match cyc with
  | [] => none
  | hd :: _ =>
    let rec go : List α → Option α
      | [] => none
      | [x] => if x = d then some hd else none
      | x :: y :: rest => if x = d then some y else go (y :: rest)
    go cyc
def RotationSystem.sigmaDart {n m : ℕ} (R : RotationSystem n m) (d : Dart m) : Dart m :=
  let v := if d.2 then (R.edges d.1).2 else (R.edges d.1).1
  (cyclicNext? (R.rot v) d).getD d
def RotationSystem.faceNext {n m : ℕ} (R : RotationSystem n m) (d : Dart m) : Dart m := R.sigmaDart (oppositeDart d)
def RotationSystem.traceOrbit {n m : ℕ} (R : RotationSystem n m) (start : Dart m) :
    ℕ → Dart m → List (Dart m) → List (Dart m)
  | 0, _, acc => acc.reverse
  | fuel + 1, cur, acc =>
      let acc' := cur :: acc
      let nxt := R.faceNext cur
      if nxt = start then acc'.reverse
      else R.traceOrbit start fuel nxt acc'
def allDarts (m : ℕ) : List (Dart m) := (List.finRange m).flatMap (fun e => [(e, false), (e, true)])
def RotationSystem.traceFaces {n m : ℕ} (R : RotationSystem n m) : List (List (Dart m)) :=
  let rec go : List (Dart m) → List (Dart m) → List (List (Dart m)) → List (List (Dart m))
    | [], _, faces => faces.reverse
    | d :: ds, seen, faces =>
        if d ∈ seen then go ds seen faces
        else
          let orb := R.traceOrbit d (2 * m + 1) d []
          go ds (orb ++ seen) (orb :: faces)
  go (allDarts m) [] []
def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys
def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)
def RotationSystem.vertexDegrees {n m : ℕ} (R : RotationSystem n m) : List ℕ := sortNatList ((List.finRange n).map (fun v => (R.rot v).length))
def RotationSystem.faceSizes {n m : ℕ} (R : RotationSystem n m) : List ℕ := sortNatList (R.traceFaces.map List.length)
def isCyclicShift {α : Type*} [DecidableEq α] (xs ys : List α) : Bool :=
  if xs.length != ys.length then false
  else
    let k := ys.length
    (List.range k).any (fun shift => xs == ys.drop shift ++ ys.take shift)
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
noncomputable def bcbWeightCons (v3 v8 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => v8
  | 2 => 6 * v3
  | 3 => (7855 : ℝ) / 1000
  | 4 => (92376 : ℝ) / 10000
  | _ + 5 => 10 * v3
noncomputable def bcbCutCons (v3 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (154971 : ℝ) / 10000
  | 2 => 11 * v3
  | 3 => (10087 : ℝ) / 1000
  | 4 => (102872 : ℝ) / 10000
  | _ + 5 => (12110 : ℝ) / 1000
noncomputable def bcbWeightPrint (v3 v8 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => v8
  | 2 => 6 * v3
  | 3 => (78549 : ℝ) / 10000
  | 4 => (92375 : ℝ) / 10000
  | _ + 5 => 10 * v3
noncomputable def bcbCutPrint (v3 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (154972 : ℝ) / 10000
  | 2 => 11 * v3
  | 3 => (10088 : ℝ) / 1000
  | 4 => (102873 : ℝ) / 10000
  | _ + 5 => (12111 : ℝ) / 1000
def maxTwist {E : Type*} [Fintype E] (a : E → ℕ) : ℕ := Finset.univ.sup a
noncomputable def bcbUpper {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ := (∑ e : E, bcbWeightCons v3 v8 (a e)) - bcbCutCons v3 (maxTwist a)
noncomputable def bcbPrinted {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ := (∑ e : E, bcbWeightPrint v3 v8 (a e)) - bcbCutPrint v3 (maxTwist a)
noncomputable def nerveBound (G : ℝ) (t D : ℕ) : ℝ := 2 * ((6 * t - 2 - D : ℤ) : ℝ) * G
/-! ### Tau Bounds and Critical-Cell Lowering (`TauBounds`, `CriticalLowering`) -/
section GenericEdges
variable {E : Type*} [Fintype E] [DecidableEq E]
def edgeActiveCount (trees : Finset (Finset E)) (s : E → EdgeLabel) (e : E) : ℕ := (trees.filter (fun T => e ∈ activeSet s T)).card
def activeCountClass (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E) (k : ℕ) : Finset (Finset E) := trees.filter (fun T => (activeSet s T ∩ F).card = k)
noncomputable def boundAReal (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E) (a : E → ℝ) : ℝ := (trees.card : ℝ) * ∏ e ∈ F, (a e) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ))
noncomputable def boundBReal (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E) (a : E → ℝ) : ℝ := ∑ k ∈ trees.image (fun T => (activeSet s T ∩ F).card), boundAReal (activeCountClass trees s F k) s F a
def coeffActiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ := ∑ T ∈ trees.filter (fun T => e ∈ activeSet s T), ∏ e' ∈ (activeSet s T).erase e, a e'
def coeffInactiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ := ∑ T ∈ trees.filter (fun T => e ∉ activeSet s T), ∏ e' ∈ activeSet s T, a e'
def MatchesPart (S₁ : Finset E) (a : E → ℕ) : Prop := (∀ e ∈ S₁, a e = 1) ∧ (∀ e ∈ S₁ᶜ, 2 ≤ a e)
def IsCriticalCell (cMin : ℕ) (S₁ : Finset E) (a : E → ℕ) : Prop := MatchesPart S₁ a ∧ cMin ≤ ∑ e : E, a e ∧ ((∀ e ∈ S₁ᶜ, a e ≤ 5) ∨ ∑ e : E, a e = cMin)
end GenericEdges
/-! ### Plane Maps, Polyhedron Hemisphere Edges, and Tait Data (`PlaneMaps`) -/
section PlaneMapDefs
variable {E : ℕ}
def dartCode (d : Dart E) : ℕ := 2 * d.1.val + d.2.toNat
def iterN (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => iterN g n (g x)
def alphaPerm (E : ℕ) : Equiv.Perm (Dart E) := ⟨oppositeDart, oppositeDart, fun ⟨_, b⟩ => Prod.ext rfl (Bool.not_not b), fun ⟨_, b⟩ => Prod.ext rfl (Bool.not_not b)⟩
def facePerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ * alphaPerm E
def orbitMinAux (g : Dart E → Dart E) : ℕ → Dart E → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => orbitMinAux g n (g x) (min acc (dartCode x))
def orbitLabel (g : Dart E → Dart E) (d : Dart E) : ℕ := orbitMinAux g (2 * E) d (dartCode d)
def vertexOf (σ : Equiv.Perm (Dart E)) (d : Dart E) : ℕ := orbitLabel σ d
def faceOf (σ : Equiv.Perm (Dart E)) (d : Dart E) : ℕ := orbitLabel (facePerm σ) d
def vertexIds (σ : Equiv.Perm (Dart E)) : List ℕ := ((allDarts E).filter fun d => vertexOf σ d == dartCode d).map dartCode
def faceIds (σ : Equiv.Perm (Dart E)) : List ℕ := ((allDarts E).filter fun d => faceOf σ d == dartCode d).map dartCode
def numVertices (σ : Equiv.Perm (Dart E)) : ℕ := (vertexIds σ).length
def numFaces (σ : Equiv.Perm (Dart E)) : ℕ := (faceIds σ).length
def dartReachStep (σ : Equiv.Perm (Dart E)) (m : ℕ) : ℕ := (allDarts E).foldl (fun acc d => if m.testBit (dartCode d) then acc ||| 1 <<< dartCode (σ d) ||| 1 <<< dartCode (oppositeDart d) else acc) m
def isDartConnected (σ : Equiv.Perm (Dart E)) : Bool := iterN (dartReachStep σ) (2 * E) 1 == 2 ^ (2 * E) - 1
def vertexReachStep (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m : ℕ) : ℕ := (List.finRange E).foldl (fun acc e => if ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true))) then acc ||| 1 <<< vertexOf σ (e, false) ||| 1 <<< vertexOf σ (e, true) else acc) m
def connectsVertices (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (vs : List ℕ) : Bool :=
  List.casesOn vs true fun u _ =>
    let m := iterN (vertexReachStep σ ok) (2 * E) (1 <<< u)
    vs.all fun v => m.testBit v
def isLoopless (σ : Equiv.Perm (Dart E)) : Bool := (List.finRange E).all fun e => vertexOf σ (e, false) != vertexOf σ (e, true)
def hasNoCutVertex (σ : Equiv.Perm (Dart E)) : Bool := (vertexIds σ).all fun v => connectsVertices σ (fun e => vertexOf σ (e, false) != v && vertexOf σ (e, true) != v) ((vertexIds σ).filter (· != v))
def isPlanarNonsepB (σ : Equiv.Perm (Dart E)) : Bool := isDartConnected σ && numVertices σ + numFaces σ == E + 2 && isLoopless σ && hasNoCutVertex σ
def PlanarNonsep (σ : Equiv.Perm (Dart E)) : Prop := isPlanarNonsepB σ = true
def mapTrees (σ : Equiv.Perm (Dart E)) : Finset (Finset (Fin E)) := (Finset.univ : Finset (Finset (Fin E))).filter fun T => T.card + 1 = numVertices σ ∧ connectsVertices σ (fun e => decide (e ∈ T)) (vertexIds σ) = true
def CommutesAlpha (f : Equiv.Perm (Dart E)) : Prop := ∀ d, f (oppositeDart d) = oppositeDart (f d)
def RootedIso (x y : Equiv.Perm (Dart E) × Dart E) : Prop := ∃ f : Equiv.Perm (Dart E), CommutesAlpha f ∧ (∀ d, f (x.1 d) = y.1 (f d)) ∧ f x.2 = y.2
def dualPerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ * alphaPerm E
def mirrorPerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ⁻¹
def classOp (op : ℕ) (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) :=
  match op with
  | 0 => σ
  | 1 => dualPerm σ
  | 2 => mirrorPerm σ
  | _ => mirrorPerm (dualPerm σ)
def faceNode (E : ℕ) (f : ℕ) : ℕ := 2 * E + f
def diagonalOf (σ : Equiv.Perm (Dart E)) (bundleSide : Bool) (e : Fin E) : ℕ × ℕ := if bundleSide then (vertexOf σ (e, false), vertexOf σ (e, true)) else (faceNode E (faceOf σ (e, false)), faceNode E (faceOf σ (e, true)))
def nerveEdges (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) : List (ℕ × ℕ) := (allDarts E).map (fun d => (vertexOf σ d, faceNode E (faceOf σ d))) ++ (List.finRange E).map fun e => diagonalOf σ (diag e) e
def nerveDeg (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (x : ℕ) : ℕ := ((nerveEdges σ diag).filter fun uv => uv.1 == x).length + ((nerveEdges σ diag).filter fun uv => uv.2 == x).length
abbrev NerveEdgeId (E : ℕ) := Dart E ⊕ Fin E
def nerveEdgeEndpoints (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) :
    NerveEdgeId E → ℕ × ℕ
  | .inl d => (vertexOf σ d, faceNode E (faceOf σ d))
  | .inr e => diagonalOf σ (diag e) e
abbrev DarkTri (E : ℕ) := Dart E
def darkTriVerts (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (τ : DarkTri E) :
    Fin 3 → NerveEdgeId E
  | 0 => .inr τ.1
  | 1 => .inl τ
  | 2 => .inl (if diag τ.1 then σ (oppositeDart τ) else σ τ)
abbrev PolyEdge (E : ℕ) := DarkTri E × Fin 3
def polyEdgeWhiteFace (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (p : PolyEdge E) : ℕ :=
  match p.2 with
  | 0 => if diag p.1.1 then faceNode E (faceOf σ p.1) else vertexOf σ p.1
  | 1 =>
      if diag p.1.1 then vertexOf σ (oppositeDart p.1)
      else faceNode E (faceOf σ (oppositeDart p.1))
  | 2 => if diag p.1.1 then vertexOf σ p.1 else faceNode E (faceOf σ p.1)
def memDarkTri (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (vStar : NerveEdgeId E) (τ : DarkTri E) : Bool := darkTriVerts σ diag τ 0 == vStar || darkTriVerts σ diag τ 1 == vStar || darkTriVerts σ diag τ 2 == vStar
def hemisphereEdges (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (vStar : NerveEdgeId E) : Finset (PolyEdge E) := Finset.univ.filter fun p => memDarkTri σ diag vStar p.1 = false ∧ polyEdgeWhiteFace σ diag p ≠ (nerveEdgeEndpoints σ diag vStar).1 ∧ polyEdgeWhiteFace σ diag p ≠ (nerveEdgeEndpoints σ diag vStar).2
structure TaitDatum (E : ℕ) where
  σ : Equiv.Perm (Dart E)
  lab : Fin E → EdgeLabel
  size : Fin E → ℕ
namespace TaitDatum
def crossings (X : TaitDatum E) : ℕ := ∑ e, X.size e
def tau (X : TaitDatum E) : ℕ := weightedTauNat (mapTrees X.σ) X.lab X.size
def relabel (f : Equiv.Perm (Dart E)) (X : TaitDatum E) : TaitDatum E where
  σ := f * X.σ * f⁻¹
  lab := fun e => X.lab (f⁻¹ (e, false)).1
  size := fun e => X.size (f⁻¹ (e, false)).1
def dualLabel (l : EdgeLabel) (k : ℕ) : EdgeLabel := if k = 1 then .bundle else EdgeLabel.casesOn l .path .bundle
def dual (X : TaitDatum E) : TaitDatum E where
  σ := dualPerm X.σ
  lab := fun e => dualLabel (X.lab e) (X.size e)
  size := X.size
def mirror (X : TaitDatum E) : TaitDatum E where
  σ := mirrorPerm X.σ
  lab := X.lab
  size := X.size
end TaitDatum
def canBundle (s : Fin E → EdgeLabel) (ones : Fin E → Bool) (e : Fin E) : Bool := decide (s e = .bundle) || ones e
def canPath (s : Fin E → EdgeLabel) (ones : Fin E → Bool) (e : Fin E) : Bool := decide (s e = .path) || ones e
def twistReduced (σ : Equiv.Perm (Dart E)) (s : Fin E → EdgeLabel) (ones : Fin E → Bool) : Bool := (List.finRange E).all fun e => (List.finRange E).all fun f => e == f || !((canBundle s ones e && canBundle s ones f && (diagonalOf σ true e == diagonalOf σ true f || diagonalOf σ true e == (diagonalOf σ true f).swap)) || (canPath s ones e && canPath s ones f && (diagonalOf σ false e == diagonalOf σ false f || diagonalOf σ false e == (diagonalOf σ false f).swap)))
def CompatibleDiag (X : TaitDatum E) (diag : Fin E → Bool) : Prop := ∀ e, X.size e ≠ 1 → diag e = decide (X.lab e = .bundle)
inductive EdgeState where
  | cross
  | del
  | con
  deriving DecidableEq, Repr
def edgeStateOf (X : TaitDatum E) (e : Fin E) : EdgeState := if X.size e % 2 = 1 then .cross else EdgeLabel.casesOn (X.lab e) .del .con
def strandCode (p : Dart E × Bool) : ℕ := 2 * dartCode p.1 + p.2.toNat
def allStrands (E : ℕ) : List (Dart E × Bool) := (allDarts E).flatMap fun d => [(d, false), (d, true)]
def medialCornerInv (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E × Bool) where
  toFun p := if p.2 then (σ p.1, false) else (σ⁻¹ p.1, true)
  invFun p := if p.2 then (σ p.1, false) else (σ⁻¹ p.1, true)
  left_inv := fun ⟨d, b⟩ =>
    Bool.casesOn b (Prod.ext (σ.apply_symm_apply d) rfl) (Prod.ext (σ.symm_apply_apply d) rfl)
  right_inv := fun ⟨d, b⟩ =>
    Bool.casesOn b (Prod.ext (σ.apply_symm_apply d) rfl) (Prod.ext (σ.symm_apply_apply d) rfl)
def medialEdgeInv (st : Fin E → EdgeState) : Equiv.Perm (Dart E × Bool) where
  toFun p := ((p.1.1, match st p.1.1 with | .del => p.1.2 | _ => !p.1.2), match st p.1.1 with | .cross => p.2 | _ => !p.2)
  invFun p := ((p.1.1, match st p.1.1 with | .del => p.1.2 | _ => !p.1.2), match st p.1.1 with | .cross => p.2 | _ => !p.2)
  left_inv := fun ⟨⟨e, b⟩, s⟩ =>
    EdgeState.casesOn (motive := fun x =>
      (((e, match x with | .del => (match x with | .del => b | _ => !b) | _ => !(match x with | .del => b | _ => !b)),
        match x with | .cross => (match x with | .cross => s | _ => !s) | _ => !(match x with | .cross => s | _ => !s)) : Dart E × Bool) = ((e, b), s))
      (st e) (Prod.ext (Prod.ext rfl (Bool.not_not b)) rfl) (Prod.ext rfl (Bool.not_not s)) (Prod.ext (Prod.ext rfl (Bool.not_not b)) (Bool.not_not s))
  right_inv := fun ⟨⟨e, b⟩, s⟩ =>
    EdgeState.casesOn (motive := fun x =>
      (((e, match x with | .del => (match x with | .del => b | _ => !b) | _ => !(match x with | .del => b | _ => !b)),
        match x with | .cross => (match x with | .cross => s | _ => !s) | _ => !(match x with | .cross => s | _ => !s)) : Dart E × Bool) = ((e, b), s))
      (st e) (Prod.ext (Prod.ext rfl (Bool.not_not b)) rfl) (Prod.ext rfl (Bool.not_not s)) (Prod.ext (Prod.ext rfl (Bool.not_not b)) (Bool.not_not s))
def medialPerm (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) : Equiv.Perm (Dart E × Bool) := medialCornerInv σ * medialEdgeInv st
def strandOrbitMinAux (g : Dart E × Bool → Dart E × Bool) :
    ℕ → Dart E × Bool → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => strandOrbitMinAux g n (g x) (min acc (strandCode x))
def strandOrbitLabel (g : Dart E × Bool → Dart E × Bool) (p : Dart E × Bool) : ℕ := strandOrbitMinAux g (4 * E) p (strandCode p)
def medialOrbitCount (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) : ℕ := ((allStrands E).filter fun p => strandOrbitLabel (medialPerm σ st) p == strandCode p).length
def linkComponentCount (X : TaitDatum E) : ℕ := medialOrbitCount X.σ (edgeStateOf X) / 2
end PlaneMapDefs
/-! ### Transcendental Constants and Nerve Bound (`ConstantsAndNerve`) -/
noncomputable def catalanG : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (((2 : ℕ) : ℝ) * (k : ℝ) + 1) ^ 2)
noncomputable def v8 : ℝ := 4 * catalanG
noncomputable def v3 : ℝ := (Real.sqrt 3 / ((2 : ℕ) : ℝ)) * ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + ((2 : ℕ) : ℝ)) ^ 2)
structure NervePolyhedronHyp {t : ℕ} (vol : ℝ) (σ : Equiv.Perm (Dart t))
    (diag : Fin t → Bool) (vStar : NerveEdgeId t) (Λ : ℝ → ℝ) : Prop where
  exists_polyhedron :
    ∃ (volP : ℝ) (θ : PolyEdge t → ℝ),
      vol < 2 * volP ∧
      (∀ p ∈ hemisphereEdges σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
      volP ≤ ∑ p ∈ hemisphereEdges σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p))
noncomputable def nerveThreshold (t D : ℕ) : ℕ := Nat.floor (Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi))
/-! ### Tutte Counts and Residual Witnesses (`TutteAndWitnesses`) -/
def tutteRooted (E : ℕ) : ℕ := 2 * (3 * E - 3).factorial / (E.factorial * (2 * E - 1).factorial)
def bondGraph (t : ℕ) : FinMultigraph 2 t := ⟨fun _ => (0, 1)⟩
def bond7Sizes : Fin 7 → ℕ := ![5, 2, 2, 2, 2, 2, 2]
def bond8Sizes : Fin 8 → ℕ := ![3, 2, 2, 2, 2, 2, 2, 2]
def mapE7_21 : RotationSystem 5 7 where
  edges := ![(0, 4), (0, 1), (2, 1), (3, 2), (4, 3), (0, 2), (1, 3)]
  rot := ![ [(5, false), (0, false), (1, false)], [(1, true), (6, false), (2, true)],
    [(3, true), (5, true), (2, false)], [(6, true), (4, true), (3, false)], [(0, true), (4, false)] ]
def labE7_ppppbpp : Fin 7 → EdgeLabel := ![.path, .path, .path, .path, .bundle, .path, .path]
def labE7_bbppppp : Fin 7 → EdgeLabel := ![.bundle, .bundle, .path, .path, .path, .path, .path]
def mapE8_76 : RotationSystem 6 8 where
  edges := ![(0, 5), (0, 1), (2, 1), (3, 2), (4, 3), (5, 4), (0, 2), (1, 4)]
  rot := ![ [(6, false), (0, false), (1, false)], [(1, true), (7, false), (2, true)],
    [(3, true), (6, true), (2, false)], [(4, true), (3, false)],
    [(7, true), (5, true), (4, false)], [(0, true), (5, false)] ]
def labE8_ppppbbpp : Fin 8 → EdgeLabel := ![.path, .path, .path, .path, .bundle, .bundle, .path, .path]
def sigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]
def edgeSigmaE8_76 : Fin 8 → Fin 8 := ![3, 2, 1, 0, 5, 4, 6, 7]
def flipSigmaE8_76 : Fin 8 → Bool := ![true, false, false, true, true, true, true, false]
def badSigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]
def sizesE8_76_U : Fin 8 → ℕ := ![4, 6, 4, 6, 2, 2, 3, 7]
def sizesE8_76_W : Fin 8 → ℕ := ![6, 4, 6, 4, 2, 2, 3, 7]
def cert14E8_76_scaled : List (ℕ × ℕ) := [ (34068064137825340, 34068064139944750), (34068064137835610, 34068064139934480), (34068064114156350, 34068064163613730), (34068064135078230, 34068064142691846), (34068064122457436, 34068064155312640), (34068064138782110, 34068064138987970), (34068064138163150, 34068064139606946), (34068064138272330, 34068064139497770), (34068064133896996, 34068064143873070), (34068063828723390, 34068064449046666), (34068064115166560, 34068064162603520), (34068064138507320, 34068064139262766), (34068064128856840, 34068064148913250), (34068064138055090, 34068064139714990) ]
def mirrorIntervalE8_76_scaled : ℕ × ℕ := (34068064138668310, 34068064139101770)
/-! ### Twist-Reduced Configurations (`MainTheorems`) -/
structure TwistReducedConfig (t : ℕ) where
  nVerts : ℕ
  nVerts_pos : 0 < nVerts
  H : FinMultigraph nVerts t
  connected : H.ConnectedOn Finset.univ
  loopless : H.IsLoopless
  bridgeless : H.HasNoBridges
  σ : Equiv.Perm (Dart t)
  planar : PlanarNonsep σ
  trees_eq : H.spanningTrees = mapTrees σ
  lab : Fin t → EdgeLabel
  S₁ : Finset (Fin t)
  sizes : Fin t → ℕ
  matchesPart : MatchesPart S₁ sizes
  diag : Fin t → Bool
  compatDiag : ∀ e, e ∉ S₁ → diag e = decide (lab e = .bundle)
  nerveEdge : NerveEdgeId t
def TwistReducedConfig.d₁ {t : ℕ} (cfg : TwistReducedConfig t) : ℕ := nerveDeg cfg.σ cfg.diag (nerveEdgeEndpoints cfg.σ cfg.diag cfg.nerveEdge).1
def TwistReducedConfig.d₂ {t : ℕ} (cfg : TwistReducedConfig t) : ℕ := nerveDeg cfg.σ cfg.diag (nerveEdgeEndpoints cfg.σ cfg.diag cfg.nerveEdge).2
def TwistReducedConfig.tau {t : ℕ} (cfg : TwistReducedConfig t) : ℕ := weightedTauNat cfg.H.spanningTrees cfg.lab cfg.sizes
def TwistReducedConfig.crossings {t : ℕ} (cfg : TwistReducedConfig t) : ℕ := ∑ e : Fin t, cfg.sizes e
def TwistReducedConfig.toTaitDatum {t : ℕ} (cfg : TwistReducedConfig t) : TaitDatum t := ⟨cfg.σ, cfg.lab, cfg.sizes⟩
def CriticalCellDecidedByBounds {t : ℕ} (cfg : TwistReducedConfig t) (a₀ : Fin t → ℕ) : Prop := (∃ σ : Equiv.Perm (Fin t), {x | σ x ≠ x} ⊆ ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧ AntivaryOn (fun e => (edgeActiveCount cfg.H.spanningTrees cfg.lab e : ℝ) / (cfg.H.spanningTrees.card : ℝ)) (fun e => (a₀ (σ e) : ℝ)) ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧ ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) < boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ)) ∨ bcbUpper v3 v8 a₀ < ((2 : ℕ) : ℝ) * Real.pi * Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ))))) ∨ ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) < boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) ∨ bcbUpper v3 v8 a₀ < ((2 : ℕ) : ℝ) * Real.pi * Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ))))
def RowDecidedInExpansion {t : ℕ} (cfg : TwistReducedConfig t) : Prop := ∃ a₁ : Fin t → ℕ, MatchesPart cfg.S₁ a₁ ∧ (∀ e, a₁ e ≤ cfg.sizes e) ∧ (∀ e, a₁ e = cfg.sizes e ∨ (5 ≤ a₁ e ∧ a₁ e < cfg.sizes e)) ∧ (nerveThreshold t (cfg.d₁ + cfg.d₂) < weightedTauNat cfg.H.spanningTrees cfg.lab a₁ ∨ bcbUpper v3 v8 a₁ < ((2 : ℕ) : ℝ) * Real.pi * Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₁ : ℝ))
/-! ### Sweep Namespace Surface (`SweepLists`, `MapCensus7`, `SweepData7`, `SnapPy7`) -/
namespace Sweep
section SweepE
variable {E : ℕ}
def labList (s : Fin E → EdgeLabel) : List Bool := List.ofFn fun e => decide (s e = .bundle)
abbrev RootedPNS (E : ℕ) : Type := {x : Equiv.Perm (Dart E) × Dart E // PlanarNonsep x.1}
def rootedPNSSetoid (E : ℕ) : Setoid (RootedPNS E) where
  r x y := RootedIso x.1 y.1
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => rfl, fun _ => rfl, rfl⟩,
     fun ⟨f, hf, hσ, hr⟩ => ⟨f⁻¹,
       fun d => f.injective ((f.apply_symm_apply (oppositeDart d)).trans ((congrArg oppositeDart (f.apply_symm_apply d).symm).trans (hf (f⁻¹ d)).symm)),
       fun d => f.injective ((f.apply_symm_apply _).trans ((congrArg _ (f.apply_symm_apply d).symm).trans (hσ (f⁻¹ d)).symm)),
       (congrArg (⇑f⁻¹) hr.symm).trans (f.symm_apply_apply _)⟩,
     fun ⟨f, hf, hσ, hr⟩ ⟨g, hg, hσ', hr'⟩ => ⟨g * f,
       fun d => (congrArg g (hf d)).trans (hg (f d)),
       fun d => (congrArg g (hσ d)).trans (hσ' (f d)),
       (congrArg g hr).trans hr'⟩⟩
noncomputable def rootedPNSCount (E : ℕ) : ℕ := Nat.card (Quotient (rootedPNSSetoid E))
end SweepE
noncomputable def rep7Tables : List (List ℕ) := [[2, 12, 0, 5, 7, 3, 9, 4, 11, 6, 13, 8, 1, 10], [2, 10, 12, 5, 7, 13, 9, 4, 11, 6, 1, 8, 0, 3], [2, 10, 12, 5, 7, 3, 9, 13, 11, 6, 1, 8, 0, 4], [2, 8, 12, 5, 7, 11, 9, 4, 1, 6, 0, 13, 10, 3], [2, 10, 12, 5, 7, 3, 9, 4, 11, 13, 1, 8, 0, 6], [12, 8, 10, 5, 13, 11, 9, 4, 1, 6, 0, 3, 2, 7], [2, 13, 10, 5, 7, 11, 9, 4, 1, 6, 12, 3, 0, 8], [2, 8, 10, 5, 7, 3, 9, 13, 1, 6, 0, 12, 11, 4], [2, 8, 12, 5, 7, 3, 9, 11, 1, 6, 0, 13, 10, 4], [12, 8, 10, 5, 13, 3, 9, 11, 1, 6, 0, 4, 2, 7], [2, 8, 10, 5, 12, 11, 9, 4, 13, 6, 0, 3, 7, 1], [12, 8, 10, 5, 7, 3, 13, 11, 1, 6, 0, 4, 2, 9], [2, 8, 10, 5, 7, 3, 9, 11, 1, 13, 12, 4, 0, 6], [12, 8, 10, 5, 7, 11, 13, 4, 1, 6, 0, 3, 2, 9], [2, 8, 10, 12, 7, 3, 13, 11, 1, 6, 0, 4, 5, 9], [2, 8, 10, 5, 12, 11, 13, 4, 1, 6, 0, 3, 7, 9], [10, 6, 8, 5, 13, 9, 1, 4, 0, 3, 2, 12, 11, 7], [2, 6, 12, 5, 7, 3, 1, 11, 0, 10, 9, 13, 8, 4]]
noncomputable def snappy7 : List (ℕ × List Bool × List ℕ × ℕ) := [(14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 3, 3, 2], 25589491), (14, [true, false, false, false, false, false, false], [2, 4, 4, 2, 3, 3, 3], 25610017), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 3, 2], 25598338), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 2, 3], 25598338), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 2, 3, 3], 25849922), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 3, 2], 25513285), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 3, 4, 2], 25645043), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 3, 2, 4], 25633131), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 2, 3, 4], 25872656), (14, [true, false, false, false, false, false, false], [2, 4, 3, 2, 4, 3, 3], 25525258), (14, [true, false, false, false, false, false, false], [2, 4, 3, 2, 3, 4, 3], 25645043), (14, [true, false, false, false, false, false, false], [2, 4, 3, 2, 3, 3, 4], 25633131), (14, [true, false, false, false, false, false, false], [2, 4, 2, 4, 3, 3, 3], 25645040), (14, [true, false, false, false, false, false, false], [2, 4, 2, 3, 3, 3, 4], 25659307), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 3, 2, 3], 25589491), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 3, 4, 2], 25610017), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 3, 2, 4], 25610017), (14, [true, false, false, false, false, false, false], [2, 3, 4, 2, 3, 4, 3], 25589491), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 2, 3], 25513285), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 3, 4, 2], 25633131), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 3, 2, 4], 25645043), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 2, 4, 3], 25872656), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 4, 4, 2], 25525258), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 4, 2, 4], 25525258), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 2, 4, 4], 25849922), (14, [true, false, false, false, false, false, false], [2, 3, 3, 2, 4, 4, 3], 25513285), (14, [true, false, false, false, false, false, false], [2, 3, 3, 2, 3, 4, 4], 25598338), (14, [true, false, false, false, false, false, false], [2, 3, 2, 4, 3, 4, 3], 25659307), (14, [true, false, false, false, false, false, false], [2, 3, 2, 3, 3, 4, 4], 25645040), (14, [true, false, false, false, false, false, false], [2, 2, 4, 4, 3, 3, 3], 25610017), (14, [true, false, false, false, false, false, false], [2, 2, 4, 3, 3, 3, 4], 25589491), (14, [true, false, false, false, false, false, false], [2, 2, 3, 4, 4, 3, 3], 25525258), (14, [true, false, false, false, false, false, false], [2, 2, 3, 4, 3, 4, 3], 25633131), (14, [true, false, false, false, false, false, false], [2, 2, 3, 4, 3, 3, 4], 25645043), (14, [true, false, false, false, false, false, false], [2, 2, 3, 3, 4, 3, 4], 25513285), (14, [true, false, false, false, false, false, false], [2, 2, 3, 3, 3, 4, 4], 25598338), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 2, 3, 3], 26401889), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 4, 3, 2], 26033338), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 2, 3, 4], 26429487), (14, [true, false, false, false, false, false, false], [2, 4, 4, 2, 4, 3, 3], 26050420), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 3, 2], 26049435), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 2, 3], 26049435), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 2, 4, 3], 26429465), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 2, 3, 4], 26429465), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 4, 2], 26102600), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 2, 4], 26079326), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 2, 4, 4], 26429465), (14, [true, false, false, false, false, false, false], [2, 4, 3, 2, 4, 4, 3], 26102600), (14, [true, false, false, false, false, false, false], [2, 4, 3, 2, 4, 3, 4], 26079326), (14, [true, false, false, false, false, false, false], [2, 4, 2, 4, 4, 3, 3], 26101735), (14, [true, false, false, false, false, false, false], [2, 4, 2, 3, 4, 3, 4], 26114542), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 4, 2, 3], 26033338), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 2, 4, 3], 26429487), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 4, 4, 2], 26050420), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 4, 2, 4], 26050420), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 2, 4, 4], 26401889), (14, [true, false, false, false, false, false, false], [2, 3, 4, 2, 4, 4, 3], 26033338), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 4, 2], 26079326), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 2, 4], 26102600), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 2, 4, 4], 26429465), (14, [true, false, false, false, false, false, false], [2, 3, 3, 2, 4, 4, 4], 26049435), (14, [true, false, false, false, false, false, false], [2, 3, 2, 4, 4, 4, 3], 26114542), (14, [true, false, false, false, false, false, false], [2, 3, 2, 3, 4, 4, 4], 26101735), (14, [true, false, false, false, false, false, false], [2, 2, 4, 4, 4, 3, 3], 26050420), (14, [true, false, false, false, false, false, false], [2, 2, 4, 3, 4, 3, 4], 26033338), (14, [true, false, false, false, false, false, false], [2, 2, 3, 4, 4, 4, 3], 26079326), (14, [true, false, false, false, false, false, false], [2, 2, 3, 4, 4, 3, 4], 26102600), (14, [true, false, false, false, false, false, false], [2, 2, 3, 3, 4, 4, 4], 26049435), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 3, 3, 3], 25963360), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 3, 3, 3], 25963360), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 3, 4, 3], 25963360), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 3, 3, 4], 25963360), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 3, 3], 26511978), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 3, 3], 26411974), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 3, 3, 4], 26531891), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 3, 3], 26411974), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 3, 4, 3], 26531891), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 4, 4, 3], 26411974), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 4, 3, 4], 26411974), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 3, 4, 4], 26511978), (14, [true, false, false, false, false, false, false], [3, 4, 3, 3, 4, 4, 2], 27632802), (14, [true, false, false, false, false, false, false], [3, 4, 3, 2, 4, 4, 3], 27632802), (14, [true, false, false, false, false, false, false], [3, 4, 2, 3, 4, 3, 4], 27652071), (14, [true, false, false, false, false, false, false], [3, 3, 3, 4, 4, 2, 4], 27632802), (14, [true, false, false, false, false, false, false], [3, 3, 2, 4, 4, 4, 3], 27652071), (14, [true, false, false, false, false, false, false], [3, 2, 3, 4, 4, 3, 4], 27632802), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 3, 3, 3], 27063851), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 3, 3, 4], 27088502), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 3, 3], 26968716), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 4, 3], 27097758), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 3, 4], 27097758), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 3, 4], 26987063), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 3, 4, 4], 27097758), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 3, 4, 3], 27088502), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 3, 4, 4], 27063851), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 4, 3], 26987063), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 3, 4, 4], 27097758), (14, [true, false, false, false, false, false, false], [2, 3, 3, 3, 4, 4, 4], 26968716), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 4, 3, 3], 27517289), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 4, 3, 4], 27540345), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 4, 3], 27563823), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 3, 4], 27563823), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 4, 4], 27563823), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 4, 4, 3], 27540345), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 4, 4, 4], 27517289), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 4, 4], 27563823), (14, [true, false, false, false, false, false, false], [2, 5, 4, 4, 3, 4, 3], 28043690), (14, [true, false, false, false, false, false, false], [2, 5, 4, 3, 3, 4, 4], 28065065), (14, [true, false, false, false, false, false, false], [2, 5, 3, 4, 4, 4, 3], 27943280), (14, [true, false, false, false, false, false, false], [2, 5, 3, 4, 3, 4, 4], 28056051), (14, [true, false, false, false, false, false, false], [2, 5, 3, 3, 4, 4, 4], 27960127), (14, [true, false, false, false, false, false, false], [2, 4, 5, 4, 4, 3, 3], 27877500), (14, [true, false, false, false, false, false, false], [2, 4, 5, 4, 3, 4, 3], 28041310), (14, [true, false, false, false, false, false, false], [2, 4, 5, 4, 3, 3, 4], 28041310), (14, [true, false, false, false, false, false, false], [2, 4, 5, 3, 4, 3, 4], 27904262), (14, [true, false, false, false, false, false, false], [2, 4, 5, 3, 3, 4, 4], 28041310), (14, [true, false, false, false, false, false, false], [2, 4, 4, 5, 3, 3, 4], 28043690), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 5, 3, 3], 27833446), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 3, 5, 3], 28065065), (14, [true, false, false, false, false, false, false], [2, 4, 4, 4, 3, 3, 5], 28065065), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 5, 3, 4], 27855654), (14, [true, false, false, false, false, false, false], [2, 4, 4, 3, 3, 5, 4], 28043690), (14, [true, false, false, false, false, false, false], [2, 4, 3, 5, 4, 3, 4], 27943280), (14, [true, false, false, false, false, false, false], [2, 4, 3, 5, 3, 4, 4], 28056051), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 5, 4, 3], 27892803), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 5, 3, 4], 27892803), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 5, 3], 27960127), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 4, 3, 5], 27960127), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 5, 4], 28056051), (14, [true, false, false, false, false, false, false], [2, 4, 3, 4, 3, 4, 5], 28056051), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 5, 4, 4], 27892803), (14, [true, false, false, false, false, false, false], [2, 4, 3, 3, 4, 5, 4], 27943280), (14, [true, false, false, false, false, false, false], [2, 3, 5, 4, 4, 4, 3], 27904262), (14, [true, false, false, false, false, false, false], [2, 3, 5, 4, 3, 4, 4], 28041310), (14, [true, false, false, false, false, false, false], [2, 3, 5, 3, 4, 4, 4], 27877500), (14, [true, false, false, false, false, false, false], [2, 3, 4, 5, 3, 4, 4], 28065065), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 5, 4, 3], 27855654), (14, [true, false, false, false, false, false, false], [2, 3, 4, 4, 3, 4, 5], 28043690), (14, [true, false, false, false, false, false, false], [2, 3, 4, 3, 5, 4, 4], 27833446), (14, [true, false, false, false, false, false, false], [2, 3, 3, 5, 4, 4, 4], 27960127), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 5, 4, 4], 27892803), (14, [true, false, false, false, false, false, false], [2, 3, 3, 4, 4, 4, 5], 27943280), (14, [true, false, false, false, false, false, false], [3, 4, 4, 3, 3, 3, 3], 27994190), (14, [true, false, false, false, false, false, false], [3, 4, 3, 4, 3, 3, 3], 28008516), (14, [true, false, false, false, false, false, false], [3, 4, 3, 3, 3, 4, 3], 28032823), (14, [true, false, false, false, false, false, false], [3, 3, 4, 4, 3, 3, 3], 27994190), (14, [true, false, false, false, false, false, false], [3, 3, 4, 3, 3, 4, 3], 27994190), (14, [true, false, false, false, false, false, false], [3, 3, 4, 3, 3, 3, 4], 27994190), (14, [true, false, false, false, false, false, false], [3, 3, 3, 4, 3, 3, 4], 28032823), (14, [true, false, false, false, false, false, false], [3, 3, 3, 3, 3, 4, 4], 28008516), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 3, 2], 25513285), (14, [false, false, false, false, true, false, false], [4, 4, 3, 2, 2, 3, 3], 25525258), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 2, 3], 25513285), (14, [false, false, false, false, true, false, false], [4, 3, 3, 3, 2, 4, 2], 25525258), (14, [false, false, false, false, true, false, false], [4, 3, 3, 3, 2, 2, 4], 25525258), (14, [false, false, false, false, true, false, false], [4, 3, 3, 2, 2, 4, 3], 25513285), (14, [false, false, false, false, true, false, false], [4, 2, 3, 4, 2, 3, 3], 25525258), (14, [false, false, false, false, true, false, false], [4, 2, 3, 3, 2, 3, 4], 25513285), (14, [false, false, false, false, true, false, false], [3, 4, 4, 3, 2, 3, 2], 25589491), (14, [false, false, false, false, true, false, false], [3, 4, 4, 2, 2, 3, 3], 25610017), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 3, 2], 25598338), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 2, 3], 25598338), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 2, 4, 2], 25645043), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 2, 2, 4], 25633131), (14, [false, false, false, false, true, false, false], [3, 4, 3, 2, 2, 4, 3], 25645043), (14, [false, false, false, false, true, false, false], [3, 4, 3, 2, 2, 3, 4], 25633131), (14, [false, false, false, false, true, false, false], [3, 4, 2, 4, 2, 3, 3], 25645040), (14, [false, false, false, false, true, false, false], [3, 4, 2, 3, 2, 3, 4], 25659307), (14, [false, false, false, false, true, false, false], [3, 3, 4, 4, 2, 2, 3], 25589491), (14, [false, false, false, false, true, false, false], [3, 3, 4, 3, 2, 4, 2], 25610017), (14, [false, false, false, false, true, false, false], [3, 3, 4, 3, 2, 2, 4], 25610017), (14, [false, false, false, false, true, false, false], [3, 3, 4, 2, 2, 4, 3], 25589491), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 2, 4, 2], 25633131), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 2, 2, 4], 25645043), (14, [false, false, false, false, true, false, false], [3, 3, 3, 2, 2, 4, 4], 25598338), (14, [false, false, false, false, true, false, false], [3, 3, 2, 4, 2, 4, 3], 25659307), (14, [false, false, false, false, true, false, false], [3, 3, 2, 3, 2, 4, 4], 25645040), (14, [false, false, false, false, true, false, false], [3, 2, 4, 4, 2, 3, 3], 25610017), (14, [false, false, false, false, true, false, false], [3, 2, 4, 3, 2, 3, 4], 25589491), (14, [false, false, false, false, true, false, false], [3, 2, 3, 4, 2, 4, 3], 25633131), (14, [false, false, false, false, true, false, false], [3, 2, 3, 4, 2, 3, 4], 25645043), (14, [false, false, false, false, true, false, false], [3, 2, 3, 3, 2, 4, 4], 25598338), (14, [false, false, false, false, true, false, false], [2, 4, 3, 4, 2, 3, 3], 25849922), (14, [false, false, false, false, true, false, false], [2, 4, 3, 3, 2, 3, 4], 25872656), (14, [false, false, false, false, true, false, false], [2, 3, 3, 4, 2, 4, 3], 25872656), (14, [false, false, false, false, true, false, false], [2, 3, 3, 3, 2, 4, 4], 25849922), (14, [false, false, false, false, true, false, false], [4, 4, 4, 3, 2, 3, 2], 26033338), (14, [false, false, false, false, true, false, false], [4, 4, 4, 2, 2, 3, 3], 26050420), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 3, 2], 26049435), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 2, 3], 26049435), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 4, 2], 26102600), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 2, 4], 26079326), (14, [false, false, false, false, true, false, false], [4, 4, 3, 2, 2, 4, 3], 26102600), (14, [false, false, false, false, true, false, false], [4, 4, 3, 2, 2, 3, 4], 26079326), (14, [false, false, false, false, true, false, false], [4, 4, 2, 4, 2, 3, 3], 26101735), (14, [false, false, false, false, true, false, false], [4, 4, 2, 3, 2, 3, 4], 26114542), (14, [false, false, false, false, true, false, false], [4, 3, 4, 4, 2, 2, 3], 26033338), (14, [false, false, false, false, true, false, false], [4, 3, 4, 3, 2, 4, 2], 26050420), (14, [false, false, false, false, true, false, false], [4, 3, 4, 3, 2, 2, 4], 26050420), (14, [false, false, false, false, true, false, false], [4, 3, 4, 2, 2, 4, 3], 26033338), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 4, 2], 26079326), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 2, 4], 26102600), (14, [false, false, false, false, true, false, false], [4, 3, 3, 2, 2, 4, 4], 26049435), (14, [false, false, false, false, true, false, false], [4, 3, 2, 4, 2, 4, 3], 26114542), (14, [false, false, false, false, true, false, false], [4, 3, 2, 3, 2, 4, 4], 26101735), (14, [false, false, false, false, true, false, false], [4, 2, 4, 4, 2, 3, 3], 26050420), (14, [false, false, false, false, true, false, false], [4, 2, 4, 3, 2, 3, 4], 26033338), (14, [false, false, false, false, true, false, false], [4, 2, 3, 4, 2, 4, 3], 26079326), (14, [false, false, false, false, true, false, false], [4, 2, 3, 4, 2, 3, 4], 26102600), (14, [false, false, false, false, true, false, false], [4, 2, 3, 3, 2, 4, 4], 26049435), (14, [false, false, false, false, true, false, false], [2, 4, 4, 4, 2, 3, 3], 26401889), (14, [false, false, false, false, true, false, false], [2, 4, 4, 3, 2, 3, 4], 26429487), (14, [false, false, false, false, true, false, false], [2, 4, 3, 4, 2, 4, 3], 26429465), (14, [false, false, false, false, true, false, false], [2, 4, 3, 4, 2, 3, 4], 26429465), (14, [false, false, false, false, true, false, false], [2, 4, 3, 3, 2, 4, 4], 26429465), (14, [false, false, false, false, true, false, false], [2, 3, 4, 4, 2, 4, 3], 26429487), (14, [false, false, false, false, true, false, false], [2, 3, 4, 3, 2, 4, 4], 26401889), (14, [false, false, false, false, true, false, false], [2, 3, 3, 4, 2, 4, 4], 26429465), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 2, 3, 3], 25963360), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 2, 3, 3], 25963360), (14, [false, false, false, false, true, false, false], [3, 3, 3, 3, 2, 4, 3], 25963360), (14, [false, false, false, false, true, false, false], [3, 3, 3, 3, 2, 3, 4], 25963360), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 3, 3], 26411974), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 3, 3], 26411974), (14, [false, false, false, false, true, false, false], [4, 3, 3, 3, 2, 4, 3], 26411974), (14, [false, false, false, false, true, false, false], [4, 3, 3, 3, 2, 3, 4], 26411974), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 3, 3], 26511978), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 2, 3, 4], 26531891), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 2, 4, 3], 26531891), (14, [false, false, false, false, true, false, false], [3, 3, 3, 3, 2, 4, 4], 26511978), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 3, 3], 26968716), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 3, 4, 2], 27632802), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 3, 4], 26987063), (14, [false, false, false, false, true, false, false], [4, 4, 3, 2, 3, 4, 3], 27632802), (14, [false, false, false, false, true, false, false], [4, 4, 2, 3, 3, 3, 4], 27652071), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 3, 2, 4], 27632802), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 4, 3], 26987063), (14, [false, false, false, false, true, false, false], [4, 3, 3, 3, 2, 4, 4], 26968716), (14, [false, false, false, false, true, false, false], [4, 3, 2, 4, 3, 4, 3], 27652071), (14, [false, false, false, false, true, false, false], [4, 2, 3, 4, 3, 3, 4], 27632802), (14, [false, false, false, false, true, false, false], [3, 4, 4, 4, 2, 3, 3], 27063851), (14, [false, false, false, false, true, false, false], [3, 4, 4, 3, 2, 3, 4], 27088502), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 4, 3], 27097758), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 3, 4], 27097758), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 2, 4, 4], 27097758), (14, [false, false, false, false, true, false, false], [3, 3, 4, 4, 2, 4, 3], 27088502), (14, [false, false, false, false, true, false, false], [3, 3, 4, 3, 2, 4, 4], 27063851), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 2, 4, 4], 27097758), (14, [false, false, false, false, true, false, false], [4, 4, 4, 4, 2, 3, 3], 27517289), (14, [false, false, false, false, true, false, false], [4, 4, 4, 3, 2, 3, 4], 27540345), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 4, 3], 27563823), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 3, 4], 27563823), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 4, 4], 27563823), (14, [false, false, false, false, true, false, false], [4, 3, 4, 4, 2, 4, 3], 27540345), (14, [false, false, false, false, true, false, false], [4, 3, 4, 3, 2, 4, 4], 27517289), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 4, 4], 27563823), (14, [false, false, false, false, true, false, false], [5, 4, 4, 4, 2, 3, 3], 27833446), (14, [false, false, false, false, true, false, false], [5, 4, 4, 3, 2, 3, 4], 27855654), (14, [false, false, false, false, true, false, false], [5, 4, 3, 4, 2, 4, 3], 27892803), (14, [false, false, false, false, true, false, false], [5, 4, 3, 4, 2, 3, 4], 27892803), (14, [false, false, false, false, true, false, false], [5, 4, 3, 3, 2, 4, 4], 27892803), (14, [false, false, false, false, true, false, false], [5, 3, 4, 4, 2, 4, 3], 27855654), (14, [false, false, false, false, true, false, false], [5, 3, 4, 3, 2, 4, 4], 27833446), (14, [false, false, false, false, true, false, false], [5, 3, 3, 4, 2, 4, 4], 27892803), (14, [false, false, false, false, true, false, false], [4, 5, 3, 4, 2, 4, 3], 27943280), (14, [false, false, false, false, true, false, false], [4, 5, 3, 3, 2, 4, 4], 27960127), (14, [false, false, false, false, true, false, false], [4, 4, 5, 4, 2, 3, 3], 27877500), (14, [false, false, false, false, true, false, false], [4, 4, 5, 3, 2, 3, 4], 27904262), (14, [false, false, false, false, true, false, false], [4, 4, 3, 5, 2, 3, 4], 27943280), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 5, 3], 27960127), (14, [false, false, false, false, true, false, false], [4, 4, 3, 4, 2, 3, 5], 27960127), (14, [false, false, false, false, true, false, false], [4, 4, 3, 3, 2, 5, 4], 27943280), (14, [false, false, false, false, true, false, false], [4, 3, 5, 4, 2, 4, 3], 27904262), (14, [false, false, false, false, true, false, false], [4, 3, 5, 3, 2, 4, 4], 27877500), (14, [false, false, false, false, true, false, false], [4, 3, 3, 5, 2, 4, 4], 27960127), (14, [false, false, false, false, true, false, false], [4, 3, 3, 4, 2, 4, 5], 27943280), (14, [false, false, false, false, true, false, false], [3, 5, 4, 4, 2, 4, 3], 28043690), (14, [false, false, false, false, true, false, false], [3, 5, 4, 3, 2, 4, 4], 28065065), (14, [false, false, false, false, true, false, false], [3, 5, 3, 4, 2, 4, 4], 28056051), (14, [false, false, false, false, true, false, false], [3, 4, 5, 4, 2, 4, 3], 28041310), (14, [false, false, false, false, true, false, false], [3, 4, 5, 4, 2, 3, 4], 28041310), (14, [false, false, false, false, true, false, false], [3, 4, 5, 3, 2, 4, 4], 28041310), (14, [false, false, false, false, true, false, false], [3, 4, 4, 5, 2, 3, 4], 28043690), (14, [false, false, false, false, true, false, false], [3, 4, 4, 4, 2, 5, 3], 28065065), (14, [false, false, false, false, true, false, false], [3, 4, 4, 4, 2, 3, 5], 28065065), (14, [false, false, false, false, true, false, false], [3, 4, 4, 3, 2, 5, 4], 28043690), (14, [false, false, false, false, true, false, false], [3, 4, 3, 5, 2, 4, 4], 28056051), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 5, 4], 28056051), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 2, 4, 5], 28056051), (14, [false, false, false, false, true, false, false], [3, 3, 5, 4, 2, 4, 4], 28041310), (14, [false, false, false, false, true, false, false], [3, 3, 4, 5, 2, 4, 4], 28065065), (14, [false, false, false, false, true, false, false], [3, 3, 4, 4, 2, 4, 5], 28043690), (14, [false, false, false, false, true, false, false], [3, 4, 4, 3, 3, 3, 3], 27994190), (14, [false, false, false, false, true, false, false], [3, 4, 3, 4, 3, 3, 3], 28008516), (14, [false, false, false, false, true, false, false], [3, 4, 3, 3, 3, 4, 3], 28032823), (14, [false, false, false, false, true, false, false], [3, 3, 4, 4, 3, 3, 3], 27994190), (14, [false, false, false, false, true, false, false], [3, 3, 4, 3, 3, 4, 3], 27994190), (14, [false, false, false, false, true, false, false], [3, 3, 4, 3, 3, 3, 4], 27994190), (14, [false, false, false, false, true, false, false], [3, 3, 3, 4, 3, 3, 4], 28032823), (14, [false, false, false, false, true, false, false], [3, 3, 3, 3, 3, 4, 4], 28008516)]
noncomputable def rep8Tables : List (List ℕ) := [[2, 14, 0, 5, 7, 3, 9, 4, 11, 6, 13, 8, 15, 10, 1, 12], [2, 12, 14, 5, 7, 15, 9, 4, 11, 6, 13, 8, 1, 10, 0, 3], [2, 12, 14, 5, 7, 3, 9, 15, 11, 6, 13, 8, 1, 10, 0, 4], [2, 10, 14, 5, 7, 13, 9, 4, 11, 6, 1, 8, 0, 15, 12, 3], [2, 12, 14, 5, 7, 3, 9, 4, 11, 15, 13, 8, 1, 10, 0, 6], [14, 10, 12, 5, 15, 13, 9, 4, 11, 6, 1, 8, 0, 3, 2, 7], [2, 15, 12, 5, 7, 13, 9, 4, 11, 6, 1, 8, 14, 3, 0, 10], [2, 10, 12, 5, 7, 3, 9, 15, 11, 6, 1, 8, 0, 14, 13, 4], [2, 10, 14, 5, 7, 3, 9, 13, 11, 6, 1, 8, 0, 15, 12, 4], [14, 10, 12, 5, 15, 3, 9, 13, 11, 6, 1, 8, 0, 4, 2, 7], [2, 8, 14, 5, 7, 11, 9, 4, 1, 6, 0, 13, 10, 15, 12, 3], [14, 10, 12, 5, 7, 13, 15, 4, 11, 6, 1, 8, 0, 3, 2, 9], [2, 10, 12, 5, 14, 13, 9, 4, 11, 6, 15, 8, 0, 3, 7, 1], [14, 10, 12, 5, 7, 3, 15, 13, 11, 6, 1, 8, 0, 4, 2, 9], [2, 15, 12, 5, 7, 3, 9, 14, 11, 6, 1, 8, 0, 4, 13, 10], [14, 8, 12, 5, 15, 11, 9, 4, 1, 6, 0, 13, 10, 3, 2, 7], [2, 10, 12, 5, 14, 13, 15, 4, 11, 6, 1, 8, 0, 3, 7, 9], [14, 10, 12, 5, 7, 13, 9, 4, 15, 6, 1, 8, 0, 3, 2, 11], [2, 15, 12, 5, 7, 11, 9, 4, 1, 6, 14, 13, 10, 3, 0, 8], [2, 10, 12, 5, 7, 3, 9, 4, 11, 15, 1, 8, 0, 14, 13, 6], [12, 8, 10, 5, 15, 11, 9, 4, 1, 6, 0, 3, 2, 14, 13, 7], [2, 10, 12, 14, 7, 3, 15, 13, 11, 6, 1, 8, 0, 4, 5, 9], [2, 10, 14, 5, 7, 3, 9, 4, 11, 13, 1, 8, 0, 15, 12, 6], [14, 8, 10, 5, 13, 11, 9, 4, 1, 6, 0, 3, 2, 15, 12, 7], [14, 10, 12, 5, 7, 3, 15, 4, 11, 13, 1, 8, 0, 6, 2, 9], [12, 8, 10, 5, 13, 11, 9, 15, 1, 6, 14, 3, 2, 7, 0, 4], [12, 8, 10, 5, 13, 14, 9, 15, 1, 6, 0, 3, 2, 7, 11, 4], [2, 8, 10, 5, 7, 3, 9, 15, 1, 6, 14, 12, 11, 4, 0, 13], [14, 8, 12, 5, 15, 3, 9, 11, 1, 6, 0, 13, 10, 4, 2, 7], [2, 8, 14, 5, 7, 3, 9, 13, 1, 6, 0, 12, 11, 15, 10, 4], [2, 10, 12, 5, 7, 13, 9, 14, 11, 6, 1, 15, 0, 3, 4, 8], [2, 10, 12, 5, 7, 3, 14, 13, 11, 6, 15, 8, 0, 4, 9, 1], [2, 15, 12, 5, 7, 3, 9, 13, 11, 14, 1, 8, 0, 4, 6, 10], [12, 15, 10, 5, 13, 11, 9, 14, 1, 6, 0, 3, 2, 7, 4, 8], [2, 15, 10, 5, 7, 11, 9, 14, 1, 6, 12, 3, 0, 4, 13, 8], [2, 10, 12, 5, 7, 3, 9, 13, 11, 6, 1, 15, 14, 4, 0, 8], [14, 10, 12, 5, 7, 3, 9, 13, 15, 6, 1, 8, 0, 4, 2, 11], [2, 13, 10, 5, 7, 14, 9, 4, 1, 15, 12, 3, 0, 8, 11, 6], [14, 8, 10, 5, 7, 3, 15, 13, 1, 6, 0, 12, 11, 4, 2, 9], [14, 8, 10, 5, 13, 11, 15, 4, 1, 6, 0, 3, 2, 7, 12, 9], [2, 15, 12, 5, 7, 3, 9, 14, 1, 6, 0, 13, 10, 4, 11, 8], [14, 8, 10, 5, 13, 3, 15, 11, 1, 6, 0, 4, 2, 7, 12, 9], [14, 8, 12, 5, 7, 3, 15, 11, 1, 6, 0, 13, 10, 4, 2, 9], [2, 10, 12, 14, 7, 3, 9, 4, 15, 13, 1, 8, 0, 6, 5, 11], [12, 15, 10, 5, 13, 14, 9, 4, 1, 6, 0, 3, 2, 7, 11, 8], [2, 8, 10, 5, 7, 3, 14, 13, 15, 6, 0, 12, 11, 4, 9, 1], [2, 10, 12, 14, 7, 3, 9, 13, 15, 6, 1, 8, 0, 4, 5, 11], [2, 10, 12, 5, 7, 13, 14, 4, 15, 6, 1, 8, 0, 3, 9, 11], [2, 13, 10, 5, 7, 14, 9, 15, 1, 6, 12, 3, 0, 8, 11, 4], [2, 15, 10, 5, 7, 3, 9, 13, 1, 6, 14, 12, 11, 4, 0, 8], [2, 15, 12, 5, 7, 3, 9, 11, 1, 6, 14, 13, 10, 4, 0, 8], [12, 15, 10, 5, 13, 3, 9, 11, 1, 6, 14, 4, 2, 7, 0, 8], [10, 15, 8, 5, 13, 9, 1, 4, 14, 3, 2, 12, 11, 7, 0, 6], [12, 8, 10, 5, 13, 14, 9, 4, 1, 15, 0, 3, 2, 7, 11, 6], [12, 8, 10, 5, 13, 3, 14, 11, 15, 6, 0, 4, 2, 7, 9, 1], [12, 8, 10, 5, 14, 11, 15, 4, 1, 6, 0, 3, 2, 9, 7, 13], [12, 8, 10, 5, 14, 3, 15, 11, 1, 6, 0, 4, 2, 9, 7, 13], [12, 8, 10, 14, 7, 3, 15, 11, 1, 6, 0, 4, 2, 9, 5, 13], [2, 6, 12, 5, 7, 3, 1, 15, 14, 10, 9, 13, 8, 4, 0, 11], [10, 6, 8, 5, 13, 14, 1, 15, 0, 3, 2, 12, 11, 7, 9, 4], [2, 6, 12, 5, 7, 3, 1, 11, 0, 10, 9, 15, 8, 14, 13, 4], [2, 8, 10, 14, 7, 3, 9, 11, 15, 13, 12, 4, 0, 6, 5, 1]]
noncomputable def survivorCellGroups8 : List (List (List ℕ)) := [[[4, 4, 4, 2, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 5, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [5, 5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 4, 3, 3, 2], [5, 5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 5, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 4, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3], [5, 4, 3, 3, 3, 3, 3, 3], [5, 5, 3, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3, 3], [5, 4, 4, 3, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3, 3], [5, 4, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 4, 3, 3, 3], [5, 5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 5, 4, 3, 3, 3], [4, 4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 4, 3]], [[4, 4, 2, 2, 2, 2, 2, 2], [4, 3, 3, 2, 2, 2, 2, 2], [4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2, 2], [5, 5, 4, 2, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2, 2], [3, 3, 3, 3, 2, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [5, 5, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [5, 4, 4, 3, 2, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [5, 4, 3, 3, 3, 2, 2, 2], [5, 5, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [5, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 4, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [5, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [5, 5, 5, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 4, 3, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3], [5, 4, 3, 3, 3, 3, 3, 3], [5, 5, 3, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3, 3], [5, 4, 4, 3, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [5, 5, 5, 5, 5, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 2], [5, 5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 5, 2], [4, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [5, 5, 5, 4, 4, 3, 3], [5, 5, 5, 5, 4, 3, 3], [5, 5, 5, 5, 5, 3, 3], [4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 3], [5, 5, 4, 4, 4, 4, 3], [5, 5, 5, 4, 4, 4, 3], [5, 5, 5, 5, 4, 4, 3], [5, 5, 5, 5, 5, 4, 3], [4, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [5, 5, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4], [5, 5, 5, 5, 4, 4, 4]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [5, 5, 5, 5, 5, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 2], [5, 5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 5, 2], [4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [5, 5, 5, 4, 4, 3, 3], [5, 5, 5, 5, 4, 3, 3], [5, 5, 5, 5, 5, 3, 3], [4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 3], [5, 5, 4, 4, 4, 4, 3], [5, 5, 5, 4, 4, 4, 3], [5, 5, 5, 5, 4, 4, 3], [5, 5, 5, 5, 5, 4, 3], [4, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [5, 5, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4]], [[4, 4, 2, 2, 2, 2, 2], [4, 3, 3, 2, 2, 2, 2], [4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 3, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 3, 3, 2, 2], [5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 2], [5, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [5, 5, 5, 5, 5, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 2], [5, 5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 5, 2], [3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3], [5, 4, 3, 3, 3, 3, 3], [5, 5, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [5, 5, 5, 4, 4, 3, 3], [5, 5, 5, 5, 4, 3, 3], [4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 3], [5, 5, 4, 4, 4, 4, 3], [5, 5, 5, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 2], [3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 3]], [[4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 4, 2], [3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3], [5, 5, 5, 5, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 4, 3], [5, 4, 4, 4, 4, 4, 3]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 3, 2], [5, 5, 5, 5, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 2], [4, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 3, 3], [5, 5, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 4, 3]], [[4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 3]], [[4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2]], [[4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [5, 5, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 5, 4, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [5, 5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 4, 3, 3, 2], [5, 5, 5, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 4, 3, 2], [4, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3, 3]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 2, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2]], [[4, 4, 2, 2, 2, 2, 2, 2], [4, 3, 3, 2, 2, 2, 2, 2], [4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2, 2], [3, 3, 3, 3, 2, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [5, 5, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [5, 4, 4, 3, 2, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [5, 4, 3, 3, 3, 2, 2, 2], [5, 5, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [5, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [4, 4, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2]], [[4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2]], [[4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2]], [[4, 4, 4, 2, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2]], [[4, 4, 4, 4, 2, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 2], [5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 2], [4, 4, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [5, 5, 5, 5, 4, 3], [5, 5, 5, 5, 5, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [5, 5, 5, 5, 3, 2], [4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 2], [5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 2], [4, 4, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [5, 5, 5, 5, 4, 3], [5, 5, 5, 5, 5, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 2], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 2, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [5, 5, 5, 5, 5, 2], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 2, 2], [4, 4, 3, 3, 3, 2], [4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 2], [5, 5, 5, 4, 4, 2], [5, 5, 5, 5, 4, 2], [5, 5, 5, 5, 5, 2], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 3, 3], [4, 4, 4, 4, 4, 3], [4, 4, 4, 4, 4, 4]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 2, 2, 2, 2, 2, 2], [4, 3, 3, 2, 2, 2, 2, 2], [4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2, 2], [3, 3, 3, 3, 2, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [5, 4, 4, 3, 2, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [5, 4, 3, 3, 3, 2, 2, 2], [5, 5, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [5, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 5, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [5, 5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 4, 3, 3, 2], [5, 5, 5, 4, 4, 3, 3, 2], [5, 5, 5, 5, 4, 3, 3, 2], [5, 5, 5, 5, 5, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 4, 3, 2], [5, 5, 5, 4, 4, 4, 3, 2], [5, 5, 5, 5, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 4, 2], [5, 4, 4, 4, 4, 4, 4, 2], [5, 5, 4, 4, 4, 4, 4, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3, 3], [5, 5, 4, 4, 3, 3, 3, 3], [5, 5, 5, 4, 3, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3, 3], [5, 4, 4, 4, 4, 3, 3, 3], [5, 5, 4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 4, 4, 3, 3], [5, 4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 2, 2, 2, 2, 2, 2], [4, 3, 3, 2, 2, 2, 2, 2], [4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 2, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2, 2], [3, 3, 3, 3, 2, 2, 2, 2], [4, 3, 3, 3, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2, 2], [5, 4, 4, 3, 2, 2, 2, 2], [5, 5, 4, 3, 2, 2, 2, 2], [5, 5, 5, 3, 2, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2, 2], [5, 4, 4, 4, 2, 2, 2, 2], [5, 5, 4, 4, 2, 2, 2, 2], [5, 5, 5, 4, 2, 2, 2, 2], [5, 5, 5, 5, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2, 2], [5, 4, 3, 3, 3, 2, 2, 2], [5, 5, 3, 3, 3, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [5, 4, 4, 3, 3, 2, 2, 2], [5, 5, 4, 3, 3, 2, 2, 2], [5, 5, 5, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [5, 4, 4, 4, 3, 2, 2, 2], [5, 5, 4, 4, 3, 2, 2, 2], [5, 5, 5, 4, 3, 2, 2, 2], [5, 5, 5, 5, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2], [5, 4, 4, 4, 4, 2, 2, 2], [5, 5, 4, 4, 4, 2, 2, 2], [5, 5, 5, 4, 4, 2, 2, 2], [5, 5, 5, 5, 4, 2, 2, 2], [5, 5, 5, 5, 5, 2, 2, 2], [3, 3, 3, 3, 3, 3, 2, 2], [4, 3, 3, 3, 3, 3, 2, 2], [5, 3, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 2, 2], [5, 4, 3, 3, 3, 3, 2, 2], [5, 5, 3, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 3, 2, 2], [5, 4, 4, 3, 3, 3, 2, 2], [5, 5, 4, 3, 3, 3, 2, 2], [5, 5, 5, 3, 3, 3, 2, 2], [4, 4, 4, 4, 3, 3, 2, 2], [5, 4, 4, 4, 3, 3, 2, 2], [5, 5, 4, 4, 3, 3, 2, 2], [5, 5, 5, 4, 3, 3, 2, 2], [5, 5, 5, 5, 3, 3, 2, 2], [4, 4, 4, 4, 4, 3, 2, 2], [5, 4, 4, 4, 4, 3, 2, 2], [5, 5, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 4, 3, 2, 2], [5, 5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 5, 4, 2, 2], [3, 3, 3, 3, 3, 3, 3, 2], [4, 3, 3, 3, 3, 3, 3, 2], [4, 4, 3, 3, 3, 3, 3, 2], [5, 4, 3, 3, 3, 3, 3, 2], [5, 5, 3, 3, 3, 3, 3, 2], [4, 4, 4, 3, 3, 3, 3, 2], [5, 4, 4, 3, 3, 3, 3, 2], [5, 5, 4, 3, 3, 3, 3, 2], [5, 5, 5, 3, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 3, 2], [5, 4, 4, 4, 3, 3, 3, 2], [5, 5, 4, 4, 3, 3, 3, 2], [5, 5, 5, 4, 3, 3, 3, 2], [5, 5, 5, 5, 3, 3, 3, 2], [4, 4, 4, 4, 4, 3, 3, 2], [5, 4, 4, 4, 4, 3, 3, 2], [5, 5, 4, 4, 4, 3, 3, 2], [5, 5, 5, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 4, 3, 2], [5, 4, 4, 4, 4, 4, 3, 2], [5, 5, 4, 4, 4, 4, 3, 2], [3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3], [4, 4, 4, 3, 3, 3, 3, 3], [5, 5, 4, 3, 3, 3, 3, 3], [4, 4, 4, 4, 3, 3, 3, 3], [5, 4, 4, 4, 3, 3, 3, 3]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 4, 4, 2, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2]], [[4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [4, 4, 4, 3, 3, 3, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 4, 2, 2, 2, 2], [4, 4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 4, 3, 3]], [[4, 4, 4, 2, 2, 2, 2], [4, 4, 3, 3, 2, 2, 2], [4, 4, 4, 3, 2, 2, 2], [4, 4, 4, 4, 2, 2, 2], [4, 3, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 2, 2], [4, 4, 4, 3, 3, 2, 2], [4, 4, 4, 4, 3, 2, 2], [5, 5, 5, 4, 3, 2, 2], [5, 5, 5, 5, 3, 2, 2], [4, 4, 4, 4, 4, 2, 2], [5, 4, 4, 4, 4, 2, 2], [5, 5, 4, 4, 4, 2, 2], [5, 5, 5, 4, 4, 2, 2], [5, 5, 5, 5, 4, 2, 2], [5, 5, 5, 5, 5, 2, 2], [4, 4, 4, 3, 3, 3, 2], [4, 4, 4, 4, 3, 3, 2], [4, 4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 4, 2], [4, 4, 4, 4, 4, 3, 3]]]
noncomputable def survivorParts8 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 25, 0, 18), (5, 41, 0, 18), (5, 49, 0, 18), (5, 56, 0, 18), (6, 28, 0, 23), (6, 44, 0, 23), (6, 52, 0, 23), (6, 56, 0, 23), (11, 21, 0, 52), (11, 25, 0, 52), (11, 37, 0, 52), (11, 41, 0, 52), (11, 52, 0, 52), (11, 56, 0, 52), (12, 25, 0, 52), (12, 28, 0, 52), (12, 41, 0, 52), (12, 44, 0, 52), (12, 49, 0, 52), (12, 52, 0, 52), (13, 19, 0, 45), (13, 21, 0, 45), (13, 35, 0, 45), (13, 37, 0, 45), (13, 50, 0, 45), (13, 52, 0, 45), (14, 26, 0, 45), (14, 28, 0, 45), (14, 42, 0, 45), (14, 44, 0, 45), (14, 50, 0, 45), (14, 52, 0, 45), (16, 21, 0, 23), (16, 37, 0, 23), (16, 49, 0, 23), (16, 52, 0, 23), (17, 13, 0, 58), (17, 21, 0, 58), (17, 25, 0, 58), (17, 44, 0, 58), (17, 52, 0, 58), (17, 56, 0, 58), (20, 73, 0, 44), (20, 81, 0, 44), (20, 88, 0, 44), (20, 137, 0, 44), (20, 145, 0, 44), (20, 152, 0, 44), (21, 17, 0, 20), (21, 19, 0, 48), (21, 19, 2, 77), (21, 21, 0, 55), (21, 21, 4, 76), (21, 25, 0, 48), (21, 25, 8, 77), (21, 33, 0, 20), (21, 35, 0, 48), (21, 35, 2, 77), (21, 37, 0, 55), (21, 37, 4, 76), (21, 41, 0, 48), (21, 41, 8, 77), (21, 48, 0, 20), (21, 49, 1, 35), (21, 49, 16, 35), (21, 49, 32, 35), (21, 50, 0, 48), (21, 50, 2, 77), (21, 52, 0, 55), (21, 52, 4, 76), (21, 56, 0, 48), (21, 56, 8, 77), (21, 81, 0, 48), (21, 81, 64, 77), (21, 97, 0, 48), (21, 97, 64, 77), (21, 112, 0, 48), (21, 112, 64, 77), (21, 145, 0, 48), (21, 145, 128, 77), (21, 161, 0, 48), (21, 161, 128, 77), (21, 176, 0, 48), (21, 176, 128, 77), (30, 13, 0, 58), (30, 21, 0, 58), (30, 41, 0, 58), (30, 44, 0, 58), (30, 49, 0, 58), (30, 52, 0, 58), (31, 19, 0, 89), (31, 21, 0, 89), (31, 26, 0, 89), (31, 28, 0, 89), (31, 35, 0, 89), (31, 37, 0, 89), (31, 42, 0, 89), (31, 44, 0, 89), (32, 19, 0, 89), (32, 21, 0, 89), (32, 26, 0, 89), (32, 28, 0, 89), (32, 35, 0, 89), (32, 37, 0, 89), (32, 42, 0, 89), (32, 44, 0, 89), (33, 8, 0, 15), (33, 10, 0, 50), (33, 10, 2, 66), (33, 16, 0, 15), (33, 18, 0, 50), (33, 18, 2, 66), (33, 24, 8, 34), (33, 24, 16, 34), (33, 40, 0, 38), (33, 40, 32, 66), (33, 48, 0, 38), (33, 48, 32, 66), (33, 136, 128, 67), (33, 144, 128, 67), (33, 207, 0, 50), (33, 215, 0, 38), (33, 223, 0, 15), (33, 223, 2, 34), (33, 223, 4, 67), (33, 223, 8, 66), (33, 223, 16, 66), (33, 237, 0, 50), (33, 245, 0, 38), (33, 253, 0, 15), (33, 253, 4, 67), (33, 253, 8, 66), (33, 253, 16, 66), (33, 253, 32, 34), (34, 8, 0, 15), (34, 10, 0, 38), (34, 10, 2, 66), (34, 16, 0, 15), (34, 18, 0, 38), (34, 18, 2, 66), (34, 24, 8, 34), (34, 24, 16, 34), (34, 40, 0, 50), (34, 40, 32, 66), (34, 48, 0, 50), (34, 48, 32, 66), (34, 136, 128, 67), (34, 144, 128, 67), (34, 207, 0, 50), (34, 215, 0, 38), (34, 223, 0, 15), (34, 223, 2, 34), (34, 223, 4, 67), (34, 223, 8, 66), (34, 223, 16, 66), (34, 237, 0, 50), (34, 245, 0, 38), (34, 253, 0, 15), (34, 253, 4, 67), (34, 253, 8, 66), (34, 253, 16, 66), (34, 253, 32, 34), (35, 11, 0, 89), (35, 13, 0, 89), (35, 19, 0, 89), (35, 21, 0, 89), (35, 42, 0, 89), (35, 44, 0, 89), (35, 50, 0, 89), (35, 52, 0, 89), (36, 11, 0, 89), (36, 13, 0, 89), (36, 19, 0, 89), (36, 21, 0, 89), (36, 42, 0, 89), (36, 44, 0, 89), (36, 50, 0, 89), (36, 52, 0, 89), (37, 4, 0, 22), (37, 5, 0, 56), (37, 5, 1, 82), (37, 6, 0, 56), (37, 6, 2, 82), (37, 8, 0, 22), (37, 9, 0, 56), (37, 9, 1, 82), (37, 10, 0, 56), (37, 10, 2, 82), (37, 12, 4, 36), (37, 12, 8, 36), (37, 36, 0, 56), (37, 36, 32, 82), (37, 40, 0, 56), (37, 40, 32, 82), (37, 68, 0, 56), (37, 68, 64, 82), (37, 72, 0, 56), (37, 72, 64, 82), (37, 132, 128, 83), (37, 136, 128, 83), (38, 35, 0, 87), (38, 37, 0, 87), (38, 50, 0, 87), (38, 52, 0, 87), (38, 67, 0, 87), (38, 69, 0, 87), (38, 82, 0, 87), (38, 84, 0, 87), (39, 1, 0, 15), (39, 3, 0, 57), (39, 3, 2, 78), (39, 16, 0, 15), (39, 17, 1, 34), (39, 17, 16, 34), (39, 18, 0, 50), (39, 18, 2, 66), (39, 33, 0, 50), (39, 33, 32, 66), (39, 48, 0, 38), (39, 48, 32, 66), (39, 129, 128, 79), (39, 144, 128, 67), (39, 207, 0, 57), (39, 222, 0, 50), (39, 223, 0, 15), (39, 223, 1, 66), (39, 223, 2, 34), (39, 223, 4, 79), (39, 223, 16, 78), (39, 237, 0, 50), (39, 252, 0, 38), (39, 253, 0, 15), (39, 253, 1, 66), (39, 253, 4, 67), (39, 253, 16, 66), (39, 253, 32, 34), (40, 175, 0, 54), (40, 183, 0, 46), (40, 187, 0, 47), (40, 189, 0, 47), (40, 191, 0, 19), (40, 191, 2, 75), (40, 191, 4, 75), (40, 191, 8, 74), (40, 191, 16, 74), (40, 207, 0, 54), (40, 215, 0, 46), (40, 219, 0, 47), (40, 221, 0, 47), (40, 223, 0, 19), (40, 223, 2, 75), (40, 223, 4, 75), (40, 223, 8, 74), (40, 223, 16, 74), (41, 175, 0, 54), (41, 187, 0, 47), (41, 189, 0, 47), (41, 190, 0, 46), (41, 191, 0, 19), (41, 191, 1, 74), (41, 191, 2, 75), (41, 191, 4, 75), (41, 191, 16, 74), (41, 207, 0, 54), (41, 219, 0, 47), (41, 221, 0, 47), (41, 222, 0, 46), (41, 223, 0, 19), (41, 223, 1, 74), (41, 223, 2, 75), (41, 223, 4, 75), (41, 223, 16, 74), (42, 175, 0, 54), (42, 187, 0, 47), (42, 189, 0, 47), (42, 190, 0, 46), (42, 191, 0, 19), (42, 191, 1, 74), (42, 191, 2, 75), (42, 191, 4, 75), (42, 191, 16, 74), (42, 207, 0, 54), (42, 219, 0, 47), (42, 221, 0, 47), (42, 222, 0, 46), (42, 223, 0, 19), (42, 223, 1, 74), (42, 223, 2, 75), (42, 223, 4, 75), (42, 223, 16, 74), (43, 5, 0, 41), (43, 7, 0, 86), (43, 7, 2, 93), (43, 9, 0, 41), (43, 11, 0, 86), (43, 11, 2, 93), (43, 13, 0, 43), (43, 13, 4, 90), (43, 13, 8, 90), (43, 21, 0, 86), (43, 21, 16, 93), (43, 25, 0, 86), (43, 25, 16, 93), (43, 36, 0, 41), (43, 37, 0, 43), (43, 37, 1, 90), (43, 37, 32, 90), (43, 38, 0, 86), (43, 38, 2, 93), (43, 40, 0, 41), (43, 41, 0, 43), (43, 41, 1, 90), (43, 41, 32, 90), (43, 42, 0, 86), (43, 42, 2, 93), (43, 44, 0, 43), (43, 44, 4, 90), (43, 44, 8, 90), (43, 52, 0, 86), (43, 52, 16, 93), (43, 56, 0, 86), (43, 56, 16, 93), (43, 69, 0, 86), (43, 69, 64, 93), (43, 73, 0, 86), (43, 73, 64, 93), (43, 100, 0, 86), (43, 100, 64, 93), (43, 104, 0, 86), (43, 104, 64, 93), (43, 133, 0, 86), (43, 133, 128, 93), (43, 137, 0, 86), (43, 137, 128, 93), (43, 164, 0, 86), (43, 164, 128, 93), (43, 168, 0, 86), (43, 168, 128, 93), (44, 8, 0, 11), (44, 10, 0, 42), (44, 10, 2, 61), (44, 16, 0, 11), (44, 18, 0, 42), (44, 18, 2, 61), (44, 40, 0, 42), (44, 40, 32, 61), (44, 48, 0, 42), (44, 48, 32, 61), (44, 207, 0, 42), (44, 215, 0, 42), (44, 223, 0, 11), (44, 223, 8, 61), (44, 223, 16, 61), (44, 237, 0, 42), (44, 245, 0, 42), (44, 253, 0, 11), (44, 253, 8, 61), (44, 253, 16, 61), (45, 35, 0, 53), (45, 37, 0, 53), (45, 42, 0, 53), (45, 44, 0, 53), (45, 67, 0, 53), (45, 69, 0, 53), (45, 74, 0, 53), (45, 76, 0, 53), (46, 9, 0, 51), (46, 11, 0, 88), (46, 11, 2, 94), (46, 13, 0, 88), (46, 13, 4, 94), (46, 17, 0, 51), (46, 19, 0, 88), (46, 19, 2, 94), (46, 21, 0, 88), (46, 21, 4, 94), (46, 25, 0, 40), (46, 25, 8, 92), (46, 25, 16, 92), (46, 40, 0, 51), (46, 41, 0, 40), (46, 41, 1, 92), (46, 41, 32, 92), (46, 42, 0, 88), (46, 42, 2, 94), (46, 44, 0, 88), (46, 44, 4, 94), (46, 48, 0, 51), (46, 49, 0, 40), (46, 49, 1, 92), (46, 49, 32, 92), (46, 50, 0, 88), (46, 50, 2, 94), (46, 52, 0, 88), (46, 52, 4, 94), (46, 56, 0, 40), (46, 56, 8, 92), (46, 56, 16, 92), (46, 73, 0, 85), (46, 73, 64, 95), (46, 81, 0, 85), (46, 81, 64, 95), (46, 104, 0, 85), (46, 104, 64, 95), (46, 112, 0, 85), (46, 112, 64, 95), (46, 137, 0, 39), (46, 137, 128, 91), (46, 145, 0, 39), (46, 145, 128, 91), (46, 168, 0, 39), (46, 168, 128, 91), (46, 176, 0, 39), (46, 176, 128, 91), (47, 13, 0, 23), (47, 37, 0, 23), (47, 41, 0, 23), (47, 44, 0, 23), (48, 8, 0, 24), (48, 9, 0, 59), (48, 9, 1, 84), (48, 10, 0, 59), (48, 10, 2, 84), (48, 12, 0, 59), (48, 12, 4, 84), (48, 16, 0, 24), (48, 17, 0, 59), (48, 17, 1, 84), (48, 18, 0, 59), (48, 18, 2, 84), (48, 20, 0, 59), (48, 20, 4, 84), (48, 40, 0, 59), (48, 40, 32, 84), (48, 48, 0, 59), (48, 48, 32, 84), (48, 72, 0, 59), (48, 72, 64, 84), (48, 80, 0, 59), (48, 80, 64, 84), (48, 136, 0, 59), (48, 136, 128, 84), (48, 144, 0, 59), (48, 144, 128, 84), (49, 42, 0, 53), (49, 44, 0, 53), (49, 50, 0, 53), (49, 52, 0, 53), (49, 74, 0, 53), (49, 76, 0, 53), (49, 82, 0, 53), (49, 84, 0, 53), (52, 32, 0, 14), (52, 33, 0, 49), (52, 33, 1, 65), (52, 34, 0, 49), (52, 34, 2, 65), (52, 48, 0, 37), (52, 48, 16, 65), (52, 64, 0, 14), (52, 65, 0, 49), (52, 65, 1, 65), (52, 66, 0, 49), (52, 66, 2, 65), (52, 80, 0, 37), (52, 80, 16, 65), (52, 160, 0, 37), (52, 160, 128, 65), (52, 192, 0, 37), (52, 192, 128, 65), (53, 1, 0, 12), (53, 3, 2, 62), (53, 16, 0, 12), (53, 18, 2, 62), (53, 33, 32, 62), (53, 48, 32, 62), (53, 223, 0, 12), (53, 223, 1, 62), (53, 223, 16, 62), (53, 253, 0, 12), (53, 253, 1, 62), (53, 253, 16, 62), (55, 1, 0, 22), (55, 3, 0, 56), (55, 3, 2, 82), (55, 9, 0, 56), (55, 9, 8, 82), (55, 16, 0, 22), (55, 17, 1, 36), (55, 17, 16, 36), (55, 18, 0, 56), (55, 18, 2, 82), (55, 24, 0, 56), (55, 24, 8, 82), (55, 33, 0, 56), (55, 33, 32, 82), (55, 48, 0, 56), (55, 48, 32, 82), (55, 65, 64, 83), (55, 80, 64, 83), (55, 129, 0, 56), (55, 129, 128, 82), (55, 144, 0, 56), (55, 144, 128, 82), (56, 111, 0, 49), (56, 123, 0, 49), (56, 125, 0, 37), (56, 126, 0, 37), (56, 127, 0, 14), (56, 127, 1, 65), (56, 127, 2, 65), (56, 127, 4, 65), (56, 127, 16, 65), (56, 231, 0, 49), (56, 243, 0, 49), (56, 245, 0, 37), (56, 246, 0, 37), (56, 247, 0, 14), (56, 247, 1, 65), (56, 247, 2, 65), (56, 247, 4, 65), (56, 247, 16, 65), (57, 1, 0, 8), (57, 16, 0, 8), (57, 127, 0, 17), (57, 127, 1, 71), (57, 127, 2, 73), (57, 127, 4, 72), (57, 127, 16, 71), (57, 191, 0, 9), (57, 191, 1, 60), (57, 191, 16, 60), (57, 223, 0, 17), (57, 223, 1, 71), (57, 223, 4, 72), (57, 223, 8, 73), (57, 223, 16, 71), (57, 239, 0, 16), (57, 239, 2, 69), (57, 239, 4, 68), (57, 239, 8, 69), (57, 239, 32, 69), (57, 239, 64, 70), (57, 239, 128, 69), (57, 247, 0, 17), (57, 247, 1, 71), (57, 247, 4, 72), (57, 247, 16, 71), (57, 247, 32, 73), (57, 251, 0, 21), (57, 251, 1, 80), (57, 251, 2, 81), (57, 251, 8, 81), (57, 251, 16, 80), (57, 251, 32, 81), (57, 251, 128, 81), (57, 253, 0, 17), (57, 253, 1, 71), (57, 253, 4, 72), (57, 253, 16, 71), (57, 253, 128, 73), (57, 254, 0, 16), (57, 254, 2, 69), (57, 254, 4, 68), (57, 254, 8, 69), (57, 254, 32, 69), (57, 254, 64, 70), (57, 254, 128, 69), (57, 255, 0, 1), (57, 255, 1, 4), (57, 255, 2, 6), (57, 255, 4, 5), (57, 255, 8, 6), (57, 255, 16, 4), (57, 255, 32, 6), (57, 255, 64, 7), (57, 255, 128, 6), (57, 255, 3, 29), (57, 255, 5, 28), (57, 255, 9, 29), (57, 255, 33, 29), (57, 255, 65, 33), (57, 255, 129, 29), (57, 255, 6, 30), (57, 255, 18, 29), (57, 255, 34, 32), (57, 255, 130, 31), (57, 255, 12, 30), (57, 255, 20, 28), (57, 255, 36, 30), (57, 255, 132, 30), (57, 255, 24, 29), (57, 255, 40, 31), (57, 255, 136, 32), (57, 255, 48, 29), (57, 255, 80, 33), (57, 255, 144, 29), (58, 95, 0, 59), (58, 111, 0, 59), (58, 119, 0, 59), (58, 123, 0, 59), (58, 125, 0, 59), (58, 126, 0, 59), (58, 127, 0, 24), (58, 127, 1, 84), (58, 127, 2, 84), (58, 127, 4, 84), (58, 127, 8, 84), (58, 127, 16, 84), (58, 127, 32, 84), (58, 159, 0, 59), (58, 175, 0, 59), (58, 183, 0, 59), (58, 187, 0, 59), (58, 189, 0, 59), (58, 190, 0, 59), (58, 191, 0, 24), (58, 191, 1, 84), (58, 191, 2, 84), (58, 191, 4, 84), (58, 191, 8, 84), (58, 191, 16, 84), (58, 191, 32, 84), (61, 0, 0, 0), (61, 1, 0, 13), (61, 1, 1, 2), (61, 2, 0, 13), (61, 2, 2, 2), (61, 3, 1, 63), (61, 3, 2, 63), (61, 3, 3, 25), (61, 4, 0, 10), (61, 4, 4, 3), (61, 6, 4, 64), (61, 6, 6, 27), (61, 8, 0, 10), (61, 8, 8, 3), (61, 16, 0, 10), (61, 16, 16, 3), (61, 17, 16, 64), (61, 17, 17, 27), (61, 32, 0, 13), (61, 32, 32, 2), (61, 33, 33, 26), (61, 34, 2, 63), (61, 34, 32, 63), (61, 34, 34, 25), (61, 36, 4, 64), (61, 36, 36, 27), (61, 40, 8, 64), (61, 40, 40, 27), (61, 64, 0, 13), (61, 64, 64, 2), (61, 65, 1, 63), (61, 65, 64, 63), (61, 65, 65, 25), (61, 66, 66, 26), (61, 72, 8, 64), (61, 72, 72, 27), (61, 80, 16, 64), (61, 80, 80, 27), (61, 96, 32, 63), (61, 96, 64, 63), (61, 96, 96, 25), (61, 127, 0, 13), (61, 127, 1, 64), (61, 127, 2, 64), (61, 127, 4, 63), (61, 127, 16, 63), (61, 128, 0, 10), (61, 128, 128, 3), (61, 129, 128, 64), (61, 129, 129, 27), (61, 130, 128, 64), (61, 130, 130, 27), (61, 191, 0, 10), (61, 223, 0, 10), (61, 239, 0, 13), (61, 239, 1, 64), (61, 239, 8, 63), (61, 239, 64, 64), (61, 239, 128, 63), (61, 247, 0, 13), (61, 247, 4, 63), (61, 247, 16, 63), (61, 247, 32, 64), (61, 247, 64, 64), (61, 251, 0, 13), (61, 251, 2, 64), (61, 251, 8, 63), (61, 251, 32, 64), (61, 251, 128, 63), (61, 253, 0, 10), (61, 254, 0, 10), (61, 255, 0, 0), (61, 255, 1, 3), (61, 255, 2, 3), (61, 255, 4, 2), (61, 255, 8, 2), (61, 255, 16, 2), (61, 255, 32, 3), (61, 255, 64, 3), (61, 255, 128, 2), (61, 255, 17, 27), (61, 255, 129, 27), (61, 255, 6, 27), (61, 255, 130, 27), (61, 255, 12, 25), (61, 255, 20, 26), (61, 255, 36, 27), (61, 255, 132, 25), (61, 255, 24, 25), (61, 255, 40, 27), (61, 255, 72, 27), (61, 255, 136, 26), (61, 255, 80, 27), (61, 255, 144, 25)]
end Sweep
/-! ### Headline Predicates (`HeadlineSpec`) -/
def TutteCountSeven : Prop := Sweep.rootedPNSCount 7 = 408
def MatchesRepTable (i : ℕ) (σ : Equiv.Perm (Dart 7)) : Prop := ∀ d : Dart 7, dartCode (σ d) = (Sweep.rep7Tables.getD i []).getD (dartCode d) 0
def TutteCountEight : Prop := Sweep.rootedPNSCount 8 = 1938
def MatchesRepTable8 (i : ℕ) (σ : Equiv.Perm (Dart 8)) : Prop := ∀ d : Dart 8, dartCode (σ d) = (Sweep.rep8Tables.getD i []).getD (dartCode d) 0
/-! ### Frozen Headline Theorems -/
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
  sorry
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
  sorry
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
  sorry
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
  sorry
theorem prop_t7_reduction (h_tutte : TutteCountSeven) (σ : Equiv.Perm (Dart 7))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 18, ∃ op < 4, ∃ f : Equiv.Perm (Dart 7),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 7), MatchesRepTable i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 18, ∀ X : TaitDatum 7, MatchesRepTable i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 7 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 7,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 7 - 2 - D ∧
          nerveThreshold 7 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      (X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
      ∃ s ∈ Sweep.snappy7,
        s.1 = i ∧ Sweep.labList X.lab = s.2.1 ∧ List.ofFn X.size = s.2.2.1 ∧
        (s.2.2.2 : ℝ) / 1000000 < 2 * Real.pi * Real.log (X.tau : ℝ)) := by
  sorry
theorem prop_t8_first_stage (h_tutte : TutteCountEight) (σ : Equiv.Perm (Dart 8))
    (h_planar : PlanarNonsep σ) :
    (∃ i < 62, ∃ op < 4, ∃ f : Equiv.Perm (Dart 8),
      CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 8), MatchesRepTable8 i σ' ∧
        f * σ * f⁻¹ = classOp op σ') ∧
    (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
      (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
      twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
      17 ≤ X.crossings →
      (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧
        ∃ vStar : NerveEdgeId 8,
          let uv := nerveEdgeEndpoints X.σ diag vStar
          let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
          (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧
          nerveThreshold 8 D < X.tau) ∨
      bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨
      ∃ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ X.size e) ∧
        (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) ∧
        ∃ p ∈ Sweep.survivorParts8,
          p.1 = i ∧
          p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          ∃ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀)) := by
  sorry
theorem thm_tj7 {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot)
    (augVol polyVol : Knot → TaitDatum 7 → (Fin 7 → Bool) → ℝ) (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (h_diagram : ∀ K, twistNumber K = 7 → ∃ X, Realizes K X)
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
      ∀ vStar : NerveEdgeId 7,
        ∃ θ : PolyEdge 7 → ℝ,
          (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧
          polyVol K X diag ≤
            ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p)))
    (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size)
    (h_tutte : TutteCountSeven)
    (h_snappy : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ →
      Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 →
      vol K ≤ (s.2.2.2 : ℝ) / 1000000) :
    ∀ K, twistNumber K = 7 → 17 ≤ crossingNumber K →
      vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry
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
    (h_tutte : TutteCountEight)
    (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X)
    (hsnappy_bound : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)) :
    ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry
theorem tutteCountSeven : TutteCountSeven := by
  sorry
theorem tutteCountEight : TutteCountEight := by
  sorry
theorem prop_t7_reduction_unconditional (σ : Equiv.Perm (Dart 7)) (h_planar : PlanarNonsep σ) : (∃ i < 18, ∃ op < 4, ∃ f : Equiv.Perm (Dart 7), CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 7), MatchesRepTable i σ' ∧ f * σ * f⁻¹ = classOp op σ') ∧ (∀ i < 18, ∀ X : TaitDatum 7, MatchesRepTable i X.σ → (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) → twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true → 17 ≤ X.crossings → (∃ diag : Fin 7 → Bool, CompatibleDiag X diag ∧ ∃ vStar : NerveEdgeId 7, let uv := nerveEdgeEndpoints X.σ diag vStar
  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
  (hemisphereEdges X.σ diag vStar).card = 6 * 7 - 2 - D ∧ nerveThreshold 7 D < X.tau) ∨ bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨ (X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨ ∃ s ∈ Sweep.snappy7, s.1 = i ∧ Sweep.labList X.lab = s.2.1 ∧ List.ofFn X.size = s.2.2.1 ∧ (s.2.2.2 : ℝ) / 1000000 < 2 * Real.pi * Real.log (X.tau : ℝ)) := by
  sorry
theorem prop_t8_first_stage_unconditional (σ : Equiv.Perm (Dart 8)) (h_planar : PlanarNonsep σ) : (∃ i < 62, ∃ op < 4, ∃ f : Equiv.Perm (Dart 8), CommutesAlpha f ∧ ∃ σ' : Equiv.Perm (Dart 8), MatchesRepTable8 i σ' ∧ f * σ * f⁻¹ = classOp op σ') ∧ (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ → (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) → twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true → 17 ≤ X.crossings → (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧ ∃ vStar : NerveEdgeId 8, let uv := nerveEdgeEndpoints X.σ diag vStar
  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧ nerveThreshold 8 D < X.tau) ∨ bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨ ∃ a₀ : Fin 8 → ℕ, let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
  IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧ (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) ∧ ∃ p ∈ Sweep.survivorParts8, p.1 = i ∧ p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧ p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧ ∃ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [], (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀)) := by
  sorry
theorem thm_tj7_unconditional_census {Knot : Type} (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ) (Realizes : Knot → TaitDatum 7 → Prop) (mirrorKnot : Knot → Knot) (augVol polyVol : Knot → TaitDatum 7 → (Fin 7 → Bool) → ℝ) (Λ : ℝ → ℝ) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG) (h_diagram : ∀ K, twistNumber K = 7 → ∃ X, Realizes K X) (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ) (h_size_pos : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e) (h_one_bundle : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle) (h_twist_reduced : ∀ K X, Realizes K X → twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true) (h_crossings : ∀ K X, Realizes K X → crossingNumber K = X.crossings) (h_det : ∀ K X, Realizes K X → det K = X.tau) (h_knot : ∀ K X, Realizes K X → linkComponentCount X = 1) (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f)) (h_dual : ∀ K X, Realizes K X → Realizes K X.dual) (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror) (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K) (h_mirror_det : ∀ K, det (mirrorKnot K) = det K) (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K) (h_dehn : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag) (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag → augVol K X diag = 2 * polyVol K X diag) (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag → ∀ vStar : NerveEdgeId 7, ∃ θ : PolyEdge 7 → ℝ, (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧ polyVol K X diag ≤ ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p))) (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size) (h_snappy : ∀ K X, Realizes K X → ∀ s ∈ Sweep.snappy7, MatchesRepTable s.1 X.σ → Sweep.labList X.lab = s.2.1 → List.ofFn X.size = s.2.2.1 → vol K ≤ (s.2.2.2 : ℝ) / 1000000) : ∀ K, twistNumber K = 7 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry
theorem paper_thm2_tj8_unconditional_census {Knot : Type} (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ) (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot) (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ) (Residual8 : Set (TaitDatum 8)) (certVolHi : TaitDatum 8 → ℝ) (h_terminal : ∀ K X, Realizes K X → ∀ i < 62, MatchesRepTable8 i X.σ ∧ 17 ≤ X.crossings ∧ Odd X.tau → ∀ a₀ : Fin 8 → ℕ, let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
  IsCriticalCell 17 S₁ a₀ ∧ (∀ e, a₀ e ≤ X.size e) ∧ (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) → ∀ p ∈ Sweep.survivorParts8, p.1 = i ∧ p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧ p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) → ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [], (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) → (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧ ∃ vStar : NerveEdgeId 8, let uv := nerveEdgeEndpoints X.σ diag vStar
  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧ nerveThreshold 8 D < X.tau) ∨ bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨ X ∈ Residual8) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG) (h_diagram : ∀ K, twistNumber K = 8 → ∃ X, Realizes K X) (h_planar : ∀ K X, Realizes K X → PlanarNonsep X.σ) (h_size_pos : ∀ K X, Realizes K X → ∀ e, 1 ≤ X.size e) (h_one_bundle : ∀ K X, Realizes K X → ∀ e, X.size e = 1 → X.lab e = .bundle) (h_twist_reduced : ∀ K X, Realizes K X → twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true) (h_crossings : ∀ K X, Realizes K X → crossingNumber K = X.crossings) (h_det : ∀ K X, Realizes K X → det K = X.tau) (h_knot : ∀ K X, Realizes K X → linkComponentCount X = 1) (h_relabel : ∀ K X f, CommutesAlpha f → Realizes K X → Realizes K (X.relabel f)) (h_dual : ∀ K X, Realizes K X → Realizes K X.dual) (h_mirror : ∀ K X, Realizes K X → Realizes (mirrorKnot K) X.mirror) (h_mirror_vol : ∀ K, vol (mirrorKnot K) = vol K) (h_mirror_det : ∀ K, det (mirrorKnot K) = det K) (h_mirror_cross : ∀ K, crossingNumber (mirrorKnot K) = crossingNumber K) (h_dehn : ∀ K X diag, Realizes K X → CompatibleDiag X diag → vol K < augVol K X diag) (h_decomp : ∀ K X diag, Realizes K X → CompatibleDiag X diag → augVol K X diag = 2 * polyVol K X diag) (h_ortho : ∀ K X diag, Realizes K X → CompatibleDiag X diag → ∀ vStar : NerveEdgeId 8, ∃ θ : PolyEdge 8 → ℝ, (∀ p ∈ hemisphereEdges X.σ diag vStar, θ p ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧ polyVol K X diag ≤ ∑ p ∈ hemisphereEdges X.σ diag vStar, (Λ (θ p) + Λ (Real.pi / 2 - θ p))) (h_adams : ∀ K X, Realizes K X → vol K < bcbUpper v3 v8 X.size) (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ Residual8 → vol K ≤ certVolHi X) (hsnappy_bound : ∀ X, X ∈ Residual8 → certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)) : ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry
theorem prop_t8_terminal_reduction : ∃ R_all R_knot : Finset (ℕ × ℕ × ℕ × List ℕ), R_all.card = 417798 ∧ R_knot.card = 173628 ∧ R_knot ⊆ R_all ∧ (∀ r ∈ R_all, ∃ g, (r.1, r.2.1, r.2.2.1, g) ∈ Sweep.survivorParts8 ∧ r.2.2.2.length = 8 ∧ ∃ X : TaitDatum 8, MatchesRepTable8 r.1 X.σ ∧ r.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧ r.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧ List.ofFn X.size = r.2.2.2 ∧ (∀ e, 1 ≤ X.size e) ∧ 17 ≤ X.crossings ∧ (r ∈ R_knot ↔ Odd X.tau)) ∧ (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ → (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) → twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true → 17 ≤ X.crossings → ∀ a₀ : Fin 8 → ℕ, let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
  IsCriticalCell 17 S₁ a₀ → (∀ e, a₀ e ≤ X.size e) → (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) → ∀ p ∈ Sweep.survivorParts8, p.1 = i → p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) → p.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) → ∀ cell ∈ Sweep.survivorCellGroups8.getD p.2.2.2 [], (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) → (∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧ ∃ vStar : NerveEdgeId 8, let uv := nerveEdgeEndpoints X.σ diag vStar
  let D := nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2
  (hemisphereEdges X.σ diag vStar).card = 6 * 8 - 2 - D ∧ nerveThreshold 8 D < X.tau) ∨ bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ) ∨ ((i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_all ∧ ((X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨ (i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_knot))) := by
  sorry
def terminalResidual8 (R : Finset (ℕ × ℕ × ℕ × List ℕ)) : Set (TaitDatum 8) := {X : TaitDatum 8 | ∃ i < 62, MatchesRepTable8 i X.σ ∧ (i, (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0), (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0), List.ofFn X.size) ∈ R}
theorem paper_thm2_tj8_composed :
    ∃ R_all R_knot : Finset (ℕ × ℕ × ℕ × List ℕ),
      R_all.card = 417798 ∧ R_knot.card = 173628 ∧ R_knot ⊆ R_all ∧
      (∀ r ∈ R_all, ∃ g, (r.1, r.2.1, r.2.2.1, g) ∈ Sweep.survivorParts8 ∧
        r.2.2.2.length = 8 ∧
        ∃ X : TaitDatum 8, MatchesRepTable8 r.1 X.σ ∧
          r.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          r.2.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          List.ofFn X.size = r.2.2.2 ∧
          (∀ e, 1 ≤ X.size e) ∧ 17 ≤ X.crossings ∧
          (r ∈ R_knot ↔ Odd X.tau)) ∧
      (∀ i < 62, ∀ X : TaitDatum 8, MatchesRepTable8 i X.σ →
        (∀ e, 1 ≤ X.size e) → (∀ e, X.size e = 1 → X.lab e = .bundle) →
        twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true →
        17 ≤ X.crossings →
        ∀ a₀ : Fin 8 → ℕ,
          let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
          IsCriticalCell 17 S₁ a₀ → (∀ e, a₀ e ≤ X.size e) →
          (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) →
          ∀ p ∈ Sweep.survivorParts8,
            p.1 = i →
            p.2.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) →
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
              ((i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_all ∧
                ((X.tau % 2 = 0 ∧ linkComponentCount X ≠ 1) ∨
                  (i, p.2.1, p.2.2.1, List.ofFn X.size) ∈ R_knot))) ∧
      (∀ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
        (Realizes : Knot → TaitDatum 8 → Prop) (mirrorKnot : Knot → Knot)
        (augVol polyVol : Knot → TaitDatum 8 → (Fin 8 → Bool) → ℝ) (Λ : ℝ → ℝ)
        (certVolHi : TaitDatum 8 → ℝ)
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
        (hsnappy_enclose : ∀ K X, Realizes K X → X ∈ terminalResidual8 R_knot →
          vol K ≤ certVolHi X)
        (hsnappy_bound : ∀ X, X ∈ terminalResidual8 R_knot →
          certVolHi X < 2 * Real.pi * Real.log (X.tau : ℝ)),
        ∀ K, twistNumber K = 8 → 17 ≤ crossingNumber K →
          vol K < 2 * Real.pi * Real.log (det K : ℝ)) := by
  sorry
end KnotVolume
