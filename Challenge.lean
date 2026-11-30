/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Relation

@[expose] public section

namespace KnotVolume

open Finset Filter Topology
inductive EdgeLabel where
  | bundle
  | path
def isActiveBool {E : Type*} [DecidableEq E] (s : E → EdgeLabel) (T : Finset E) (e : E) : Bool :=
  match s e with
  | .bundle => decide (e ∈ T)
  | .path => decide (e ∉ T)
def activeSet {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (T : Finset E) : Finset E :=
  Finset.univ.filter (fun e => isActiveBool s T e = true)
def treeTermNat {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (a : E → ℕ) (T : Finset E) : ℕ :=
  ∏ e ∈ activeSet s T, a e
def weightedTauNat {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) : ℕ :=
  ∑ T ∈ trees, treeTermNat s a T
def treeTermReal {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (a : E → ℝ) (T : Finset E) : ℝ :=
  ∏ e ∈ activeSet s T, a e
def weightedTauReal {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℝ) : ℝ :=
  ∑ T ∈ trees, treeTermReal s a T
structure FinMultigraph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n
def FinMultigraph.IsLoopless {n m : ℕ} (H : FinMultigraph n m) : Prop :=
  ∀ e : Fin m, (H.endpoints e).1 ≠ (H.endpoints e).2
def FinMultigraph.adjOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (u v : Fin n) : Prop :=
  ∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨
           ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u)
def FinMultigraph.ConnectedOn {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (H.adjOn T) u v
def FinMultigraph.HasNoBridges {n m : ℕ} (H : FinMultigraph n m) : Prop :=
  ∀ e : Fin m, H.ConnectedOn (Finset.univ.erase e)
def FinMultigraph.IsSpanningTree {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m)) : Prop :=
  T.card + 1 = n ∧ H.ConnectedOn T
def FinMultigraph.adjOnBool {n m : ℕ} (H : FinMultigraph n m) (T : Finset (Fin m))
    (u v : Fin n) : Bool :=
  decide (∃ e ∈ T, ((H.endpoints e).1 = u ∧ (H.endpoints e).2 = v) ∨
                   ((H.endpoints e).1 = v ∧ (H.endpoints e).2 = u))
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
def RotationSystem.toMultigraph {n m : ℕ} (R : RotationSystem n m) : FinMultigraph n m :=
  ⟨R.edges⟩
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
def RotationSystem.faceNext {n m : ℕ} (R : RotationSystem n m) (d : Dart m) : Dart m :=
  R.sigmaDart (oppositeDart d)
def RotationSystem.traceOrbit {n m : ℕ} (R : RotationSystem n m) (start : Dart m) :
    ℕ → Dart m → List (Dart m) → List (Dart m)
  | 0, _, acc => acc.reverse
  | fuel + 1, cur, acc =>
      let acc' := cur :: acc
      let nxt := R.faceNext cur
      if nxt = start then acc'.reverse
      else R.traceOrbit start fuel nxt acc'
def allDarts (m : ℕ) : List (Dart m) :=
  (List.finRange m).flatMap (fun e => [(e, false), (e, true)])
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
def RotationSystem.vertexDegrees {n m : ℕ} (R : RotationSystem n m) : List ℕ :=
  sortNatList ((List.finRange n).map (fun v => (R.rot v).length))
def RotationSystem.faceSizes {n m : ℕ} (R : RotationSystem n m) : List ℕ :=
  sortNatList (R.traceFaces.map List.length)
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
def maxTwist {E : Type*} [Fintype E] (a : E → ℕ) : ℕ :=
  Finset.univ.sup a
noncomputable def bcbUpper {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ :=
  (∑ e : E, bcbWeightCons v3 v8 (a e)) - bcbCutCons v3 (maxTwist a)
noncomputable def bcbPrinted {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) : ℝ :=
  (∑ e : E, bcbWeightPrint v3 v8 (a e)) - bcbCutPrint v3 (maxTwist a)
noncomputable def nerveBound (G : ℝ) (t D : ℕ) : ℝ :=
  2 * ((6 * t - 2 - D : ℤ) : ℝ) * G
section
variable {E : Type*} [Fintype E] [DecidableEq E]
def edgeActiveCount (trees : Finset (Finset E)) (s : E → EdgeLabel) (e : E) : ℕ :=
  (trees.filter (fun T => e ∈ activeSet s T)).card
def activeCountClass (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E)
    (k : ℕ) : Finset (Finset E) :=
  trees.filter (fun T => (activeSet s T ∩ F).card = k)
noncomputable def boundAReal (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (F : Finset E) (a : E → ℝ) : ℝ :=
  (trees.card : ℝ) * ∏ e ∈ F, (a e) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ))
noncomputable def boundBReal (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (F : Finset E) (a : E → ℝ) : ℝ :=
  ∑ k ∈ trees.image (fun T => (activeSet s T ∩ F).card),
    boundAReal (activeCountClass trees s F k) s F a
end
section
variable {E : Type*} [Fintype E] [DecidableEq E]
def coeffActiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ :=
  ∑ T ∈ trees.filter (fun T => e ∈ activeSet s T), ∏ e' ∈ (activeSet s T).erase e, a e'
def coeffInactiveNat (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) (e : E) : ℕ :=
  ∑ T ∈ trees.filter (fun T => e ∉ activeSet s T), ∏ e' ∈ activeSet s T, a e'
def MatchesPart (S₁ : Finset E) (a : E → ℕ) : Prop :=
  (∀ e ∈ S₁, a e = 1) ∧ (∀ e ∈ S₁ᶜ, 2 ≤ a e)
def IsCriticalCell (cMin : ℕ) (S₁ : Finset E) (a : E → ℕ) : Prop :=
  MatchesPart S₁ a ∧ cMin ≤ ∑ e : E, a e ∧ ((∀ e ∈ S₁ᶜ, a e ≤ 5) ∨ ∑ e : E, a e = cMin)
end
noncomputable def catalanG : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1) ^ 2)
noncomputable def v8 : ℝ := 4 * catalanG
noncomputable def v3 : ℝ :=
  (Real.sqrt 3 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (3 * (k : ℝ) + 1) ^ 2 + 1 / (3 * (k : ℝ) + 2) ^ 2)
structure NervePolyhedronHyp (vol : ℝ) (t d₁ d₂ : ℕ) (Λ : ℝ → ℝ) : Prop where
  hd₁ : 2 ≤ d₁
  hd₂ : 2 ≤ d₂
  hbound : d₁ + d₂ ≤ 6 * t - 2
  exists_polyhedron :
    ∃ (volP : ℝ) (θ : Fin (6 * t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2)) → ℝ),
      vol < 2 * volP ∧
      (∀ i, θ i ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) ∧ volP ≤ ∑ i, (Λ (θ i) + Λ (Real.pi / 2 - θ i))
noncomputable def nerveThreshold (t D : ℕ) : ℕ :=
  Nat.floor (Real.exp (((6 * t - 2 - D : ℕ) : ℝ) * catalanG / Real.pi))
def tutteRooted (E : ℕ) : ℕ :=
  2 * (3 * E - 3).factorial / (E.factorial * (2 * E - 1).factorial)
def bondGraph (t : ℕ) : FinMultigraph 2 t :=
  ⟨fun _ => (0, 1)⟩
def bond7Sizes : Fin 7 → ℕ := ![5, 2, 2, 2, 2, 2, 2]
def bond8Sizes : Fin 8 → ℕ := ![3, 2, 2, 2, 2, 2, 2, 2]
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
def sigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]
def edgeSigmaE8_76 : Fin 8 → Fin 8 := ![3, 2, 1, 0, 5, 4, 6, 7]
def flipSigmaE8_76 : Fin 8 → Bool := ![true, false, false, true, true, true, true, false]
def badSigmaE8_76 : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]
def sizesE8_76_U : Fin 8 → ℕ := ![4, 6, 4, 6, 2, 2, 3, 7]
def sizesE8_76_W : Fin 8 → ℕ := ![6, 4, 6, 4, 2, 2, 3, 7]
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
def mirrorIntervalE8_76_scaled : ℕ × ℕ :=
  (34068064138668310, 34068064139101770)
structure AlternatingHyperbolicKnot where
  twistNumber : ℕ
  crossingNumber : ℕ
  vol : ℝ
  det : ℕ
  det_odd : Odd det
structure TwistReducedConfig (t : ℕ) where
  nVerts : ℕ
  nVerts_pos : 0 < nVerts
  H : FinMultigraph nVerts t
  connected : H.ConnectedOn Finset.univ
  loopless : H.IsLoopless
  bridgeless : H.HasNoBridges
  lab : Fin t → EdgeLabel
  S₁ : Finset (Fin t)
  sizes : Fin t → ℕ
  matchesPart : MatchesPart S₁ sizes
  d₁ : ℕ
  d₂ : ℕ
def TwistReducedConfig.tau {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  weightedTauNat cfg.H.spanningTrees cfg.lab cfg.sizes
def TwistReducedConfig.crossings {t : ℕ} (cfg : TwistReducedConfig t) : ℕ :=
  ∑ e : Fin t, cfg.sizes e
structure TwistReducedAtlasHyp (t : ℕ) (K : AlternatingHyperbolicKnot) : Prop where
  ht : K.twistNumber = t
  hc : 17 ≤ K.crossingNumber
  exists_config : ∃ cfg : TwistReducedConfig t,
    cfg.crossings = K.crossingNumber ∧ K.det = cfg.tau
structure PublishedVolumeBoundsHyp (t : ℕ) (Λ : ℝ → ℝ)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t) : Prop where
  nerve_polyhedron : NervePolyhedronHyp K.vol t cfg.d₁ cfg.d₂ Λ
  adams_bcb : K.vol < bcbUpper v3 v8 cfg.sizes
def CriticalCellDecidedByBounds {t : ℕ} (cfg : TwistReducedConfig t) (a₀ : Fin t → ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin t),
      {x | σ x ≠ x} ⊆ ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧
      AntivaryOn (fun e => (edgeActiveCount cfg.H.spanningTrees cfg.lab e : ℝ) /
        (cfg.H.spanningTrees.card : ℝ)) (fun e => (a₀ (σ e) : ℝ))
        ((cfg.S₁ᶜ : Finset (Fin t)) : Set (Fin t)) ∧
      ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) <
          boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ (σ e) : ℝ)) ∨
       bcbUpper v3 v8 a₀ <
          2 * Real.pi * Real.log (boundAReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ
            (fun e => (a₀ (σ e) : ℝ))))) ∨
  ((nerveThreshold t (cfg.d₁ + cfg.d₂) : ℝ) <
      boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ (fun e => (a₀ e : ℝ)) ∨
   bcbUpper v3 v8 a₀ <
      2 * Real.pi * Real.log (boundBReal cfg.H.spanningTrees cfg.lab cfg.S₁ᶜ
        (fun e => (a₀ e : ℝ))))
def RowDecidedInExpansion {t : ℕ} (cfg : TwistReducedConfig t) : Prop :=
  ∃ a₁ : Fin t → ℕ,
    MatchesPart cfg.S₁ a₁ ∧
    (∀ e, a₁ e ≤ cfg.sizes e) ∧
    (∀ e, a₁ e = cfg.sizes e ∨ (5 ≤ a₁ e ∧ a₁ e < cfg.sizes e)) ∧
    (nerveThreshold t (cfg.d₁ + cfg.d₂) < weightedTauNat cfg.H.spanningTrees cfg.lab a₁ ∨
     bcbUpper v3 v8 a₁ < 2 * Real.pi * Real.log (weightedTauNat cfg.H.spanningTrees cfg.lab a₁ : ℝ))
def EliminationSweepCert (t : ℕ) (Residual : Set (TwistReducedConfig t)) : Prop :=
  ∀ cfg : TwistReducedConfig t,
    17 ≤ cfg.crossings → Odd cfg.tau →
    ∀ a₀ : Fin t → ℕ,
      IsCriticalCell 17 cfg.S₁ a₀ →
      (∀ e, a₀ e ≤ cfg.sizes e) →
      (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
      CriticalCellDecidedByBounds cfg a₀ ∨
      RowDecidedInExpansion cfg ∨
      cfg ∈ Residual
def SnapPyEnclosureCert (t : ℕ) (Residual : Set (TwistReducedConfig t)) (maxRatio : ℝ) : Prop :=
  ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t),
    cfg ∈ Residual → K.det = cfg.tau →
    ∃ vol_hi : ℝ, K.vol ≤ vol_hi ∧ vol_hi < 2 * Real.pi * Real.log (K.det : ℝ) ∧
      vol_hi ≤ maxRatio * (2 * Real.pi * Real.log (K.det : ℝ))
theorem bcbPrinted_le_bcbUpper {E : Type*} [Fintype E] (v3 v8 : ℝ) (a : E → ℕ) :
    bcbPrinted v3 v8 a ≤ bcbUpper v3 v8 a := by sorry
section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem prod_trees_active_free_eq {α : Type*} [CommMonoid α]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (F : Finset E) (a : E → α) :
    ∏ T ∈ trees, ∏ e ∈ activeSet s T ∩ F, a e =
    ∏ e ∈ F, (a e) ^ (edgeActiveCount trees s e) := by sorry
theorem rpow_prod_trees_eq (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    (∏ T ∈ trees, treeTermReal s a T) ^ ((trees.card : ℝ)⁻¹) =
    ∏ e ∈ S₁ᶜ, (a e) ^ ((edgeActiveCount trees s e : ℝ) / (trees.card : ℝ)) := by sorry
theorem boundA_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s a := by sorry
theorem boundB_le_tau (trees : Finset (Finset E))
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF : ∀ e ∈ S₁ᶜ, 0 ≤ a e) :
    boundBReal trees s S₁ᶜ a ≤ weightedTauReal trees s a := by sorry
omit [Fintype E] in
theorem placement_minimization (F : Finset E) (a β : E → ℝ)
    (ha_pos : ∀ e ∈ F, 0 < a e)
    (hanti : AntivaryOn β a (F : Set E))
    (σ : Equiv.Perm E) (hσ : {x | σ x ≠ x} ⊆ (F : Set E)) :
    ∏ e ∈ F, (a e) ^ (β e) ≤ ∏ e ∈ F, (a (σ e)) ^ (β e) := by sorry
theorem boundA_min_placement_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF_pos : ∀ e ∈ S₁ᶜ, 0 < a e)
    (hanti : AntivaryOn (fun e => (edgeActiveCount trees s e : ℝ) / (trees.card : ℝ)) a
      ((S₁ᶜ : Finset E) : Set E))
    (σ : Equiv.Perm E) (hσ : {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset E) : Set E)) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s (a ∘ σ) := by sorry
theorem boundA_nat_root_le_tau (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℕ) (r : ℕ)
    (hS₁ : ∀ e ∈ S₁, a e = 1)
    (hroot : r ^ trees.card ≤ ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount trees s e)) :
    trees.card * r ≤ weightedTauNat trees s a := by sorry
theorem boundB_nat_root_le_tau (trees : Finset (Finset E))
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℕ) (r : ℕ → ℕ)
    (hS₁ : ∀ e ∈ S₁, a e = 1)
    (hroot : ∀ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
      (r k) ^ (activeCountClass trees s S₁ᶜ k).card ≤
      ∏ e ∈ S₁ᶜ, (a e) ^ (edgeActiveCount (activeCountClass trees s S₁ᶜ k) s e)) :
    ∑ k ∈ trees.image (fun T => (activeSet s T ∩ S₁ᶜ).card),
      (activeCountClass trees s S₁ᶜ k).card * r k ≤ weightedTauNat trees s a := by sorry
theorem lem_tau_bounds (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (S₁ : Finset E) (a : E → ℝ)
    (hS₁ : ∀ e ∈ S₁, a e = 1) (hF_pos : ∀ e ∈ S₁ᶜ, 0 < a e) :
    boundAReal trees s S₁ᶜ a ≤ weightedTauReal trees s a ∧ boundBReal trees s S₁ᶜ a ≤ weightedTauReal trees s a ∧
    (∀ β : E → ℝ, AntivaryOn β a ((S₁ᶜ : Finset E) : Set E) →
      ∀ σ : Equiv.Perm E, {x | σ x ≠ x} ⊆ ((S₁ᶜ : Finset E) : Set E) →
      ∏ e ∈ S₁ᶜ, (a e) ^ (β e) ≤ ∏ e ∈ S₁ᶜ, (a (σ e)) ^ (β e)) := by sorry
end
section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem weightedTauNat_update_eq (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E) (x : ℕ) :
    weightedTauNat trees s (Function.update a e x) =
    coeffActiveNat trees s a e * x + coeffInactiveNat trees s a e := by sorry
theorem coeffActiveNat_pos (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E)
    (hact : ∃ T ∈ trees, e ∈ activeSet s T)
    (ha_pos : ∀ e', 1 ≤ a e') :
    1 ≤ coeffActiveNat trees s a e := by sorry
theorem weightedTauNat_update_succ_ge (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (a : E → ℕ) (e : E)
    (hact : ∃ T ∈ trees, e ∈ activeSet s T)
    (ha_pos : ∀ e', 1 ≤ a e') :
    weightedTauNat trees s a + 1 ≤ weightedTauNat trees s (Function.update a e (a e + 1)) := by sorry
theorem weightedTauNat_mono (trees : Finset (Finset E)) (s : E → EdgeLabel)
    {a b : E → ℕ} (hle : ∀ e, a e ≤ b e) :
    weightedTauNat trees s a ≤ weightedTauNat trees s b := by sorry
theorem weightedTauNat_add_diff_le (trees : Finset (Finset E)) (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    {a b : E → ℕ} (ha_pos : ∀ e, 1 ≤ a e) (hle : ∀ e, a e ≤ b e) :
    weightedTauNat trees s a + ∑ e : E, (b e - a e) ≤ weightedTauNat trees s b := by sorry
theorem weightedTauNat_pos (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (a : E → ℕ) (ha_pos : ∀ e, 1 ≤ a e) :
    1 ≤ weightedTauNat trees s a := by sorry
omit [DecidableEq E] in
theorem bcbUpper_eq_of_ge_five_mod (v3 v8 : ℝ) (a b : E → ℕ)
    (hmod : ∀ e : E, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) :
    bcbUpper v3 v8 b = bcbUpper v3 v8 a := by sorry
omit [DecidableEq E] in
theorem bcbPrinted_eq_of_ge_five_mod (v3 v8 : ℝ) (a b : E → ℕ)
    (hmod : ∀ e : E, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) :
    bcbPrinted v3 v8 b = bcbPrinted v3 v8 a := by sorry
theorem bcbUpper_update_ge_five (v3 v8 : ℝ) (a : E → ℕ) (e : E) (x : ℕ)
    (ha5 : 5 ≤ a e) (hx5 : 5 ≤ x) :
    bcbUpper v3 v8 (Function.update a e x) = bcbUpper v3 v8 a := by sorry
theorem critical_cell_lowering (cMin : ℕ) (S₁ : Finset E) (a : E → ℕ)
    (hpart : MatchesPart S₁ a) (hc : cMin ≤ ∑ e : E, a e) :
    ∃ a₀ : E → ℕ,
      IsCriticalCell cMin S₁ a₀ ∧
      (∀ e : E, a₀ e ≤ a e) ∧
      (∀ e : E, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) := by sorry
theorem vol_det_lift_from_lowered (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel) (v3 v8 : ℝ)
    {a₀ a : E → ℕ} (ha₀_pos : ∀ e, 1 ≤ a₀ e)
    (hle : ∀ e, a₀ e ≤ a e)
    (hmod : ∀ e, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) :
    weightedTauNat trees s a₀ ≤ weightedTauNat trees s a ∧ bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a ∧
    2 * Real.pi * Real.log (weightedTauNat trees s a₀ : ℝ) ≤
      2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) := by sorry
theorem upward_expansion_bound (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    (a₀ : E → ℕ) (ha₀_pos : ∀ e, 1 ≤ a₀ e) (B : ℝ) :
    ∀ a : E → ℕ, (∀ e, a₀ e ≤ a e) →
      Nat.ceil (Real.exp (B / (2 * Real.pi))) + 1 ≤ ∑ e : E, (a e - a₀ e) →
      B < 2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) := by sorry
theorem upward_expansion_finite (trees : Finset (Finset E)) (hne : trees.Nonempty)
    (s : E → EdgeLabel)
    (hact : ∀ e : E, ∃ T ∈ trees, e ∈ activeSet s T)
    (a₀ : E → ℕ) (ha₀_pos : ∀ e, 1 ≤ a₀ e) (B : ℝ) :
    Set.Finite {a : E → ℕ | (∀ e, a₀ e ≤ a e) ∧
      2 * Real.pi * Real.log (weightedTauNat trees s a : ℝ) ≤ B} := by sorry
theorem lem_critical_lowering {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (hnb : H.HasNoBridges)
    (s : Fin m → EdgeLabel) (S₁ : Finset (Fin m)) (v3 v8 : ℝ) :
    (∀ a : Fin m → ℕ, MatchesPart S₁ a → 17 ≤ ∑ e : Fin m, a e →
      ∃ a₀ : Fin m → ℕ,
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ a e) ∧ weightedTauNat H.spanningTrees s a₀ ≤ weightedTauNat H.spanningTrees s a ∧
        bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a) ∧
    (∀ a₀ : Fin m → ℕ, MatchesPart S₁ a₀ → ∀ B : ℝ,
      Set.Finite {a : Fin m → ℕ | (∀ e, a₀ e ≤ a e) ∧
        2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ≤ B}) := by sorry
end
theorem catalanG_bounds :
    (45798279707 : ℝ) / 50000000000 < catalanG ∧ catalanG < (91596559421 : ℝ) / 100000000000 := by sorry
theorem v8_bounds :
    (45798279707 : ℝ) / 12500000000 < v8 ∧ v8 < (91596559421 : ℝ) / 25000000000 := by sorry
theorem sqrt3_bounds :
    (17320508075 : ℝ) / 10000000000 < Real.sqrt 3 ∧ Real.sqrt 3 < (17320508076 : ℝ) / 10000000000 := by sorry
theorem v3_bounds :
    (202988321 : ℝ) / 200000000 < v3 ∧ v3 < (1014941607 : ℝ) / 1000000000 := by sorry
theorem catalanG_div_pi_bounds :
    (29156090400 : ℝ) / 100000000000 < catalanG / Real.pi ∧
    catalanG / Real.pi < (29156090417 : ℝ) / 100000000000 := by sorry
theorem exp_catalanG_div_pi_bounds :
    (13385151519 : ℝ) / 10000000000 < Real.exp (catalanG / Real.pi) ∧
    Real.exp (catalanG / Real.pi) < (6692575761 : ℝ) / 5000000000 := by sorry
theorem orthoscheme_sum_le_catalan (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), Λ θ + Λ (Real.pi / 2 - θ) ≤ catalanG := by sorry
theorem hemisphere_edge_count (t d₁ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    6 * t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6 * t - 2 - (d₁ + d₂) := by sorry
theorem abev_lemma32_equiv (t d₁ d₂ : ℕ) :
    ((3 * (t : ℝ) - 4 - (((d₁ : ℝ) - 3) + ((d₂ : ℝ) - 3)) / 2) * (v8 / 2)) =
    ((6 * (t : ℝ) - 2 - ((d₁ : ℝ) + (d₂ : ℝ))) * catalanG) := by sorry
theorem nerveThreshold_shift (t D : ℕ) :
    nerveThreshold (t + 1) (D + 6) = nerveThreshold t D := by sorry
theorem lem_nerve_bound (vol : ℝ) (t d₁ d₂ det : ℕ) (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hgeo : NervePolyhedronHyp vol t d₁ d₂ Λ) :
    vol < 2 * ((6 * t - 2 - (d₁ + d₂) : ℕ) : ℝ) * catalanG ∧
    (nerveThreshold t (d₁ + d₂) < det → vol < 2 * Real.pi * Real.log (det : ℝ)) := by sorry
theorem nerveThresholds_t5 :
    nerveThreshold 5 9 = 254 ∧ nerveThreshold 5 10 = 190 ∧ nerveThreshold 5 11 = 142 ∧
    nerveThreshold 5 12 = 106 := by sorry
theorem nerveThresholds_t6 :
    nerveThreshold 6 10 = 1093 ∧ nerveThreshold 6 11 = 817 ∧ nerveThreshold 6 12 = 610 ∧
    nerveThreshold 6 13 = 456 ∧ nerveThreshold 6 14 = 340 := by sorry
theorem nerveThresholds_t7_and_margin :
    nerveThreshold 7 10 = 6290 ∧ nerveThreshold 7 11 = 4699 ∧ nerveThreshold 7 12 = 3511 ∧
    nerveThreshold 7 13 = 2623 ∧ nerveThreshold 7 14 = 1959 ∧ nerveThreshold 7 15 = 1464 ∧
    nerveThreshold 7 16 = 1093 ∧ (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16} : Finset ℕ), (1389 : ℝ) / 10000 <
    Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 7 D : ℝ) ∧ (1389 : ℝ) / 10000 <
        ((nerveThreshold 7 D + 1 : ℕ) : ℝ) - Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi)) := by sorry
theorem nerveThresholds_t8_and_margin :
    nerveThreshold 8 10 = 36177 ∧ nerveThreshold 8 11 = 27028 ∧ nerveThreshold 8 12 = 20192 ∧
    nerveThreshold 8 13 = 15085 ∧ nerveThreshold 8 14 = 11270 ∧ nerveThreshold 8 15 = 8420 ∧
    nerveThreshold 8 16 = 6290 ∧ nerveThreshold 8 17 = 4699 ∧ nerveThreshold 8 18 = 3511 ∧
    (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ), (809 : ℝ) / 10000 <
    Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 8 D : ℝ) ∧ (809 : ℝ) / 10000 <
        ((nerveThreshold 8 D + 1 : ℕ) : ℝ) - Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi)) := by sorry
theorem tutte_dvd_all (E : ℕ) (hE : 2 ≤ E) :
    E.factorial * (2 * E - 1).factorial ∣ 2 * (3 * E - 3).factorial := by sorry
theorem tutteRooted_values :
    tutteRooted 2 = 1 ∧ tutteRooted 3 = 2 ∧ tutteRooted 4 = 6 ∧ tutteRooted 5 = 22 ∧ tutteRooted 6 = 91 ∧
    tutteRooted 7 = 408 ∧ tutteRooted 8 = 1938 := by sorry
theorem tutte_e6_orbit_sum_and_fault1 :
    let aut6 : List ℕ := [12, 12, 2, 1, 6, 2, 2, 4, 1, 12, 2, 1, 6, 2, 4, 1]
    aut6.length = 16 ∧
    (aut6.map (fun a => 12 / a)).sum = tutteRooted 6 ∧
    (aut6.tail.map (fun a => 12 / a)).sum ≠ tutteRooted 6 := by
  sorry
theorem bondGraph_spanningTrees_eq (t : ℕ) :
    (bondGraph t).spanningTrees = Finset.univ.image (fun e : Fin t => ({e} : Finset (Fin t))) := by sorry
theorem bondGraph_spanningTrees_card (t : ℕ) :
    (bondGraph t).spanningTrees.card = t := by sorry
theorem bondGraph_weightedTau_all_paths (t : ℕ) (a : Fin t → ℕ) :
    weightedTauNat (bondGraph t).spanningTrees (fun _ => .path) a =
    ∑ i : Fin t, ∏ j ∈ Finset.univ.erase i, a j := by sorry
theorem worked_7bond_check :
    (∑ i : Fin 7, bond7Sizes i) = 17 ∧
    weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 ∧
    bcbUpper v3 v8 bond7Sizes < 2 * Real.pi * Real.log (1024 : ℝ) ∧
    2 * Real.pi * Real.log (1024 : ℝ) < nerveBound catalanG 7 11 ∧ 1024 ≤ nerveThreshold 7 11 ∧
    ¬ (bcbUpper v3 v8 bond7Sizes < Real.pi * Real.log (1024 : ℝ)) := by sorry
theorem worked_8bond_check :
    (∑ i : Fin 8, bond8Sizes i) = 17 ∧
    weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes = 1472 ∧
    Even (weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes) ∧
    bcbUpper v3 v8 bond8Sizes < 2 * Real.pi * Real.log (1472 : ℝ) ∧
    2 * Real.pi * Real.log (1472 : ℝ) < nerveBound catalanG 8 12 ∧ 1472 ≤ nerveThreshold 8 12 := by sorry
theorem witness_E7_21_complete :
    mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] ∧ mapE7_21.faceSizes = [3, 3, 4, 4] ∧
    5 + mapE7_21.traceFaces.length = 7 + 2 ∧ mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] = 1855 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] = 1372 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] ≠ 1857 ∧
    (59325 : ℝ) / 100000 < (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) ∧
    (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) < (59335 : ℝ) / 100000 := by sorry
theorem witness_E8_76_complete :
    mapE8_76.vertexDegrees = [2, 2, 3, 3, 3, 3] ∧ mapE8_76.faceSizes = [3, 4, 4, 5] ∧
    6 + mapE8_76.traceFaces.length = 8 + 2 ∧ mapE8_76.toMultigraph.spanningTrees.card = 35 ∧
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
    cert14E8_76_scaled.length = 14 ∧ (∀ iv ∈ cert14E8_76_scaled,
    iv.1 ≤ 34068064138782110 ∧ 34068064138987970 ≤ iv.2 ∧ iv.2 ≤ 34068064449046666) ∧
    mirrorIntervalE8_76_scaled.1 < 34068064138782110 ∧ 34068064138987970 < mirrorIntervalE8_76_scaled.2 ∧
    ¬ (34068064138782110 + 10000000000000 ≤ mirrorIntervalE8_76_scaled.2) ∧
    (60005 : ℝ) / 100000 < (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) ∧
    (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) < (60015 : ℝ) / 100000 := by sorry
theorem witness_E8_143_ratio :
    Odd (6897 : ℕ) ∧
    (64295 : ℝ) / 100000 < (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) ∧
    (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) < (64305 : ℝ) / 100000 := by sorry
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
  sorry
theorem exp_v3_div_pi_bounds :
    (1381356442 : ℝ) / 1000000000 < Real.exp (v3 / Real.pi) ∧
    Real.exp (v3 / Real.pi) < (1381356446 : ℝ) / 1000000000 := by sorry
theorem burton_thresholds_t7_t8 :
    let ξ : ℝ := Real.exp (5 * v3 / Real.pi)
    let γ : ℝ := (14252996 : ℝ) / 10000000
    Nat.ceil ((7 : ℝ) + ξ ^ 6 - 2 * γ ^ 6) = 16178 ∧
    Nat.ceil ((8 : ℝ) + ξ ^ 7 - 2 * γ ^ 7) = 81399 := by
  sorry
theorem vol_det_of_criticalCellDecided {t : ℕ} (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t)
    (hdet : K.det = cfg.tau)
    (hbds : PublishedVolumeBoundsHyp t Λ K cfg)
    (a₀ : Fin t → ℕ) (hcrit : IsCriticalCell 17 cfg.S₁ a₀)
    (hle : ∀ e, a₀ e ≤ cfg.sizes e)
    (hmod : ∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e))
    (hdec : CriticalCellDecidedByBounds cfg a₀) :
    K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by sorry
theorem vol_det_of_rowDecided {t : ℕ} (Λ : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t)
    (hdet : K.det = cfg.tau)
    (hbds : PublishedVolumeBoundsHyp t Λ K cfg)
    (hdec : RowDecidedInExpansion cfg) :
    K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by sorry
theorem vol_det_of_critical_reduction (t : ℕ) (Λ : ℝ → ℝ)
    (Residual : Set (TwistReducedConfig t)) (maxRatio : ℝ)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = t → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp t K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig t),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp t Λ K cfg)
    (hsweep : EliminationSweepCert t Residual)
    (hsnappy : SnapPyEnclosureCert t Residual maxRatio) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = t → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by sorry
theorem prop_t7_reduction_conditional (Λ : ℝ → ℝ)
    (Residual7 : Set (TwistReducedConfig 7)) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
    HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
    K.twistNumber = 7 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 7 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 7),
    cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 7 Λ K cfg)
    (hsweep : EliminationSweepCert 7 Residual7)
    (hsnappy : SnapPyEnclosureCert 7 Residual7 ((59335 : ℝ) / 100000)) :
    tutteRooted 7 = 408 ∧ nerveThreshold 7 14 = 1959 ∧ mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
    182358 + 169163 = 351521 ∧ 351521 + 72 = 351593 ∧ 300 + 358 = 658 ∧ (∀ K : AlternatingHyperbolicKnot,
    K.twistNumber = 7 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ)) := by sorry
theorem thm_tj7_conditional (Λ : ℝ → ℝ)
    (Residual7 : Set (TwistReducedConfig 7))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 7 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 7),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 7 Λ K cfg)
    (hsweep : EliminationSweepCert 7 Residual7)
    (hsnappy : SnapPyEnclosureCert 7 Residual7 ((59335 : ℝ) / 100000)) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 7 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by sorry
theorem prop_t8_reduction_conditional (Λ : ℝ → ℝ)
    (Residual8 : Set (TwistReducedConfig 8)) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
    HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
    K.twistNumber = 8 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 8 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 8),
    cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 8 Λ K cfg)
    (hsweep : EliminationSweepCert 8 Residual8)
    (hsnappy : SnapPyEnclosureCert 8 Residual8 ((64305 : ℝ) / 100000)) :
    tutteRooted 8 = 1938 ∧ nerveThreshold 8 15 = 8420 ∧ mapE8_76.toMultigraph.spanningTrees.card = 35 ∧
    mapE8_76.isSphereReflectionCert sigmaE8_76 edgeSigmaE8_76 flipSigmaE8_76 = true ∧
    weightedTauNat mapE8_76.toMultigraph.spanningTrees labE8_ppppbbpp sizesE8_76_U = 8393 ∧
    1666548 + 3194188 = 4860736 ∧ 4860736 + 7092 = 4867828 ∧ 173628 + 244170 = 417798 ∧
    (∀ K : AlternatingHyperbolicKnot, K.twistNumber = 8 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ)) := by sorry
theorem thm_tj8_conditional (Λ : ℝ → ℝ)
    (Residual8 : Set (TwistReducedConfig 8))
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Λ (-Real.log (2 * Real.sin u)) u)
    (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber → TwistReducedAtlasHyp 8 K)
    (hbds : ∀ (K : AlternatingHyperbolicKnot) (cfg : TwistReducedConfig 8),
      cfg.crossings = K.crossingNumber → K.det = cfg.tau → PublishedVolumeBoundsHyp 8 Λ K cfg)
    (hsweep : EliminationSweepCert 8 Residual8)
    (hsnappy : SnapPyEnclosureCert 8 Residual8 ((64305 : ℝ) / 100000)) :
    ∀ K : AlternatingHyperbolicKnot,
      K.twistNumber = 8 → 17 ≤ K.crossingNumber →
      K.vol < 2 * Real.pi * Real.log (K.det : ℝ) := by sorry
theorem paper_lem2_tau_bounds {n t : ℕ} (hn : 0 < n) (H : FinMultigraph n t)
    (hconn : H.ConnectedOn Finset.univ) (s : Fin t → EdgeLabel) (S₁ : Finset (Fin t)) :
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
        weightedTauNat H.spanningTrees s a) := by sorry
theorem paper_lem3_critical_lowering {n m : ℕ} (hn : 0 < n) (H : FinMultigraph n m)
    (hconn : H.ConnectedOn Finset.univ) (hloop : H.IsLoopless) (hnb : H.HasNoBridges)
    (s : Fin m → EdgeLabel) (S₁ : Finset (Fin m)) (v3 v8 : ℝ) : (∀ (a : Fin m → ℕ) (e : Fin m) (x : ℕ),
    weightedTauNat H.spanningTrees s (Function.update a e x) =
    coeffActiveNat H.spanningTrees s a e * x + coeffInactiveNat H.spanningTrees s a e) ∧
    (∀ (a : Fin m → ℕ) (e : Fin m), (∀ j, 1 ≤ a j) → 1 ≤ coeffActiveNat H.spanningTrees s a e) ∧
    (∀ a b : Fin m → ℕ, (∀ e, 1 ≤ a e) → (∀ e, a e ≤ b e) →
    weightedTauNat H.spanningTrees s a + ∑ e : Fin m, (b e - a e) ≤ weightedTauNat H.spanningTrees s b) ∧
    (∀ a b : Fin m → ℕ, (∀ e, b e = a e ∨ (5 ≤ a e ∧ 5 ≤ b e)) → bcbUpper v3 v8 b = bcbUpper v3 v8 a ∧
    bcbPrinted v3 v8 b = bcbPrinted v3 v8 a) ∧ (∀ a : Fin m → ℕ, bcbPrinted v3 v8 a ≤ bcbUpper v3 v8 a) ∧
    (∀ a : Fin m → ℕ, MatchesPart S₁ a → 17 ≤ ∑ e : Fin m, a e → ∃ a₀ : Fin m → ℕ, IsCriticalCell 17 S₁ a₀ ∧
    (∀ e, a₀ e ≤ a e) ∧ (∀ e, a₀ e = a e ∨ (5 ≤ a₀ e ∧ a₀ e < a e)) ∧
    weightedTauNat H.spanningTrees s a₀ ≤ weightedTauNat H.spanningTrees s a ∧
    2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a₀ : ℝ) ≤
    2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ∧ bcbUpper v3 v8 a₀ = bcbUpper v3 v8 a ∧
    bcbPrinted v3 v8 a₀ = bcbPrinted v3 v8 a) ∧ (∀ a₀ : Fin m → ℕ, MatchesPart S₁ a₀ → ∀ B : ℝ,
    (∀ a : Fin m → ℕ, (∀ e, a₀ e ≤ a e) →
    Nat.ceil (Real.exp (B / (2 * Real.pi))) + 1 ≤ ∑ e : Fin m, (a e - a₀ e) →
    B < 2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ)) ∧
    Set.Finite {a : Fin m → ℕ | (∀ e, a₀ e ≤ a e) ∧
    2 * Real.pi * Real.log (weightedTauNat H.spanningTrees s a : ℝ) ≤ B}) := by
  sorry
theorem paper_prop3_kernel_checks :
    (∀ (Λ : ℝ → ℝ), (∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) →
    2 * Λ (Real.pi / 4) = catalanG →
    (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), Λ θ + Λ (Real.pi / 2 - θ) ≤ catalanG) ∧
    (∀ (vol : ℝ) (t d₁ d₂ det : ℕ), NervePolyhedronHyp vol t d₁ d₂ Λ →
    vol < 2 * ((6 * t - 2 - (d₁ + d₂) : ℕ) : ℝ) * catalanG ∧
    (nerveThreshold t (d₁ + d₂) < det → vol < 2 * Real.pi * Real.log (det : ℝ)))) ∧
    (∀ t d₁ d₂ : ℕ, 2 ≤ d₁ → 2 ≤ d₂ → d₁ + d₂ ≤ 6 * t - 2 →
    6 * t - 4 - 1 - 1 - (d₁ - 2) - (d₂ - 2) = 6 * t - 2 - (d₁ + d₂)) ∧ (∀ t d₁ d₂ : ℕ,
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
    nerveThreshold 7 16 = 1093 ∧ (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16} : Finset ℕ), (1389 : ℝ) / 10000 <
    Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 7 D : ℝ) ∧ (1389 : ℝ) / 10000 <
    ((nerveThreshold 7 D + 1 : ℕ) : ℝ) - Real.exp (((40 - D : ℕ) : ℝ) * catalanG / Real.pi))) ∧
    (nerveThreshold 8 10 = 36177 ∧ nerveThreshold 8 11 = 27028 ∧ nerveThreshold 8 12 = 20192 ∧
    nerveThreshold 8 13 = 15085 ∧ nerveThreshold 8 14 = 11270 ∧ nerveThreshold 8 15 = 8420 ∧
    nerveThreshold 8 16 = 6290 ∧ nerveThreshold 8 17 = 4699 ∧ nerveThreshold 8 18 = 3511 ∧
    (∀ D ∈ ({10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ), (809 : ℝ) / 10000 <
    Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi) - (nerveThreshold 8 D : ℝ) ∧ (809 : ℝ) / 10000 <
    ((nerveThreshold 8 D + 1 : ℕ) : ℝ) - Real.exp (((46 - D : ℕ) : ℝ) * catalanG / Real.pi))) ∧
    (∀ E : ℕ, 2 ≤ E → E.factorial * (2 * E - 1).factorial ∣ 2 * (3 * E - 3).factorial) ∧
    (tutteRooted 2 = 1 ∧ tutteRooted 3 = 2 ∧ tutteRooted 4 = 6 ∧ tutteRooted 5 = 22 ∧
    tutteRooted 6 = 91 ∧ tutteRooted 7 = 408 ∧ tutteRooted 8 = 1938) ∧
    (let aut6 : List ℕ := [12, 12, 2, 1, 6, 2, 2, 4, 1, 12, 2, 1, 6, 2, 4, 1]; aut6.length = 16 ∧
    (aut6.map (fun a => 12 / a)).sum = tutteRooted 6 ∧
    (aut6.tail.map (fun a => 12 / a)).sum ≠ tutteRooted 6) ∧ (∀ (t : ℕ) (a : Fin t → ℕ),
    weightedTauNat (bondGraph t).spanningTrees (fun _ => .path) a =
    ∑ i : Fin t, ∏ j ∈ Finset.univ.erase i, a j) ∧ ((∑ i : Fin 7, bond7Sizes i) = 17 ∧
    weightedTauNat (bondGraph 7).spanningTrees (fun _ => .path) bond7Sizes = 1024 ∧
    bcbUpper v3 v8 bond7Sizes < 2 * Real.pi * Real.log (1024 : ℝ) ∧
    2 * Real.pi * Real.log (1024 : ℝ) < nerveBound catalanG 7 11 ∧ 1024 ≤ nerveThreshold 7 11 ∧
    ¬ (bcbUpper v3 v8 bond7Sizes < Real.pi * Real.log (1024 : ℝ))) ∧ ((∑ i : Fin 8, bond8Sizes i) = 17 ∧
    weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes = 1472 ∧
    Even (weightedTauNat (bondGraph 8).spanningTrees (fun _ => .path) bond8Sizes) ∧
    bcbUpper v3 v8 bond8Sizes < 2 * Real.pi * Real.log (1472 : ℝ) ∧
    2 * Real.pi * Real.log (1472 : ℝ) < nerveBound catalanG 8 12 ∧ 1472 ≤ nerveThreshold 8 12) ∧
    (mapE7_21.vertexDegrees = [2, 3, 3, 3, 3] ∧ mapE7_21.faceSizes = [3, 3, 4, 4] ∧
    5 + mapE7_21.traceFaces.length = 7 + 2 ∧ mapE7_21.toMultigraph.spanningTrees.card = 24 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] = 1855 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 4, 3, 3, 4] = 1845 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_bbppppp ![2, 1, 4, 4, 4, 4, 4] = 1372 ∧
    weightedTauNat mapE7_21.toMultigraph.spanningTrees labE7_ppppbpp ![3, 3, 3, 3, 3, 4, 4] ≠ 1857 ∧
    (59325 : ℝ) / 100000 < (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) ∧
    (28032822531009273 : ℝ) / 1000000000000000 / (2 * Real.pi * Real.log (1845 : ℝ)) < (59335 : ℝ) / 100000) ∧
    (mapE8_76.vertexDegrees = [2, 2, 3, 3, 3, 3] ∧ mapE8_76.faceSizes = [3, 4, 4, 5] ∧
    6 + mapE8_76.traceFaces.length = 8 + 2 ∧ mapE8_76.toMultigraph.spanningTrees.card = 35 ∧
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
    cert14E8_76_scaled.length = 14 ∧ (∀ iv ∈ cert14E8_76_scaled, iv.1 ≤ 34068064138782110 ∧
    34068064138987970 ≤ iv.2 ∧ iv.2 ≤ 34068064449046666) ∧
    (∃ iv ∈ cert14E8_76_scaled, iv.1 = 34068064138782110) ∧
    (∃ iv ∈ cert14E8_76_scaled, iv.2 = 34068064138987970) ∧
    (∃ iv ∈ cert14E8_76_scaled, iv.2 = 34068064449046666) ∧
    mirrorIntervalE8_76_scaled.1 < 34068064138782110 ∧ 34068064138987970 < mirrorIntervalE8_76_scaled.2 ∧
    ¬ (34068064138782110 + 10000000000000 ≤ mirrorIntervalE8_76_scaled.2) ∧
    (60005 : ℝ) / 100000 < (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) ∧
    (3406806413898797 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (8393 : ℝ)) < (60015 : ℝ) / 100000) ∧
    (Odd (6897 : ℕ) ∧
    (64295 : ℝ) / 100000 < (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) ∧
    (3570710403562563 : ℝ) / 100000000000000 / (2 * Real.pi * Real.log (6897 : ℝ)) < (64305 : ℝ) / 100000) ∧
    (([13, 45, 49, 105, 125, 125, 125, 225, 729] : List ℕ).sum = 1541 ∧ 36787 + 18026 = 54813 ∧
    182358 + 169163 = 351521 ∧ 351521 + 72 = 351593 ∧ ([2, 144, 180, 158, 42, 132] : List ℕ).sum = 658 ∧
    ([0, 80, 80, 52, 16, 72] : List ℕ).sum = 300 ∧ 250 + 108 = 358 ∧ 300 + 358 = 658 ∧
    1666548 + 3194188 = 4860736 ∧ 4860736 + 7092 = 4867828 ∧
    ([232, 1578, 4349, 8539, 12505, 18233, 19456, 24794, 38760, 47157,
    52397, 62336, 59422, 30704, 16608, 8144, 7152, 5408, 24] : List ℕ).sum = 417798 ∧
    ([100, 488, 1534, 2884, 4702, 5184, 6360, 8758, 15862, 18050,
    23132, 24188, 29078, 14480, 8556, 4144, 3392, 2736, 0] : List ℕ).sum = 173628 ∧
    173628 + 244170 = 417798 ∧ 173627 + 1 = 173628 ∧
    ([129, 238834, 83856, 94375, 364, 240] : List ℕ).sum = 417798 ∧
    122732 + 115982 + 76501 + 70480 + 27609 = 413304 ∧ 413304 + 4494 = 417798) ∧
    (∀ γ : ℝ, 0 < γ → γ ^ 5 = (γ + 1) ^ 2 → let ξ : ℝ := Real.exp (5 * v3 / Real.pi);
    (14252995 : ℝ) / 10000000 < γ ∧ γ < (14252997 : ℝ) / 10000000 ∧
    Nat.ceil ((7 : ℝ) + ξ ^ 6 - 2 * γ ^ 6) = 16178 ∧ Nat.ceil ((8 : ℝ) + ξ ^ 7 - 2 * γ ^ 7) = 81399) ∧
    (∀ (Λ : ℝ → ℝ), 2 * Λ (Real.pi / 4) = catalanG →
    (∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Represents : Knot → TwistReducedConfig 7 → Prop)
    (Residual7 : Set (TwistReducedConfig 7)) (certVolHi : TwistReducedConfig 7 → ℝ) (K₀ : Knot),
    twistNumber K₀ = 7 ∧ crossingNumber K₀ = 23 ∧ det K₀ = 1845 ∧
    vol K₀ = (28032822531009273 : ℝ) / 1000000000000000 ∧
    (∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K → ∃ cfg : TwistReducedConfig 7,
    Represents K cfg ∧ cfg.crossings = crossingNumber K ∧ det K = cfg.tau ∧ Odd cfg.tau) ∧
    (∀ (K : Knot) (cfg : TwistReducedConfig 7), Represents K cfg →
    NervePolyhedronHyp (vol K) 7 cfg.d₁ cfg.d₂ Λ ∧ vol K < bcbUpper v3 v8 cfg.sizes) ∧
    (∀ cfg : TwistReducedConfig 7, (∃ K : Knot, Represents K cfg) → 17 ≤ cfg.crossings → Odd cfg.tau →
    ∀ a₀ : Fin 7 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ → (∀ e, a₀ e ≤ cfg.sizes e) →
    (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
    CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual7) ∧
    (∀ (K : Knot) (cfg : TwistReducedConfig 7), Represents K cfg → cfg ∈ Residual7 →
    vol K ≤ certVolHi cfg) ∧ (∀ cfg : TwistReducedConfig 7, cfg ∈ Residual7 →
    certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ))) ∧
    (∃ (Knot : Type) (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Represents : Knot → TwistReducedConfig 8 → Prop)
    (Residual8 : Set (TwistReducedConfig 8)) (certVolHi : TwistReducedConfig 8 → ℝ) (K₀ : Knot),
    twistNumber K₀ = 8 ∧ crossingNumber K₀ = 34 ∧ det K₀ = 8393 ∧
    vol K₀ = (3406806413898797 : ℝ) / 100000000000000 ∧
    (∀ K : Knot, twistNumber K = 8 → 17 ≤ crossingNumber K → ∃ cfg : TwistReducedConfig 8,
    Represents K cfg ∧ cfg.crossings = crossingNumber K ∧ det K = cfg.tau ∧ Odd cfg.tau) ∧
    (∀ (K : Knot) (cfg : TwistReducedConfig 8), Represents K cfg →
    NervePolyhedronHyp (vol K) 8 cfg.d₁ cfg.d₂ Λ ∧ vol K < bcbUpper v3 v8 cfg.sizes) ∧
    (∀ cfg : TwistReducedConfig 8, (∃ K : Knot, Represents K cfg) → 17 ≤ cfg.crossings → Odd cfg.tau →
    ∀ a₀ : Fin 8 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ → (∀ e, a₀ e ≤ cfg.sizes e) →
    (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
    CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual8) ∧
    (∀ (K : Knot) (cfg : TwistReducedConfig 8), Represents K cfg → cfg ∈ Residual8 →
    vol K ≤ certVolHi cfg) ∧ (∀ cfg : TwistReducedConfig 8, cfg ∈ Residual8 →
    certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ)))) := by
  sorry
theorem paper_thm1_tj7_conditional {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Represents : Knot → TwistReducedConfig 7 → Prop) (Λ : ℝ → ℝ) (Residual7 : Set (TwistReducedConfig 7))
    (certVolHi : TwistReducedConfig 7 → ℝ) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
    HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K → ∃ cfg : TwistReducedConfig 7,
    Represents K cfg ∧ cfg.crossings = crossingNumber K ∧ det K = cfg.tau ∧ Odd cfg.tau)
    (hbds : ∀ (K : Knot) (cfg : TwistReducedConfig 7), Represents K cfg →
    NervePolyhedronHyp (vol K) 7 cfg.d₁ cfg.d₂ Λ ∧ vol K < bcbUpper v3 v8 cfg.sizes)
    (hsweep : ∀ cfg : TwistReducedConfig 7, (∃ K : Knot, Represents K cfg) →
    17 ≤ cfg.crossings → Odd cfg.tau → ∀ a₀ : Fin 7 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ →
    (∀ e, a₀ e ≤ cfg.sizes e) → (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
    CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual7)
    (hsnappy_enclose : ∀ (K : Knot) (cfg : TwistReducedConfig 7),
    Represents K cfg → cfg ∈ Residual7 → vol K ≤ certVolHi cfg)
    (hsnappy_bound : ∀ cfg : TwistReducedConfig 7,
    cfg ∈ Residual7 → certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ)) :
    ∀ K : Knot, twistNumber K = 7 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry
theorem paper_thm2_tj8_conditional {Knot : Type}
    (twistNumber crossingNumber det : Knot → ℕ) (vol : Knot → ℝ)
    (Represents : Knot → TwistReducedConfig 8 → Prop) (Λ : ℝ → ℝ) (Residual8 : Set (TwistReducedConfig 8))
    (certVolHi : TwistReducedConfig 8 → ℝ) (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
    HasDerivAt Λ (-Real.log (2 * Real.sin u)) u) (hpi4 : 2 * Λ (Real.pi / 4) = catalanG)
    (hatlas : ∀ K : Knot, twistNumber K = 8 → 17 ≤ crossingNumber K → ∃ cfg : TwistReducedConfig 8,
    Represents K cfg ∧ cfg.crossings = crossingNumber K ∧ det K = cfg.tau ∧ Odd cfg.tau)
    (hbds : ∀ (K : Knot) (cfg : TwistReducedConfig 8), Represents K cfg →
    NervePolyhedronHyp (vol K) 8 cfg.d₁ cfg.d₂ Λ ∧ vol K < bcbUpper v3 v8 cfg.sizes)
    (hsweep : ∀ cfg : TwistReducedConfig 8, (∃ K : Knot, Represents K cfg) →
    17 ≤ cfg.crossings → Odd cfg.tau → ∀ a₀ : Fin 8 → ℕ, IsCriticalCell 17 cfg.S₁ a₀ →
    (∀ e, a₀ e ≤ cfg.sizes e) → (∀ e, a₀ e = cfg.sizes e ∨ (5 ≤ a₀ e ∧ a₀ e < cfg.sizes e)) →
    CriticalCellDecidedByBounds cfg a₀ ∨ RowDecidedInExpansion cfg ∨ cfg ∈ Residual8)
    (hsnappy_enclose : ∀ (K : Knot) (cfg : TwistReducedConfig 8),
    Represents K cfg → cfg ∈ Residual8 → vol K ≤ certVolHi cfg)
    (hsnappy_bound : ∀ cfg : TwistReducedConfig 8,
    cfg ∈ Residual8 → certVolHi cfg < 2 * Real.pi * Real.log (cfg.tau : ℝ)) :
    ∀ K : Knot, twistNumber K = 8 → 17 ≤ crossingNumber K → vol K < 2 * Real.pi * Real.log (det K : ℝ) := by
  sorry

theorem mem_activeSet_iff {E : Type*} [Fintype E] [DecidableEq E]
    (s : E → EdgeLabel) (T : Finset E) (e : E) :
    e ∈ activeSet s T ↔ (s e = .bundle ∧ e ∈ T) ∨ (s e = .path ∧ e ∉ T) := by
  sorry

theorem weightedTauNat_cast {E : Type*} [Fintype E] [DecidableEq E]
    (trees : Finset (Finset E)) (s : E → EdgeLabel) (a : E → ℕ) :
    (weightedTauNat trees s a : ℝ) = weightedTauReal trees s (fun e => (a e : ℝ)) := by
  sorry

theorem bcbWeightCons_eq_of_ge_five (v3 v8 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbWeightCons v3 v8 k = 10 * v3 := by
  sorry

theorem bcbCutCons_eq_of_ge_five (v3 : ℝ) {k : ℕ} (hk : 5 ≤ k) :
    bcbCutCons v3 k = (12110 : ℝ) / 1000 := by
  sorry

theorem catalanG_pos : 0 < catalanG := by
  sorry

end KnotVolume
