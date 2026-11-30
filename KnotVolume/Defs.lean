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

end KnotVolume
