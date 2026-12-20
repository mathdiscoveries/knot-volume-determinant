/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.DefsAndMaps
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Powerset

import KnotVolume.Tactics

/-!
# Plane maps as rotation systems on darts

A plane map with `E` edges is a permutation `σ` of the darts `Dart E = Fin E × Bool`
(the dart `(e, b)` is the end `b` of edge `e`). The edge involution is
`α = oppositeDart : (e, b) ↦ (e, !b)`, the vertices are the `σ`-orbits and the faces are
the orbits of `φ = σ ∘ α` (`facePerm`).

Every notion below is a computable function of `σ`, so that the kernel can evaluate it on the
explicit maps of the census:

* `vertexOf`, `faceOf`: a vertex (face) is named by the least dart code on its orbit;
* `PlanarNonsep`: connected, Euler's formula `V + F = E + 2` (genus `0`), loopless and without a
  cut vertex (a nonseparable planar map in Tutte's sense, for `E ≥ 2`);
* `mapTrees`: the spanning trees of the underlying multigraph, as edge sets;
* the radial graph with one diagonal per edge (`nerveDeg`, `NerveEdge`), the nerve of the
  fully augmented link of a diagram whose reduced Tait map is `σ`.

All orbit walks use `2E` steps (an orbit has at most `2E` darts) and all reachability walks
use `2E` rounds (a path visits at most `2E` vertices), so the functions are exact.
-/

@[expose] public section

namespace KnotVolume

open Finset

variable {E : ℕ}

/-! ### Darts and their codes -/

/-- The code `2e + b` of the dart `(e, b)`; the darts of `E` edges have codes `0, …, 2E - 1`. -/
def dartCode (d : Dart E) : ℕ := 2 * d.1.val + d.2.toNat

theorem dartCode_injective : Function.Injective (dartCode (E := E)) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  simp only [dartCode] at h
  cases b <;> cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
  · have : e = f := Fin.ext (by omega)
    rw [this]
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · have : e = f := Fin.ext (by omega)
    rw [this]

/-- `n`-fold iteration of a function on `ℕ` (kept local so the kernel unfolds it directly). -/
def iterN (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => iterN g n (g x)

theorem mem_allDarts (d : Dart E) : d ∈ allDarts E := by
  refine List.mem_flatMap.2 ⟨d.1, List.mem_finRange _, ?_⟩
  rcases d with ⟨e, b⟩
  cases b <;> simp

/-- The edge involution `α` as a permutation of the darts. -/
def alphaPerm (E : ℕ) : Equiv.Perm (Dart E) :=
  ⟨oppositeDart, oppositeDart,
    fun ⟨_, b⟩ => Prod.ext rfl (Bool.not_not b),
    fun ⟨_, b⟩ => Prod.ext rfl (Bool.not_not b)⟩

@[simp] theorem alphaPerm_apply (d : Dart E) : alphaPerm E d = oppositeDart d := rfl

/-- The face permutation `φ = σ ∘ α` of a rotation system `σ`. -/
def facePerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ * alphaPerm E

/-! ### Orbits: vertices and faces -/

/-- The least dart code met on `n` steps of `g` from `x`, starting from `acc`. -/
def orbitMinAux (g : Dart E → Dart E) : ℕ → Dart E → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => orbitMinAux g n (g x) (min acc (dartCode x))

/-- The name of the `g`-orbit of `d`: the least dart code on it (an orbit of a permutation of
the `2E` darts has at most `2E` darts, so `2E` steps visit all of it). -/
def orbitLabel (g : Dart E → Dart E) (d : Dart E) : ℕ :=
  orbitMinAux g (2 * E) d (dartCode d)

/-- The vertex at the dart `d`: its `σ`-orbit. -/
def vertexOf (σ : Equiv.Perm (Dart E)) (d : Dart E) : ℕ := orbitLabel σ d

/-- The face of the dart `d`: its `φ`-orbit, `φ = σ ∘ α`. -/
def faceOf (σ : Equiv.Perm (Dart E)) (d : Dart E) : ℕ := orbitLabel (facePerm σ) d

/-- The vertices of the map, by name. -/
def vertexIds (σ : Equiv.Perm (Dart E)) : List ℕ :=
  ((allDarts E).filter fun d => vertexOf σ d == dartCode d).map dartCode

/-- The faces of the map, by name. -/
def faceIds (σ : Equiv.Perm (Dart E)) : List ℕ :=
  ((allDarts E).filter fun d => faceOf σ d == dartCode d).map dartCode

/-- The number of vertices. -/
def numVertices (σ : Equiv.Perm (Dart E)) : ℕ := (vertexIds σ).length

/-- The number of faces. -/
def numFaces (σ : Equiv.Perm (Dart E)) : ℕ := (faceIds σ).length

/-- The degree of the vertex named `v` (the number of darts at it). -/
def vertexDegree (σ : Equiv.Perm (Dart E)) (v : ℕ) : ℕ :=
  ((allDarts E).filter fun d => vertexOf σ d == v).length

/-- The length of the face named `f` (the number of darts on it). -/
def faceLength (σ : Equiv.Perm (Dart E)) (f : ℕ) : ℕ :=
  ((allDarts E).filter fun d => faceOf σ d == f).length

/-! ### Connectivity, planarity and nonseparability -/

/-- One round of dart reachability through `σ` and `α`, on a bitmask of dart codes. -/
def dartReachStep (σ : Equiv.Perm (Dart E)) (m : ℕ) : ℕ :=
  (allDarts E).foldl (fun acc d =>
    if m.testBit (dartCode d) then
      acc ||| 1 <<< dartCode (σ d) ||| 1 <<< dartCode (oppositeDart d)
    else acc) m

/-- The group generated by `σ` and `α` is transitive on the darts (the map is connected). -/
def isDartConnected (σ : Equiv.Perm (Dart E)) : Bool :=
  iterN (dartReachStep σ) (2 * E) 1 == 2 ^ (2 * E) - 1

/-- One round of vertex reachability through the edges `e` with `ok e`, on a bitmask of vertex
names. -/
def vertexReachStep (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (m : ℕ) : ℕ :=
  (List.finRange E).foldl (fun acc e =>
    if ok e && (m.testBit (vertexOf σ (e, false)) || m.testBit (vertexOf σ (e, true))) then
      acc ||| 1 <<< vertexOf σ (e, false) ||| 1 <<< vertexOf σ (e, true)
    else acc) m

/-- The edges `e` with `ok e` connect the vertices in `vs`: every vertex of `vs` is reached from
the first one in `2E` rounds. -/
def connectsVertices (σ : Equiv.Perm (Dart E)) (ok : Fin E → Bool) (vs : List ℕ) : Bool :=
  List.casesOn vs true fun u _ =>
    let m := iterN (vertexReachStep σ ok) (2 * E) (1 <<< u)
    vs.all fun v => m.testBit v

/-- No edge has both ends at one vertex. -/
def isLoopless (σ : Equiv.Perm (Dart E)) : Bool :=
  (List.finRange E).all fun e => vertexOf σ (e, false) != vertexOf σ (e, true)

/-- No vertex is a cut vertex: deleting any vertex `v` and its edges leaves the other vertices
connected. -/
def hasNoCutVertex (σ : Equiv.Perm (Dart E)) : Bool :=
  (vertexIds σ).all fun v =>
    connectsVertices σ (fun e => vertexOf σ (e, false) != v && vertexOf σ (e, true) != v)
      ((vertexIds σ).filter (· != v))

/-- Decision procedure for `PlanarNonsep`. -/
def isPlanarNonsepB (σ : Equiv.Perm (Dart E)) : Bool :=
  isDartConnected σ && numVertices σ + numFaces σ == E + 2 && isLoopless σ && hasNoCutVertex σ

/-- `σ` is a nonseparable planar map: connected, of genus `0` (`V - E + F = 2`), loopless and
without cut vertex. For `E ≥ 2` these are the maps of Tutte's census of rooted nonseparable
planar maps. -/
def PlanarNonsep (σ : Equiv.Perm (Dart E)) : Prop := isPlanarNonsepB σ = true

instance (σ : Equiv.Perm (Dart E)) : Decidable (PlanarNonsep σ) :=
  inferInstanceAs (Decidable (_ = true))

/-! ### Spanning trees -/

/-- The spanning trees of the underlying multigraph of `σ`: edge sets with one edge fewer than
there are vertices that connect every vertex. -/
def mapTrees (σ : Equiv.Perm (Dart E)) : Finset (Finset (Fin E)) :=
  (Finset.univ : Finset (Finset (Fin E))).filter fun T =>
    T.card + 1 = numVertices σ ∧ connectsVertices σ (fun e => decide (e ∈ T)) (vertexIds σ) = true

/-! ### Rooted maps, relabelling, duality and mirror image -/

/-- A dart permutation `f` commuting with `α` relabels edges and their ends. -/
def CommutesAlpha (f : Equiv.Perm (Dart E)) : Prop := ∀ d, f (oppositeDart d) = oppositeDart (f d)

/-- Two rooted maps `(σ, r)` and `(σ', r')` are isomorphic when a relabelling `f` of the darts
commuting with `α` carries `σ` to `σ'` and `r` to `r'` (an orientation-preserving map
isomorphism keeping the root). -/
def RootedIso (x y : Equiv.Perm (Dart E) × Dart E) : Prop :=
  ∃ f : Equiv.Perm (Dart E), CommutesAlpha f ∧ (∀ d, f (x.1 d) = y.1 (f d)) ∧ f x.2 = y.2

/-- The dual map: vertices and faces exchanged, `σ* = σ ∘ α` (so `φ* = σ`). -/
def dualPerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ * alphaPerm E

/-- The mirror image: every rotation reversed. -/
def mirrorPerm (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) := σ⁻¹

theorem alphaPerm_mul_self : alphaPerm E * alphaPerm E = 1 :=
  Equiv.ext fun d => by simp [oppositeDart]

theorem dualPerm_dualPerm (σ : Equiv.Perm (Dart E)) : dualPerm (dualPerm σ) = σ := by
  simp only [dualPerm, mul_assoc, alphaPerm_mul_self, mul_one]

theorem mirrorPerm_mirrorPerm (σ : Equiv.Perm (Dart E)) : mirrorPerm (mirrorPerm σ) = σ := by
  simp [mirrorPerm]

/-- The four maps of the class of `σ` under duality and mirror image:
`0` itself, `1` its dual, `2` its mirror image, `3` the mirror image of its dual. -/
def classOp (op : ℕ) (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E) :=
  match op with
  | 0 => σ
  | 1 => dualPerm σ
  | 2 => mirrorPerm σ
  | _ => mirrorPerm (dualPerm σ)

/-! ### The nerve -/

/-- The nerve's vertex for the vertex `v` of the map is `v`; for the face `f` it is `2E + f`. -/
def faceNode (E : ℕ) (f : ℕ) : ℕ := 2 * E + f

/-- The diagonal of edge `e` in the nerve: its two ends when `bundleSide` holds (`b`), the two
faces beside it otherwise (`p`). -/
def diagonalOf (σ : Equiv.Perm (Dart E)) (bundleSide : Bool) (e : Fin E) : ℕ × ℕ :=
  if bundleSide then (vertexOf σ (e, false), vertexOf σ (e, true))
  else (faceNode E (faceOf σ (e, false)), faceNode E (faceOf σ (e, true)))

/-- The edges of the nerve for the diagonal choice `diag`: one corner per dart (its vertex and
its face) and one diagonal per edge. -/
def nerveEdges (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) : List (ℕ × ℕ) :=
  (allDarts E).map (fun d => (vertexOf σ d, faceNode E (faceOf σ d))) ++
    (List.finRange E).map fun e => diagonalOf σ (diag e) e

/-- The degree of a vertex of the nerve: its number of incident nerve edges. -/
def nerveDeg (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (x : ℕ) : ℕ :=
  ((nerveEdges σ diag).filter fun uv => uv.1 == x).length +
    ((nerveEdges σ diag).filter fun uv => uv.2 == x).length

/-! ### Tait data -/

/-- The combinatorial datum of a prime, twist-reduced alternating diagram with `E` twist
regions: the rotation system `σ` of its reduced Tait map `H` (each twist region collapsed to one
edge), the label of each edge (`bundle`: the twist region's crossings are parallel edges of the
Tait graph; `path`: they are a path of edges; a single crossing is listed as a bundle), and the
number of crossings of each twist region. -/
structure TaitDatum (E : ℕ) where
  σ : Equiv.Perm (Dart E)
  lab : Fin E → EdgeLabel
  size : Fin E → ℕ

namespace TaitDatum

/-- The twist regions of a single crossing. -/
def ones (X : TaitDatum E) : Finset (Fin E) := Finset.univ.filter fun e => X.size e = 1

/-- The crossing number of the diagram, `c = ∑ a_e`. -/
def crossings (X : TaitDatum E) : ℕ := ∑ e, X.size e

/-- `τ(X)`, the number of spanning trees of the Tait graph after the series–parallel collapse of
each twist region: `∑_T ∏_{e ∈ A(T)} a_e` over the spanning trees `T` of `H`. -/
def tau (X : TaitDatum E) : ℕ := weightedTauNat (mapTrees X.σ) X.lab X.size

/-- Relabel by a dart permutation `f` commuting with `α`. -/
def relabel (f : Equiv.Perm (Dart E)) (X : TaitDatum E) : TaitDatum E where
  σ := f * X.σ * f⁻¹
  lab := fun e => X.lab (f⁻¹ (e, false)).1
  size := fun e => X.size (f⁻¹ (e, false)).1

/-- The label of a twist region in the other Tait graph: bundles and paths exchange, and a
single crossing stays a bundle. -/
def dualLabel (l : EdgeLabel) (k : ℕ) : EdgeLabel :=
  if k = 1 then .bundle else EdgeLabel.casesOn l .path .bundle

/-- The datum read from the other checkerboard (Tait) graph. -/
def dual (X : TaitDatum E) : TaitDatum E where
  σ := dualPerm X.σ
  lab := fun e => dualLabel (X.lab e) (X.size e)
  size := X.size

/-- The datum of the diagram reflected in a line of the projection plane. -/
def mirror (X : TaitDatum E) : TaitDatum E where
  σ := mirrorPerm X.σ
  lab := X.lab
  size := X.size

end TaitDatum

/-! ### Admissibility of a datum (merge-free, part minimums, twist-reduced) -/

/-- Whether the edge `e` may carry a bundle diagonal: it is a bundle or a single crossing. -/
def canBundle (s : Fin E → EdgeLabel) (ones : Fin E → Bool) (e : Fin E) : Bool :=
  decide (s e = .bundle) || ones e

/-- Whether the edge `e` may carry a path diagonal: it is a path or a single crossing. -/
def canPath (s : Fin E → EdgeLabel) (ones : Fin E → Bool) (e : Fin E) : Bool :=
  decide (s e = .path) || ones e

/-- Two twist regions would share a bigon whatever the sizes: two bundles on a face of length
`2`, or two paths at a vertex of degree `2`. -/
def forcedMerge (σ : Equiv.Perm (Dart E)) (s : Fin E → EdgeLabel) : Bool :=
  (allDarts E).any fun d =>
    (faceLength σ (faceOf σ d) == 2 && decide (s d.1 = .bundle) &&
        decide (s (facePerm σ d).1 = .bundle) && (facePerm σ d) != d) ||
      (vertexDegree σ (vertexOf σ d) == 2 && decide (s d.1 = .path) &&
        decide (s (σ d).1 = .path) && σ d != d)

/-- The least size of each twist region in a merge-free labelling: `2` for a path, `2` for a
bundle at a vertex of degree `2` whose other edge is a path, `1` otherwise. -/
def minimumSize (σ : Equiv.Perm (Dart E)) (s : Fin E → EdgeLabel) (e : Fin E) : ℕ :=
  if s e = .path then 2 else
    if (allDarts E).any (fun d => d.1 == e && vertexDegree σ (vertexOf σ d) == 2 &&
        decide (s (σ d).1 = .path)) then 2 else 1

/-- No two twist regions with parallel crossings: no two edges that may both carry a bundle
diagonal have the same two ends, and no two edges that may both carry a path diagonal have the
same two faces beside them (a single crossing may carry either). Equivalently every choice of
diagonals is simplicial. -/
def twistReduced (σ : Equiv.Perm (Dart E)) (s : Fin E → EdgeLabel) (ones : Fin E → Bool) :
    Bool :=
  (List.finRange E).all fun e => (List.finRange E).all fun f =>
    e == f ||
      !((canBundle s ones e && canBundle s ones f &&
          (diagonalOf σ true e == diagonalOf σ true f ||
            diagonalOf σ true e == (diagonalOf σ true f).swap)) ||
        (canPath s ones e && canPath s ones f &&
          (diagonalOf σ false e == diagonalOf σ false f ||
            diagonalOf σ false e == (diagonalOf σ false f).swap)))

/-- The combinatorial conditions on the datum of a prime, twist-reduced alternating diagram:
the labelling is merge-free, every size is at least its minimum and a single crossing is a
bundle, and the part with single crossings `S₁ = {e : a_e = 1}` is twist-reduced. -/
structure Admissible (X : TaitDatum E) : Prop where
  merge_free : forcedMerge X.σ X.lab = false
  size_ge : ∀ e, minimumSize X.σ X.lab e ≤ X.size e
  one_bundle : ∀ e, X.size e = 1 → X.lab e = .bundle
  twist_reduced : twistReduced X.σ X.lab (fun e => decide (X.size e = 1)) = true

/-- A choice of diagonals compatible with the datum: each twist region of two or more crossings
takes its own diagonal, a single crossing either. -/
def CompatibleDiag (X : TaitDatum E) (diag : Fin E → Bool) : Prop :=
  ∀ e, X.size e ≠ 1 → diag e = decide (X.lab e = .bundle)

/-! ### Right-angled ideal polyhedron `P(σ, diag)` and hemisphere–hemisphere edges -/

/-- An edge of the nerve triangulation `N(σ, diag)` (equivalently, an ideal vertex of the
`4`-valent right-angled ideal polyhedron `P(σ, diag)`): either a corner edge at dart `d`
(`Sum.inl d`) or the crossing-circle diagonal of map edge `e` (`Sum.inr e`). -/
abbrev NerveEdgeId (E : ℕ) := Dart E ⊕ Fin E

/-- The two nerve-vertex endpoints `(u, v)` of a nerve edge `e` in `N(σ, diag)`. -/
def nerveEdgeEndpoints (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) :
    NerveEdgeId E → ℕ × ℕ
  | .inl d => (vertexOf σ d, faceNode E (faceOf σ d))
  | .inr e => diagonalOf σ (diag e) e

/-- The `2E` shaded (dark) triangular faces of `P(σ, diag)`: two per map edge `e`, indexed by
`Dart E = Fin E × Bool`. -/
abbrev DarkTri (E : ℕ) := Dart E

/-- The three nerve edges (ideal vertices of `P(σ, diag)`) bounding dark triangle `τ = (e, b)`. -/
def darkTriVerts (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (τ : DarkTri E) :
    Fin 3 → NerveEdgeId E
  | 0 => .inr τ.1
  | 1 => .inl τ
  | 2 => .inl (if diag τ.1 then σ (oppositeDart τ) else σ τ)

/-- The `6E` edges of the `4`-valent right-angled ideal polyhedron `P(σ, diag)`:
three per dark triangle `τ` (one opposite each ideal vertex `k : Fin 3` of `τ`). -/
abbrev PolyEdge (E : ℕ) := DarkTri E × Fin 3

/-- The white face (nerve vertex) of `P(σ, diag)` incident to polyhedron edge `(τ, k)`. -/
def polyEdgeWhiteFace (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool) (p : PolyEdge E) : ℕ :=
  match p.2 with
  | 0 => if diag p.1.1 then faceNode E (faceOf σ p.1) else vertexOf σ p.1
  | 1 =>
      if diag p.1.1 then vertexOf σ (oppositeDart p.1)
      else faceNode E (faceOf σ (oppositeDart p.1))
  | 2 => if diag p.1.1 then vertexOf σ p.1 else faceNode E (faceOf σ p.1)

/-- Whether ideal vertex `vStar` lies on dark triangle `τ` of `P(σ, diag)`. -/
def memDarkTri (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool)
    (vStar : NerveEdgeId E) (τ : DarkTri E) : Bool :=
  darkTriVerts σ diag τ 0 == vStar || darkTriVerts σ diag τ 1 == vStar || darkTriVerts σ diag τ 2 == vStar

/-- The finite set of hemisphere–hemisphere edges of `P(σ, diag)` when ideal vertex `vStar` is placed
at `∞` in upper half-space: all polyhedron edges whose incident dark triangle and white face are
both non-vertical (neither contains `vStar`). -/
def hemisphereEdges (σ : Equiv.Perm (Dart E)) (diag : Fin E → Bool)
    (vStar : NerveEdgeId E) : Finset (PolyEdge E) :=
  Finset.univ.filter fun p =>
    memDarkTri σ diag vStar p.1 = false ∧
    polyEdgeWhiteFace σ diag p ≠ (nerveEdgeEndpoints σ diag vStar).1 ∧
    polyEdgeWhiteFace σ diag p ≠ (nerveEdgeEndpoints σ diag vStar).2

/-! ### Medial-graph strand walk and link component count -/

/-- Mod-2 effective medial state of a twist region `e`: odd twist size acts as a crossing, even
bundle turns back at each end (deletion / `A`-smoothing), even path runs parallel along both
sides (contraction / `B`-smoothing). -/
inductive EdgeState where
  | cross
  | del
  | con
  deriving DecidableEq, Repr

/-- Effective mod-2 medial state of twist region `e` in a Tait datum `X`. -/
def edgeStateOf (X : TaitDatum E) (e : Fin E) : EdgeState :=
  if X.size e % 2 = 1 then .cross
  else EdgeLabel.casesOn (X.lab e) .del .con

/-- Code `4e + 2b + s` of a medial half-strand `((e, b), s) : Dart E × Bool`. -/
def strandCode (p : Dart E × Bool) : ℕ := 2 * dartCode p.1 + p.2.toNat

/-- All `4E` medial half-strands of an `E`-edge plane map. -/
def allStrands (E : ℕ) : List (Dart E × Bool) :=
  (allDarts E).flatMap fun d => [(d, false), (d, true)]

/-- The medial corner involution on `Dart E × Bool`: pairs the right side (`true`) of dart `d`
with the left side (`false`) of `σ d` around the vertex. -/
def medialCornerInv (σ : Equiv.Perm (Dart E)) : Equiv.Perm (Dart E × Bool) where
  toFun p := if p.2 then (σ p.1, false) else (σ⁻¹ p.1, true)
  invFun p := if p.2 then (σ p.1, false) else (σ⁻¹ p.1, true)
  left_inv := fun ⟨d, b⟩ =>
    Bool.casesOn b (Prod.ext (σ.apply_symm_apply d) rfl) (Prod.ext (σ.symm_apply_apply d) rfl)
  right_inv := fun ⟨d, b⟩ =>
    Bool.casesOn b (Prod.ext (σ.apply_symm_apply d) rfl) (Prod.ext (σ.symm_apply_apply d) rfl)

/-- The medial edge involution on `Dart E × Bool` determined by an edge-state assignment `st`. -/
def medialEdgeInv (st : Fin E → EdgeState) : Equiv.Perm (Dart E × Bool) where
  toFun p :=
    ((p.1.1, match st p.1.1 with | .del => p.1.2 | _ => !p.1.2),
     match st p.1.1 with | .cross => p.2 | _ => !p.2)
  invFun p :=
    ((p.1.1, match st p.1.1 with | .del => p.1.2 | _ => !p.1.2),
     match st p.1.1 with | .cross => p.2 | _ => !p.2)
  left_inv := fun ⟨⟨e, b⟩, s⟩ =>
    EdgeState.casesOn
      (motive := fun x =>
        (((e, match x with
            | .del => (match x with | .del => b | _ => !b)
            | _ => !(match x with | .del => b | _ => !b)),
          match x with
            | .cross => (match x with | .cross => s | _ => !s)
            | _ => !(match x with | .cross => s | _ => !s)) : Dart E × Bool) =
        ((e, b), s))
      (st e)
      (Prod.ext (Prod.ext rfl (Bool.not_not b)) rfl)
      (Prod.ext rfl (Bool.not_not s))
      (Prod.ext (Prod.ext rfl (Bool.not_not b)) (Bool.not_not s))
  right_inv := fun ⟨⟨e, b⟩, s⟩ =>
    EdgeState.casesOn
      (motive := fun x =>
        (((e, match x with
            | .del => (match x with | .del => b | _ => !b)
            | _ => !(match x with | .del => b | _ => !b)),
          match x with
            | .cross => (match x with | .cross => s | _ => !s)
            | _ => !(match x with | .cross => s | _ => !s)) : Dart E × Bool) =
        ((e, b), s))
      (st e)
      (Prod.ext (Prod.ext rfl (Bool.not_not b)) rfl)
      (Prod.ext rfl (Bool.not_not s))
      (Prod.ext (Prod.ext rfl (Bool.not_not b)) (Bool.not_not s))

/-- Oriented two-step medial walk permutation `C ∘ E` on `Dart E × Bool`. Each undirected link
component corresponds to two opposite-orientation orbits of `medialPerm`. -/
def medialPerm (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) :
    Equiv.Perm (Dart E × Bool) :=
  medialCornerInv σ * medialEdgeInv st

/-- Least strand code encountered in `n` steps of `g`. -/
def strandOrbitMinAux (g : Dart E × Bool → Dart E × Bool) :
    ℕ → Dart E × Bool → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, x, acc => strandOrbitMinAux g n (g x) (min acc (strandCode x))

/-- Name of the `g`-orbit of medial half-strand `p`: the least strand code on its orbit. -/
def strandOrbitLabel (g : Dart E × Bool → Dart E × Bool) (p : Dart E × Bool) : ℕ :=
  strandOrbitMinAux g (4 * E) p (strandCode p)

/-- Number of directed orbits of `medialPerm σ st` on `Dart E × Bool`. -/
def medialOrbitCount (σ : Equiv.Perm (Dart E)) (st : Fin E → EdgeState) : ℕ :=
  ((allStrands E).filter fun p => strandOrbitLabel (medialPerm σ st) p == strandCode p).length

/-- Number of link components of the alternating diagram represented by `X : TaitDatum E`,
computed directly by walking the medial strands of `(X.σ, X.lab, X.size)`. A knot has
`linkComponentCount X = 1`. -/
def linkComponentCount (X : TaitDatum E) : ℕ :=
  medialOrbitCount X.σ (edgeStateOf X) / 2

end KnotVolume
