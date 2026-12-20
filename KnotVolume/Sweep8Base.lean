/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.MapCensus7
public import KnotVolume.Sweep8Data

import KnotVolume.Tactics

/-!
# Core definitions and soundness for the `t = 8` map census and first-stage sweep

Provides the `t = 8` nerve threshold table (`nerveTable8`), the 62 class-map permutations
(`rep8`), precomputed-tree / precomputed-diagonal fast first-stage sweep checkers
(`checkRepFirstStageFast`, `checkRepFirstStageBits2`–`Bits4`), bitmask conversion (`boolMask`),
sharded `chainLt` merging (`chainLt_slice_merge`), the `t = 8` census completeness theorem
(`census8_complete`), and the first-stage soundness theorem (`checkRepFirstStage_sound`).
-/

@[expose] public section

namespace KnotVolume
namespace Sweep

open Finset

theorem eight_pos : 0 < 8 := by decide

/-- The nerve thresholds `B_8(D)` for `D ∈ 10..18`. -/
def nerveTable8 : List (ℕ × ℕ) :=
  [(10, 36177), (11, 27028), (12, 20192), (13, 15085), (14, 11270),
   (15, 8420), (16, 6290), (17, 4699), (18, 3511)]

theorem nerveTable8_sound {D B : ℕ} (h : (D, B) ∈ nerveTable8) : nerveThreshold 8 D = B := by
  have ht := nerveThresholds_t8_and_margin
  simp only [nerveTable8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2.1
  · exact ht.2.2.2.2.1
  · exact ht.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2.2.1

/-- The `i`-th class map of the `t = 8` census. -/
noncomputable def rep8 (i : ℕ) : Equiv.Perm (Dart 8) :=
  let t := rep8Tables.getD i []
  if h : tableOK eight_pos t = true then permOfTable eight_pos t h else 1

/-- The predicate checked on every entry of `sig8Tree`. -/
noncomputable def sig8Pred (k : ℕ) (v : Sig × List (List ℕ)) : Bool :=
  decide (sigKey v.1 = k) && sigOK nerveTable8 bcbFloor8 8 v.1 v.2

/-! ### Bitmask encoding of boolean lists -/

/-- Little-endian bitmask helper starting at weight `pow`. -/
def boolMaskAux : ℕ → List Bool → ℕ
  | _, [] => 0
  | pow, b :: bs => (if b then pow else 0) + boolMaskAux (2 * pow) bs

/-- Little-endian natural bitmask `∑ i, if l[i] then 2^i else 0`. -/
def boolMask (l : List Bool) : ℕ := boolMaskAux 1 l

theorem boolMaskAux_eq_sum : ∀ {E : ℕ} (pow : ℕ) (f : Fin E → Bool),
    boolMaskAux pow (List.ofFn f) = ∑ e : Fin E, if f e then pow * 2 ^ e.val else 0
  | 0, _, _ => by simp [boolMaskAux]
  | E + 1, pow, f => by
    rw [List.ofFn_succ, boolMaskAux, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    rw [boolMaskAux_eq_sum (2 * pow) (fun i => f i.succ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

theorem boolMask_ofFn {E : ℕ} (f : Fin E → Bool) :
    boolMask (List.ofFn f) = ∑ e : Fin E, if f e then 2 ^ e.val else 0 := by
  simpa [boolMask] using boolMaskAux_eq_sum 1 f

/-! ### Precomputed-tree and precomputed-diagonal first-stage sweep -/

/-- Precomputed-trees Bound A signature. -/
def sigAPre (E : ℕ) (ts : List (List Bool)) (sl ol : List Bool) : List (ℕ × List ℕ) :=
  [classData E ts sl ol]

/-- Precomputed-trees class list for held count `k`. -/
def classListPre (E : ℕ) (ts : List (List Bool)) (sl ol : List Bool) (k : ℕ) : List (List Bool) :=
  ts.filter fun l => heldCount E sl ol l == k

/-- Precomputed-trees Bound B signature. -/
def sigBPre (E : ℕ) (ts : List (List Bool)) (sl ol : List Bool) : List (ℕ × List ℕ) :=
  ((List.range (E + 1)).filter fun k => !(classListPre E ts sl ol k).isEmpty).map fun k =>
    classData E (classListPre E ts sl ol k) sl ol

/-- Signature reusing precomputed spanning trees `ts` and nerve table `ntree`. -/
def sigOfPre (E : ℕ) (ts : List (List Bool)) (ntree : BTree ℕ) (sl ol : List Bool) : Sig :=
  ⟨sigAPre E ts sl ol, sigBPre E ts sl ol, maxCompat ntree sl ol, (oneEdges (E := E) ol).length⟩

theorem sigOfPre_eq {E : ℕ} (σ : Equiv.Perm (Dart E)) {sl ol : List Bool}
    (hs : sl.length = E) (ho : ol.length = E) :
    sigOfPre E (treeLists σ) (nerveTree σ) sl ol = sigOf σ sl ol := by
  unfold sigOfPre sigOf sigAPre sigBPre sigA sigB classKs classListPre classList
  rw [maxCompat_nerveTree_eq σ hs ho]

/-- Fast twist-reduced check reusing precomputed bundle and path diagonal lists of `σ`. -/
def twistReducedPre {E : ℕ} (bDiags pDiags : List (ℕ × ℕ)) (sl ol : List Bool) : Bool :=
  (List.finRange E).all fun e => (List.finRange E).all fun f =>
    e == f ||
      !((canBundle (labOf sl) (fun j => bit ol j.val) e &&
          canBundle (labOf sl) (fun j => bit ol j.val) f &&
          (bDiags.getD e.val (0, 0) == bDiags.getD f.val (0, 0) ||
            bDiags.getD e.val (0, 0) == (bDiags.getD f.val (0, 0)).swap)) ||
        (canPath (labOf sl) (fun j => bit ol j.val) e &&
          canPath (labOf sl) (fun j => bit ol j.val) f &&
          (pDiags.getD e.val (0, 0) == pDiags.getD f.val (0, 0) ||
            pDiags.getD e.val (0, 0) == (pDiags.getD f.val (0, 0)).swap)))

theorem nerveDiags_getD {E : ℕ} (σ : Equiv.Perm (Dart E)) (b : Bool) (e : Fin E) :
    (nerveDiags σ b).getD e.val (0, 0) = diagonalOf σ b e := by
  unfold nerveDiags
  have hlt : e.val < ((List.finRange E).map (diagonalOf σ b)).length := by
    simp [e.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

theorem twistReducedPre_eq {E : ℕ} (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) :
    twistReducedPre (E := E) (nerveDiags σ true) (nerveDiags σ false) sl ol =
      twistReduced σ (labOf sl) (fun j => bit ol j.val) := by
  unfold twistReducedPre twistReduced
  simp only [nerveDiags_getD]

/-- Specification-level first-stage part check: signature matches `sigs` and any non-empty
survivor cell list is recorded in `surv`. -/
noncomputable def checkPartFirstStageSpec {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) (sl ol : List Bool) : Bool :=
  match sigs.find? (sigKey (sigOf σ sl ol)) with
  | none => false
  | some v =>
    decide (v.1 = sigOf σ sl ol) &&
      (v.2.isEmpty ||
        surv.any fun p =>
          p.1 == boolMask sl && p.2.1 == boolMask ol &&
            survivorCellGroups8.getD p.2.2 [] == v.2)

/-- Specification-level first-stage labelling check. -/
noncomputable def checkLabFirstStageSpec {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) (sl : List Bool) : Bool :=
  forcedMerge σ (labOf sl) ||
    (onesLists σ sl).all fun ol =>
      !twistReduced σ (labOf sl) (fun e => bit ol e.val) ||
        checkPartFirstStageSpec sigs surv σ sl ol

/-- Specification-level first-stage class-map sweep. -/
noncomputable def checkRepFirstStage {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) : Bool :=
  (boolLists E).all (checkLabFirstStageSpec sigs surv σ)

/-- Fast first-stage part check reusing precomputed `ts` and `ntree`. -/
noncomputable def checkPartFirstStage {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (ts : List (List Bool)) (ntree : BTree ℕ)
    (sl ol : List Bool) : Bool :=
  let s := sigOfPre E ts ntree sl ol
  cbvNat (sigKey s) fun key =>
    match sigs.find? key with
    | none => false
    | some v =>
      decide (v.1 = s) &&
        (v.2.isEmpty ||
          surv.any fun p =>
            p.1 == boolMask sl && p.2.1 == boolMask ol &&
              survivorCellGroups8.getD p.2.2 [] == v.2)

/-- Fast first-stage labelling check. -/
noncomputable def checkLabFirstStage {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) (ts : List (List Bool))
    (ntree : BTree ℕ) (bDiags pDiags : List (ℕ × ℕ)) (sl : List Bool) : Bool :=
  forcedMerge σ (labOf sl) ||
    (onesLists σ sl).all fun ol =>
      !twistReducedPre (E := E) bDiags pDiags sl ol ||
        checkPartFirstStage (E := E) sigs surv ts ntree sl ol

/-- Fast first-stage class-map sweep precomputing `treeLists`, `nerveTree`, and diagonals once. -/
noncomputable def checkRepFirstStageFast {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) : Bool :=
  let ts := treeLists σ
  let ntree := nerveTree σ
  let bDiags := nerveDiags σ true
  let pDiags := nerveDiags σ false
  (boolLists E).all (checkLabFirstStage sigs surv σ ts ntree bDiags pDiags)

theorem checkLabFirstStage_eq {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) {sl : List Bool} (hs : sl.length = E) :
    checkLabFirstStage sigs surv σ (treeLists σ) (nerveTree σ)
      (nerveDiags σ true) (nerveDiags σ false) sl =
    checkLabFirstStageSpec sigs surv σ sl := by
  unfold checkLabFirstStage checkLabFirstStageSpec
  congr 1
  apply list_all_congr
  intro ol hol
  obtain ⟨es, _, rfl⟩ := List.mem_map.1 hol
  have ho : (maskOf E es).length = E := by simp [maskOf]
  rw [twistReducedPre_eq]
  congr 1
  unfold checkPartFirstStage checkPartFirstStageSpec
  simp only [cbvNat_eq, sigOfPre_eq σ hs ho]

theorem checkRepFirstStageFast_eq {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart E)) :
    checkRepFirstStageFast sigs surv σ = checkRepFirstStage sigs surv σ := by
  unfold checkRepFirstStageFast checkRepFirstStage
  apply list_all_congr
  intro sl hsl
  exact checkLabFirstStage_eq sigs surv σ (mem_boolLists_iff.1 hsl)

/-! ### Bit-prefix sharding for first-stage rep checks (depths 1, 2, 3, 4) -/

noncomputable def checkRepFirstStageBit {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 1))) (b0 : Bool) : Bool :=
  let ts := treeLists σ
  let ntree := nerveTree σ
  let bDiags := nerveDiags σ true
  let pDiags := nerveDiags σ false
  ((boolLists E).map (b0 :: ·)).all (checkLabFirstStage sigs surv σ ts ntree bDiags pDiags)

noncomputable def checkRepFirstStageBits2 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 2))) (b0 b1 : Bool) : Bool :=
  let ts := treeLists σ
  let ntree := nerveTree σ
  let bDiags := nerveDiags σ true
  let pDiags := nerveDiags σ false
  ((boolLists E).map fun l => b0 :: b1 :: l).all
    (checkLabFirstStage sigs surv σ ts ntree bDiags pDiags)

noncomputable def checkRepFirstStageBits3 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 3))) (b0 b1 b2 : Bool) : Bool :=
  let ts := treeLists σ
  let ntree := nerveTree σ
  let bDiags := nerveDiags σ true
  let pDiags := nerveDiags σ false
  ((boolLists E).map fun l => b0 :: b1 :: b2 :: l).all
    (checkLabFirstStage sigs surv σ ts ntree bDiags pDiags)

noncomputable def checkRepFirstStageBits4 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 4))) (b0 b1 b2 b3 : Bool) : Bool :=
  let ts := treeLists σ
  let ntree := nerveTree σ
  let bDiags := nerveDiags σ true
  let pDiags := nerveDiags σ false
  ((boolLists E).map fun l => b0 :: b1 :: b2 :: b3 :: l).all
    (checkLabFirstStage sigs surv σ ts ntree bDiags pDiags)

theorem checkRepFirstStage_of_bits {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 1)))
    (h0 : checkRepFirstStageBit sigs surv σ false = true)
    (h1 : checkRepFirstStageBit sigs surv σ true = true) :
    checkRepFirstStage sigs surv σ = true := by
  rw [← checkRepFirstStageFast_eq]
  exact boolLists_succ_all h0 h1

theorem checkRepFirstStageBit_of_bits2 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 2))) (b0 : Bool)
    (h0 : checkRepFirstStageBits2 sigs surv σ b0 false = true)
    (h1 : checkRepFirstStageBits2 sigs surv σ b0 true = true) :
    checkRepFirstStageBit sigs surv σ b0 = true := by
  unfold checkRepFirstStageBit
  rw [List.all_map]
  exact boolLists_succ_all
    (by simpa [checkRepFirstStageBits2, List.all_map, Function.comp_def] using h0)
    (by simpa [checkRepFirstStageBits2, List.all_map, Function.comp_def] using h1)

theorem checkRepFirstStage_of_bits2 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 2)))
    (h00 : checkRepFirstStageBits2 sigs surv σ false false = true)
    (h01 : checkRepFirstStageBits2 sigs surv σ false true = true)
    (h10 : checkRepFirstStageBits2 sigs surv σ true false = true)
    (h11 : checkRepFirstStageBits2 sigs surv σ true true = true) :
    checkRepFirstStage sigs surv σ = true :=
  checkRepFirstStage_of_bits sigs surv σ
    (checkRepFirstStageBit_of_bits2 sigs surv σ false h00 h01)
    (checkRepFirstStageBit_of_bits2 sigs surv σ true h10 h11)

theorem checkRepFirstStageBits2_of_bits3 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 3))) (b0 b1 : Bool)
    (h0 : checkRepFirstStageBits3 sigs surv σ b0 b1 false = true)
    (h1 : checkRepFirstStageBits3 sigs surv σ b0 b1 true = true) :
    checkRepFirstStageBits2 sigs surv σ b0 b1 = true := by
  unfold checkRepFirstStageBits2
  rw [List.all_map]
  exact boolLists_succ_all
    (by simpa [checkRepFirstStageBits3, List.all_map, Function.comp_def] using h0)
    (by simpa [checkRepFirstStageBits3, List.all_map, Function.comp_def] using h1)

theorem checkRepFirstStage_of_bits3 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 3)))
    (h000 : checkRepFirstStageBits3 sigs surv σ false false false = true)
    (h001 : checkRepFirstStageBits3 sigs surv σ false false true = true)
    (h010 : checkRepFirstStageBits3 sigs surv σ false true false = true)
    (h011 : checkRepFirstStageBits3 sigs surv σ false true true = true)
    (h100 : checkRepFirstStageBits3 sigs surv σ true false false = true)
    (h101 : checkRepFirstStageBits3 sigs surv σ true false true = true)
    (h110 : checkRepFirstStageBits3 sigs surv σ true true false = true)
    (h111 : checkRepFirstStageBits3 sigs surv σ true true true = true) :
    checkRepFirstStage sigs surv σ = true :=
  checkRepFirstStage_of_bits2 sigs surv σ
    (checkRepFirstStageBits2_of_bits3 sigs surv σ false false h000 h001)
    (checkRepFirstStageBits2_of_bits3 sigs surv σ false true h010 h011)
    (checkRepFirstStageBits2_of_bits3 sigs surv σ true false h100 h101)
    (checkRepFirstStageBits2_of_bits3 sigs surv σ true true h110 h111)

theorem checkRepFirstStageBits3_of_bits4 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 4))) (b0 b1 b2 : Bool)
    (h0 : checkRepFirstStageBits4 sigs surv σ b0 b1 b2 false = true)
    (h1 : checkRepFirstStageBits4 sigs surv σ b0 b1 b2 true = true) :
    checkRepFirstStageBits3 sigs surv σ b0 b1 b2 = true := by
  unfold checkRepFirstStageBits3
  rw [List.all_map]
  exact boolLists_succ_all
    (by simpa [checkRepFirstStageBits4, List.all_map, Function.comp_def] using h0)
    (by simpa [checkRepFirstStageBits4, List.all_map, Function.comp_def] using h1)

theorem checkRepFirstStage_of_bits4 {E : ℕ} (sigs : NTree (Sig × List (List ℕ)))
    (surv : List (ℕ × ℕ × ℕ)) (σ : Equiv.Perm (Dart (E + 4)))
    (h0000 : checkRepFirstStageBits4 sigs surv σ false false false false = true)
    (h0001 : checkRepFirstStageBits4 sigs surv σ false false false true = true)
    (h0010 : checkRepFirstStageBits4 sigs surv σ false false true false = true)
    (h0011 : checkRepFirstStageBits4 sigs surv σ false false true true = true)
    (h0100 : checkRepFirstStageBits4 sigs surv σ false true false false = true)
    (h0101 : checkRepFirstStageBits4 sigs surv σ false true false true = true)
    (h0110 : checkRepFirstStageBits4 sigs surv σ false true true false = true)
    (h0111 : checkRepFirstStageBits4 sigs surv σ false true true true = true)
    (h1000 : checkRepFirstStageBits4 sigs surv σ true false false false = true)
    (h1001 : checkRepFirstStageBits4 sigs surv σ true false false true = true)
    (h1010 : checkRepFirstStageBits4 sigs surv σ true false true false = true)
    (h1011 : checkRepFirstStageBits4 sigs surv σ true false true true = true)
    (h1100 : checkRepFirstStageBits4 sigs surv σ true true false false = true)
    (h1101 : checkRepFirstStageBits4 sigs surv σ true true false true = true)
    (h1110 : checkRepFirstStageBits4 sigs surv σ true true true false = true)
    (h1111 : checkRepFirstStageBits4 sigs surv σ true true true true = true) :
    checkRepFirstStage sigs surv σ = true :=
  checkRepFirstStage_of_bits3 sigs surv σ
    (checkRepFirstStageBits3_of_bits4 sigs surv σ false false false h0000 h0001)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ false false true h0010 h0011)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ false true false h0100 h0101)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ false true true h0110 h0111)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ true false false h1000 h1001)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ true false true h1010 h1011)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ true true false h1100 h1101)
    (checkRepFirstStageBits3_of_bits4 sigs surv σ true true true h1110 h1111)

/-! ### Soundness of the `t = 8` first-stage elimination sweep -/

/-- The nerve bound decides an 8-edge Tait datum `X`. -/
def NerveDecides8 (X : TaitDatum 8) : Prop :=
  ∃ diag : Fin 8 → Bool, CompatibleDiag X diag ∧ ∃ uv ∈ nerveEdges X.σ diag,
    2 ≤ nerveDeg X.σ diag uv.1 ∧ 2 ≤ nerveDeg X.σ diag uv.2 ∧
    nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2 ≤ 6 * 8 - 2 ∧
    nerveThreshold 8 (nerveDeg X.σ diag uv.1 + nerveDeg X.σ diag uv.2) < X.tau

/-- Adams's bigon-chain bound decides an 8-edge Tait datum `X`. -/
def BCBDecides8 (X : TaitDatum 8) : Prop :=
  bcbUpper v3 v8 X.size < 2 * Real.pi * Real.log (X.tau : ℝ)

theorem nerveOK_sound8 {nt : List (ℕ × ℕ)} {D lo : ℕ}
    (hnt : ∀ p ∈ nt, nerveThreshold 8 p.1 = p.2) (h : nerveOK nt D lo = true) :
    nerveThreshold 8 D < lo := by
  rw [nerveOK, List.any_eq_true] at h
  obtain ⟨p, hp, hpD⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpD
  rw [← hpD.1, hnt p hp]
  exact hpD.2

theorem decided_of_bound8 {nt : List (ℕ × ℕ)} {fl : NTree ℕ}
    (hnt : ∀ p ∈ nt, nerveThreshold 8 p.1 = p.2) (hnt0 : ∀ p ∈ nt, 0 < p.1)
    (hfl : checkFloors fl = true) (X : TaitDatum 8) (sl ol : List Bool)
    (hbit : ∀ e : Fin 8, bit ol e.val = decide (X.size e = 1))
    (hbitsl : ∀ e : Fin 8, bit sl e.val = decide (X.lab e = .bundle))
    {full : List ℕ} {lo : ℕ} (b : Fin 8 → ℕ) (hfull : full.Perm (List.ofFn b))
    (hbU : bcbUpper v3 v8 b = bcbUpper v3 v8 X.size)
    (hlo : lo ≤ weightedTauNat (mapTrees X.σ) X.lab b)
    (hτ : weightedTauNat (mapTrees X.σ) X.lab b ≤ X.tau)
    (hdec : decideBound nt fl (nerveBest X.σ sl ol) full lo = true) :
    NerveDecides8 X ∨ BCBDecides8 X := by
  unfold decideBound at hdec
  rw [cbvNat_eq, Bool.or_eq_true] at hdec
  rcases hdec with hn | hb
  · left
    have hlt := nerveOK_sound8 hnt hn
    have hD := nerveOK_pos hnt0 hn
    obtain ⟨dl, hdl, uv, huv, h1, h2, h3, h4⟩ := nerveBest_attained X.σ sl ol hD
    refine ⟨fun e => bit dl e.val, ?_, uv, huv, h1, h2, by omega, ?_⟩
    · intro e he
      show bit dl e.val = _
      have := List.all_eq_true.1 hdl e (List.mem_finRange e)
      rw [hbit e, decide_eq_false he, Bool.false_or, beq_iff_eq] at this
      rw [this, hbitsl e]
    · rw [h4]
      exact lt_of_lt_of_le hlt (hlo.trans hτ)
  · right
    obtain ⟨hlo0, hU⟩ := bcbOK_sound hfl hb
    have hb1 := bcbUpper_le_bcbU b hfull
    have hτ0 : (0 : ℝ) < lo := by exact_mod_cast hlo0
    have hlog : Real.log (lo : ℝ) ≤ Real.log (X.tau : ℝ) := by
      apply Real.log_le_log hτ0
      exact_mod_cast hlo.trans hτ
    unfold BCBDecides8
    rw [← hbU]
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith

set_option maxHeartbeats 800000 in
/-- **Soundness of the `t = 8` first-stage grouped sweep on a class map.**
Every admissible 8-edge Tait datum on `σ` with `c ≥ 17` is decided by the nerve bound or Adams's
bound, or lowers to a critical cell `a₀` whose part and free-size multiset appear in `surv` and
`survivorCellGroups8`. -/
theorem checkRepFirstStage_sound {nt : List (ℕ × ℕ)} {fl : NTree ℕ}
    {sigs : NTree (Sig × List (List ℕ))} {surv : List (ℕ × ℕ × ℕ)} {σ : Equiv.Perm (Dart 8)}
    (hnt : ∀ p ∈ nt, nerveThreshold 8 p.1 = p.2) (hnt0 : ∀ p ∈ nt, 0 < p.1)
    (hfl : checkFloors fl = true) (hsigs : checkSigs nt fl 8 sigs = true)
    (hrep : checkRepFirstStage sigs surv σ = true)
    (X : TaitDatum 8) (hσ : X.σ = σ) (hadm : Admissible X) (hc : 17 ≤ X.crossings) :
    NerveDecides8 X ∨ BCBDecides8 X ∨
      ∃ a₀ : Fin 8 → ℕ,
        let S₁ : Finset (Fin 8) := Finset.univ.filter (fun e => X.size e = 1)
        IsCriticalCell 17 S₁ a₀ ∧
        (∀ e, a₀ e ≤ X.size e) ∧
        (∀ e, a₀ e = X.size e ∨ (5 ≤ a₀ e ∧ a₀ e < X.size e)) ∧
        ∃ p ∈ surv,
          p.1 = (∑ e : Fin 8, if X.lab e = .bundle then 2 ^ e.val else 0) ∧
          p.2.1 = (∑ e : Fin 8, if X.size e = 1 then 2 ^ e.val else 0) ∧
          ∃ cell ∈ survivorCellGroups8.getD p.2.2 [],
            (cell ++ List.replicate S₁.card 1).Perm (List.ofFn a₀) := by
  subst hσ
  have hlab : labOf (labList X.lab) = X.lab := labOf_labList _
  have hbitsl : ∀ e : Fin 8, bit (labList X.lab) e.val = decide (X.lab e = .bundle) :=
    fun e => bit_ofFn _ e
  have h1 : checkLabFirstStageSpec sigs surv X.σ (labList X.lab) = true :=
    List.all_eq_true.1 hrep (labList X.lab) (labList_mem _)
  unfold checkLabFirstStageSpec at h1
  simp only [hlab, hadm.merge_free, Bool.false_or] at h1
  set sl := labList X.lab with hsl
  set ones := (eligible X.σ sl).filter (fun e => decide (X.size e = 1)) with hones
  set ol := maskOf 8 ones with hol
  have hmin : ∀ e, 1 ≤ minimumSize X.σ X.lab e := minimumSize_pos X.σ X.lab
  have hbit : ∀ e : Fin 8, bit ol e.val = decide (X.size e = 1) := by
    intro e
    rw [hol, maskOf, bit_ofFn]
    by_cases he : X.size e = 1
    · rw [decide_eq_true he]
      apply decide_eq_true
      rw [hones, List.mem_filter]
      refine ⟨?_, by simp [he]⟩
      rw [eligible, List.mem_filter]
      refine ⟨List.mem_finRange e, ?_⟩
      have hb := hadm.one_bundle e he
      have hm : minimumSize X.σ X.lab e = 1 :=
        le_antisymm (he ▸ hadm.size_ge e) (hmin e)
      rw [hlab, hbitsl, hb, hm]
      simp
    · rw [decide_eq_false he]
      apply decide_eq_false
      rw [hones, List.mem_filter]
      simp [he]
  have hol_eq_ofFn : ol = List.ofFn (fun e : Fin 8 => decide (X.size e = 1)) := by
    apply List.ext_getElem (by simp [ol, maskOf])
    intro i hi1 hi2
    have hi : i < 8 := by simpa [ol, maskOf] using hi1
    have hb := hbit ⟨i, hi⟩
    rw [bit_eq_getElem hi1] at hb
    rw [List.getElem_ofFn]
    exact hb
  have hol_mem : ol ∈ onesLists X.σ sl :=
    List.mem_map.2 ⟨ones, List.mem_sublists.2 List.filter_sublist, rfl⟩
  have h2 := List.all_eq_true.1 h1 ol hol_mem
  have htr : twistReduced X.σ X.lab (fun e => bit ol e.val) = true := by
    have : (fun e : Fin 8 => bit ol e.val) = fun e => decide (X.size e = 1) := funext hbit
    rw [this]
    exact hadm.twist_reduced
  rw [htr, Bool.not_true, Bool.false_or] at h2
  unfold checkPartFirstStageSpec at h2
  obtain ⟨v, hv⟩ : ∃ v, sigs.find? (sigKey (sigOf X.σ sl ol)) = some v := by
    cases hv : sigs.find? (sigKey (sigOf X.σ sl ol)) with
    | none => rw [hv] at h2; simp at h2
    | some v => exact ⟨v, rfl⟩
  rw [hv] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨hv1, hv2⟩ := h2
  have hok : sigOK nt fl 8 v.1 v.2 = true := by
    have := NTree.all_find? hsigs hv
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hS1_eq : setOf 8 ol = Finset.univ.filter (fun e : Fin 8 => X.size e = 1) := by
    ext e
    simp only [mem_setOf, Finset.mem_filter, Finset.mem_univ, true_and, hbit e, decide_eq_true_eq]
  have hS1 : ∀ e, e ∈ setOf 8 ol ↔ X.size e = 1 := by
    intro e; rw [mem_setOf, hbit e, decide_eq_true_eq]
  have hpart : MatchesPart (setOf 8 ol) X.size := by
    refine ⟨fun e he => (hS1 e).1 he, fun e he => ?_⟩
    have hne : X.size e ≠ 1 := fun h => (Finset.mem_compl.1 he) ((hS1 e).2 h)
    have := (hmin e).trans (hadm.size_ge e)
    omega
  obtain ⟨a₀, hcrit, hle, hmod⟩ := critical_cell_lowering 17 (setOf 8 ol) X.size hpart hc
  have ha₀pos : ∀ e, 1 ≤ a₀ e := hcrit.1.pos
  have ha₀1 : ∀ e ∈ setOf 8 ol, a₀ e = 1 := hcrit.1.1
  set cell := descSort ((freeEdges ol).map a₀) with hcell
  set n := (oneEdges (E := 8) ol).length with hn
  have hvn : v.1.n = n := by rw [hv1]; rfl
  have hn_eq_card : n = (Finset.univ.filter (fun e : Fin 8 => X.size e = 1)).card := by
    rw [← hS1_eq, setOf, card_univ_filter]
    rfl
  have hperm_edges : (freeEdges (E := 8) ol ++ oneEdges ol).Perm (List.finRange 8) := by
    have := List.filter_append_perm (fun e : Fin 8 => !bit ol e.val) (List.finRange 8)
    simp only [Bool.not_not] at this
    exact this
  have hones_map : (oneEdges (E := 8) ol).map a₀ = List.replicate n 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hn], fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    apply ha₀1
    rw [mem_setOf]
    simpa [oneEdges] using he
  have hfull : (cell ++ List.replicate n 1).Perm (List.ofFn a₀) := by
    rw [← hones_map, List.ofFn_eq_map]
    refine ((descSort_perm _).append_right _).trans ?_
    rw [← List.map_append]
    exact hperm_edges.map a₀
  have hcell_len : cell.length + n = 8 := by
    have := hfull.length_eq
    simp only [List.length_append, List.length_replicate, List.length_ofFn] at this
    exact this
  have hsumcell : cell.sum + n = ∑ e, a₀ e := by
    have := hfull.sum_eq
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at this
    rw [this, List.sum_ofFn]
  have hcellmem : ∀ x ∈ cell, ∃ e, e ∉ setOf 8 ol ∧ a₀ e = x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((descSort_perm _).subset hx)
    exact ⟨e, mem_freeEdges.1 he, rfl⟩
  have hcrit_cell : cell ∈ critCells (8 - v.1.n) v.1.n := by
    rw [hvn, show 8 - n = cell.length by omega]
    apply mem_critCells cell n (descSort_pairwise _)
    · intro x hx
      obtain ⟨e, he, rfl⟩ := hcellmem x hx
      exact hcrit.1.2 e (Finset.mem_compl.2 he)
    · rw [hsumcell]; exact hcrit.2.1
    · rcases hcrit.2.2 with h | h
      · left
        intro x hx
        obtain ⟨e, he, rfl⟩ := hcellmem x hx
        exact h e (Finset.mem_compl.2 he)
      · right; rw [hsumcell, h]
  have hcellOK := List.all_eq_true.1 hok cell hcrit_cell
  rw [Bool.or_eq_true] at hcellOK
  have hτle : weightedTauNat (mapTrees X.σ) X.lab a₀ ≤ X.tau :=
    weightedTauNat_mono _ _ hle
  rcases hcellOK with hund | hdec
  · -- Survivor critical cell
    rw [List.contains_iff_mem] at hund
    have hne : v.2.isEmpty = false := by
      cases hv2' : v.2 with
      | nil => rw [hv2'] at hund; simp at hund
      | cons _ _ => rfl
    rw [hne, Bool.false_or, List.any_eq_true] at hv2
    obtain ⟨p, hp_mem, hp_ok⟩ := hv2
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp_ok
    refine Or.inr (Or.inr ⟨a₀, hS1_eq ▸ hcrit, hle, hmod, p, hp_mem, ?_, ?_, cell, hp3 ▸ hund, ?_⟩)
    · rw [hp1, hsl, labList, boolMask_ofFn]
      refine Finset.sum_congr rfl fun e _ => by simp
    · rw [hp2, hol_eq_ofFn, boolMask_ofFn]
      refine Finset.sum_congr rfl fun e _ => by simp
    · rw [← hn_eq_card]
      exact hfull
  · -- Decided by nerve bound or Adams BCB
    unfold cellDecidedAt at hdec
    have hD : v.1.D = nerveBest X.σ sl ol := by rw [hv1, sigOf_D]
    have hvA : v.1.A = sigA X.σ sl ol := by rw [hv1, sigOf_A]
    have hvB : v.1.B = sigB X.σ sl ol := by rw [hv1, sigOf_B]
    rw [hD, hvA, hvB, hvn] at hdec
    cases hT : cellTarget (nerveCutoff nt (nerveBest X.σ sl ol)) fl
        (cell ++ List.replicate n 1) with
    | none => rw [hT] at hdec; simp at hdec
    | some T =>
      simp only [hT, cbvNat_eq, Bool.or_eq_true] at hdec
      have hdecT := cellTarget_sound hT
      have hTle : T ≤ weightedTauNat (mapTrees X.σ) X.lab a₀ := by
        rw [← hlab]
        rcases hdec with hA | hB
        · exact classGe_A_le X.σ sl ol a₀ ha₀pos ha₀1 hA
        · exact clsGe_B_le X.σ sl ol a₀ ha₀pos ha₀1 hB
      have hbcb : bcbUpper v3 v8 a₀ = bcbUpper v3 v8 X.size :=
        bcbUpper_eq_of_ge_five_mod v3 v8 X.size a₀ fun e =>
          (hmod e).imp id fun h => ⟨by omega, h.1⟩
      rcases decided_of_bound8 hnt hnt0 hfl X sl ol hbit hbitsl a₀ hfull hbcb hTle hτle hdecT with
        h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-! ### The `t = 8` map census (`1,938` rooted maps across `62` class maps) -/

/-- The map of a `t = 8` census entry `(i, op, root)`. -/
noncomputable def census8Map (c : ℕ × ℕ × ℕ) : Equiv.Perm (Dart 8) := classOp c.2.1 (rep8 c.1)

/-- The root dart of a `t = 8` census entry. -/
def census8Root (c : ℕ × ℕ × ℕ) : Dart 8 := dartOfCode eight_pos c.2.2

/-- The depth-8 heap code of a `t = 8` census entry (255 positions). -/
noncomputable def census8Code (c : ℕ × ℕ × ℕ) : List ℕ := heapCode (census8Map c) (census8Root c) 8

/-- All 62 class maps, their duals, and their mirror images are nonseparable planar maps. -/
noncomputable def classMaps8OK : Bool :=
  (List.range 62).all fun i => (List.range 4).all fun op => isPlanarNonsepB (classOp op (rep8 i))

/-- Slice of `classMaps8OK` on class indices `[lo, hi)`. -/
noncomputable def classMaps8SliceOK (lo hi : ℕ) : Bool :=
  ((List.range 62).drop lo |>.take (hi - lo)).all fun i =>
    (List.range 4).all fun op => isPlanarNonsepB (classOp op (rep8 i))

theorem classMaps8OK_of_slices
    (h0 : classMaps8SliceOK 0 31 = true) (h1 : classMaps8SliceOK 31 62 = true) :
    classMaps8OK = true := by
  unfold classMaps8OK
  rw [List.all_eq_true]
  intro i hi
  have hi' : i < 62 := List.mem_range.1 hi
  by_cases hlt : i < 31
  · have hmem : i ∈ ((List.range 62).drop 0).take (31 - 0) := by
      simp only [List.drop_zero, List.mem_iff_getElem]
      exact ⟨i, by simp [hlt], by simp⟩
    exact List.all_eq_true.1 h0 i hmem
  · have hmem : i ∈ ((List.range 62).drop 31).take (62 - 31) := by
      simp only [List.mem_iff_getElem]
      exact ⟨i - 31, by simp; omega, by simp; omega⟩
    exact List.all_eq_true.1 h1 i hmem

/-- The `t = 8` census has 1,938 entries on checked class maps with strictly increasing heap codes. -/
noncomputable def census8OK : Bool :=
  (census8.length == 1938 && census8.all (fun c => decide (c.1 < 62) && decide (c.2.1 < 4))) &&
    chainLt (census8.map census8Code)

/-- Slice of `chainLt (census8.map census8Code)` on indices `[lo, hi)`. -/
noncomputable def census8SliceOK (lo hi : ℕ) : Bool :=
  chainLt (((census8.drop lo).take (hi - lo)).map census8Code)

theorem census8SliceOK_eq (lo hi : ℕ) :
    census8SliceOK lo hi = chainLt (((census8.map census8Code).drop lo).take (hi - lo)) := by
  unfold census8SliceOK
  rw [List.map_take, List.map_drop]

theorem chainLt_append_of_overlap {l₁ l₂ : List (List ℕ)} {x : List ℕ}
    (h1 : chainLt (l₁ ++ [x]) = true) (h2 : chainLt (x :: l₂) = true) :
    chainLt (l₁ ++ x :: l₂) = true := by
  induction l₁ with
  | nil => exact h2
  | cons a l₁ ih =>
    cases l₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, chainLt, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b l₁' =>
      simp only [List.cons_append, chainLt, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem chainLt_take_drop {l : List (List ℕ)} {k : ℕ} (hk : k < l.length)
    (h1 : chainLt (l.take (k + 1)) = true) (h2 : chainLt (l.drop k) = true) :
    chainLt l = true := by
  have hsplit : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
  have htake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hk
  have hdrop : l.drop k = l[k] :: l.drop (k + 1) := (List.cons_getElem_drop_succ (h := hk)).symm
  rw [hsplit]
  exact chainLt_append_of_overlap (htake ▸ h1) (hdrop ▸ h2)

theorem chainLt_slice_merge {l : List (List ℕ)} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hc : c ≤ l.length)
    (h1 : chainLt ((l.drop a).take (b + 1 - a)) = true)
    (h2 : chainLt ((l.drop b).take (c - b)) = true) :
    chainLt ((l.drop a).take (c - a)) = true := by
  set s := (l.drop a).take (c - a) with hs
  have hslen : s.length = c - a := by
    rw [hs, List.length_take, List.length_drop]
    omega
  have hk : b - a < s.length := by omega
  have htake : s.take (b - a + 1) = (l.drop a).take (b + 1 - a) := by
    rw [hs, List.take_take, show min (b - a + 1) (c - a) = b + 1 - a by omega]
  have hdrop : s.drop (b - a) = (l.drop b).take (c - b) := by
    simp only [hs, List.drop_take, List.drop_drop]
    rw [show a + (b - a) = b by omega, show c - a - (b - a) = c - b by omega]
  exact chainLt_take_drop hk (htake.symm ▸ h1) (hdrop.symm ▸ h2)

theorem census8_pns (hmaps : classMaps8OK = true) {c : ℕ × ℕ × ℕ} (h1 : c.1 < 62)
    (h2 : c.2.1 < 4) : PlanarNonsep (census8Map c) :=
  List.all_eq_true.1 (List.all_eq_true.1 hmaps c.1 (List.mem_range.2 h1)) c.2.1
    (List.mem_range.2 h2)

/-- **Completeness of the `t = 8` census.** Given Tutte's count `R(8) = 1938`, every rooted
nonseparable planar map with 8 edges is isomorphic to a census entry. -/
theorem census8_complete (hcount : rootedPNSCount 8 = 1938) (hmaps : classMaps8OK = true)
    (hok : census8OK = true) (σ : Equiv.Perm (Dart 8)) (hσ : PlanarNonsep σ) (r : Dart 8) :
    ∃ c ∈ census8, RootedIso (σ, r) (census8Map c, census8Root c) := by
  simp only [census8OK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hlen, hbd⟩, hchain⟩ := hok
  have hnodup := chainLt_nodup hchain
  have hpns : ∀ c ∈ census8, PlanarNonsep (census8Map c) := by
    intro c hc
    have := List.all_eq_true.1 hbd c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact census8_pns hmaps this.1 this.2
  let entry : Fin 1938 → ℕ × ℕ × ℕ := fun i => census8[i.val]'(by rw [hlen]; exact i.isLt)
  have hmem : ∀ i, entry i ∈ census8 := fun i => List.getElem_mem _
  let g : Fin 1938 → Quotient (rootedPNSSetoid 8) := fun i =>
    Quotient.mk (rootedPNSSetoid 8) ⟨(census8Map (entry i), census8Root (entry i)),
      hpns _ (hmem i)⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hiso : RootedIso (census8Map (entry i), census8Root (entry i))
        (census8Map (entry j), census8Root (entry j)) := Quotient.exact hij
    have hcode : census8Code (entry i) = census8Code (entry j) := heapCode_iso hiso 8
    have hi : i.val < (census8.map census8Code).length := by
      rw [List.length_map, hlen]; exact i.isLt
    have hj : j.val < (census8.map census8Code).length := by
      rw [List.length_map, hlen]; exact j.isLt
    have := (hnodup.getElem_inj_iff (hi := hi) (hj := hj)).1 (by
      rw [List.getElem_map, List.getElem_map]; exact hcode)
    exact Fin.ext this
  have hcard : Nat.card (Quotient (rootedPNSSetoid 8)) ≠ 0 := by
    rw [show Nat.card (Quotient (rootedPNSSetoid 8)) = 1938 from hcount]; norm_num
  have := Nat.finite_of_card_ne_zero hcard
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [show Nat.card (Quotient (rootedPNSSetoid 8)) = 1938 from hcount]; simp)
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (rootedPNSSetoid 8) ⟨(σ, r), hσ⟩)
  have hiso : RootedIso (census8Map (entry i), census8Root (entry i)) (σ, r) := Quotient.exact hi
  exact ⟨entry i, hmem i, RootedIso.symm hiso⟩

end Sweep
end KnotVolume
