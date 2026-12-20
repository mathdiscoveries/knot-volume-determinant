/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.Sweep8Base
public import KnotVolume.Sweep8Tree
public import KnotVolume.Sweep8Census0
public import KnotVolume.Sweep8Census1
public import KnotVolume.Sweep8Census2
public import KnotVolume.Sweep8Census3
public import KnotVolume.Sweep8Sigs0
public import KnotVolume.Sweep8Sigs1
public import KnotVolume.Sweep8Sigs2
public import KnotVolume.Sweep8Sigs3
public import KnotVolume.Sweep8Sigs4
public import KnotVolume.Sweep8Sigs5
public import KnotVolume.Sweep8Sigs6
public import KnotVolume.Sweep8Sigs7
public import KnotVolume.Sweep8Sigs8
public import KnotVolume.Sweep8Sigs9
public import KnotVolume.Sweep8Sigs10
public import KnotVolume.Sweep8Sigs11
public import KnotVolume.Sweep8Sigs12
public import KnotVolume.Sweep8Sigs13
public import KnotVolume.Sweep8Sigs14
public import KnotVolume.Sweep8Sigs15
public import KnotVolume.Sweep8Reps0
public import KnotVolume.Sweep8Reps1
public import KnotVolume.Sweep8Reps2
public import KnotVolume.Sweep8Reps3
public import KnotVolume.Sweep8Reps4
public import KnotVolume.Sweep8Reps5
public import KnotVolume.Sweep8Reps6
public import KnotVolume.Sweep8Reps7
public import KnotVolume.Sweep8Reps8
public import KnotVolume.Sweep8Reps9
public import KnotVolume.Sweep8Reps10
public import KnotVolume.Sweep8Reps11
public import KnotVolume.Sweep8Reps12
public import KnotVolume.Sweep8Reps13
public import KnotVolume.Sweep8Reps14
public import KnotVolume.Sweep8Reps15
public import KnotVolume.Sweep8Reps16
public import KnotVolume.Sweep8Reps17
public import KnotVolume.Sweep8Reps18
public import KnotVolume.Sweep8Reps19
public import KnotVolume.Sweep8Reps20
public import KnotVolume.Sweep8Reps21

import KnotVolume.Tactics

@[expose] public section

namespace KnotVolume
namespace Sweep


theorem checks8_sigSub0 : sig8Sub0.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub0 checks8_sig0_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig0_00000
  · exact checks8_sig0_00001
  · exact checks8_sig0_00010
  · exact checks8_sig0_00011
  · exact checks8_sig0_00100
  · exact checks8_sig0_00101
  · exact checks8_sig0_00110
  · exact checks8_sig0_00111
  · exact checks8_sig0_01000
  · exact checks8_sig0_01001
  · exact checks8_sig0_01010
  · exact checks8_sig0_01011
  · exact checks8_sig0_01100
  · exact checks8_sig0_01101
  · exact checks8_sig0_01110
  · exact checks8_sig0_01111
  · exact checks8_sig0_10000
  · exact checks8_sig0_10001
  · exact checks8_sig0_10010
  · exact checks8_sig0_10011
  · exact checks8_sig0_10100
  · exact checks8_sig0_10101
  · exact checks8_sig0_10110
  · exact checks8_sig0_10111
  · exact checks8_sig0_11000
  · exact checks8_sig0_11001
  · exact checks8_sig0_11010
  · exact checks8_sig0_11011
  · exact checks8_sig0_11100
  · exact checks8_sig0_11101
  · exact checks8_sig0_11110
  · exact checks8_sig0_11111

theorem checks8_sigSub1 : sig8Sub1.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub1 checks8_sig1_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig1_00000
  · exact checks8_sig1_00001
  · exact checks8_sig1_00010
  · exact checks8_sig1_00011
  · exact checks8_sig1_00100
  · exact checks8_sig1_00101
  · exact checks8_sig1_00110
  · exact checks8_sig1_00111
  · exact checks8_sig1_01000
  · exact checks8_sig1_01001
  · exact checks8_sig1_01010
  · exact checks8_sig1_01011
  · exact checks8_sig1_01100
  · exact checks8_sig1_01101
  · exact checks8_sig1_01110
  · exact checks8_sig1_01111
  · exact checks8_sig1_10000
  · exact checks8_sig1_10001
  · exact checks8_sig1_10010
  · exact checks8_sig1_10011
  · exact checks8_sig1_10100
  · exact checks8_sig1_10101
  · exact checks8_sig1_10110
  · exact checks8_sig1_10111
  · exact checks8_sig1_11000
  · exact checks8_sig1_11001
  · exact checks8_sig1_11010
  · exact checks8_sig1_11011
  · exact checks8_sig1_11100
  · exact checks8_sig1_11101
  · exact checks8_sig1_11110
  · exact checks8_sig1_11111

theorem checks8_sigSub2 : sig8Sub2.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub2 checks8_sig2_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig2_00000
  · exact checks8_sig2_00001
  · exact checks8_sig2_00010
  · exact checks8_sig2_00011
  · exact checks8_sig2_00100
  · exact checks8_sig2_00101
  · exact checks8_sig2_00110
  · exact checks8_sig2_00111
  · exact checks8_sig2_01000
  · exact checks8_sig2_01001
  · exact checks8_sig2_01010
  · exact checks8_sig2_01011
  · exact checks8_sig2_01100
  · exact checks8_sig2_01101
  · exact checks8_sig2_01110
  · exact checks8_sig2_01111
  · exact checks8_sig2_10000
  · exact checks8_sig2_10001
  · exact checks8_sig2_10010
  · exact checks8_sig2_10011
  · exact checks8_sig2_10100
  · exact checks8_sig2_10101
  · exact checks8_sig2_10110
  · exact checks8_sig2_10111
  · exact checks8_sig2_11000
  · exact checks8_sig2_11001
  · exact checks8_sig2_11010
  · exact checks8_sig2_11011
  · exact checks8_sig2_11100
  · exact checks8_sig2_11101
  · exact checks8_sig2_11110
  · exact checks8_sig2_11111

theorem checks8_sigSub3 : sig8Sub3.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub3 checks8_sig3_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig3_00000
  · exact checks8_sig3_00001
  · exact checks8_sig3_00010
  · exact checks8_sig3_00011
  · exact checks8_sig3_00100
  · exact checks8_sig3_00101
  · exact checks8_sig3_00110
  · exact checks8_sig3_00111
  · exact checks8_sig3_01000
  · exact checks8_sig3_01001
  · exact checks8_sig3_01010
  · exact checks8_sig3_01011
  · exact checks8_sig3_01100
  · exact checks8_sig3_01101
  · exact checks8_sig3_01110
  · exact checks8_sig3_01111
  · exact checks8_sig3_10000
  · exact checks8_sig3_10001
  · exact checks8_sig3_10010
  · exact checks8_sig3_10011
  · exact checks8_sig3_10100
  · exact checks8_sig3_10101
  · exact checks8_sig3_10110
  · exact checks8_sig3_10111
  · exact checks8_sig3_11000
  · exact checks8_sig3_11001
  · exact checks8_sig3_11010
  · exact checks8_sig3_11011
  · exact checks8_sig3_11100
  · exact checks8_sig3_11101
  · exact checks8_sig3_11110
  · exact checks8_sig3_11111

theorem checks8_sigSub4 : sig8Sub4.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub4 checks8_sig4_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig4_00000
  · exact checks8_sig4_00001
  · exact checks8_sig4_00010
  · exact checks8_sig4_00011
  · exact checks8_sig4_00100
  · exact checks8_sig4_00101
  · exact checks8_sig4_00110
  · exact checks8_sig4_00111
  · exact checks8_sig4_01000
  · exact checks8_sig4_01001
  · exact checks8_sig4_01010
  · exact checks8_sig4_01011
  · exact checks8_sig4_01100
  · exact checks8_sig4_01101
  · exact checks8_sig4_01110
  · exact checks8_sig4_01111
  · exact checks8_sig4_10000
  · exact checks8_sig4_10001
  · exact checks8_sig4_10010
  · exact checks8_sig4_10011
  · exact checks8_sig4_10100
  · exact checks8_sig4_10101
  · exact checks8_sig4_10110
  · exact checks8_sig4_10111
  · exact checks8_sig4_11000
  · exact checks8_sig4_11001
  · exact checks8_sig4_11010
  · exact checks8_sig4_11011
  · exact checks8_sig4_11100
  · exact checks8_sig4_11101
  · exact checks8_sig4_11110
  · exact checks8_sig4_11111

theorem checks8_sigSub5 : sig8Sub5.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub5 checks8_sig5_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig5_00000
  · exact checks8_sig5_00001
  · exact checks8_sig5_00010
  · exact checks8_sig5_00011
  · exact checks8_sig5_00100
  · exact checks8_sig5_00101
  · exact checks8_sig5_00110
  · exact checks8_sig5_00111
  · exact checks8_sig5_01000
  · exact checks8_sig5_01001
  · exact checks8_sig5_01010
  · exact checks8_sig5_01011
  · exact checks8_sig5_01100
  · exact checks8_sig5_01101
  · exact checks8_sig5_01110
  · exact checks8_sig5_01111
  · exact checks8_sig5_10000
  · exact checks8_sig5_10001
  · exact checks8_sig5_10010
  · exact checks8_sig5_10011
  · exact checks8_sig5_10100
  · exact checks8_sig5_10101
  · exact checks8_sig5_10110
  · exact checks8_sig5_10111
  · exact checks8_sig5_11000
  · exact checks8_sig5_11001
  · exact checks8_sig5_11010
  · exact checks8_sig5_11011
  · exact checks8_sig5_11100
  · exact checks8_sig5_11101
  · exact checks8_sig5_11110
  · exact checks8_sig5_11111

theorem checks8_sigSub6 : sig8Sub6.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub6 checks8_sig6_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig6_00000
  · exact checks8_sig6_00001
  · exact checks8_sig6_00010
  · exact checks8_sig6_00011
  · exact checks8_sig6_00100
  · exact checks8_sig6_00101
  · exact checks8_sig6_00110
  · exact checks8_sig6_00111
  · exact checks8_sig6_01000
  · exact checks8_sig6_01001
  · exact checks8_sig6_01010
  · exact checks8_sig6_01011
  · exact checks8_sig6_01100
  · exact checks8_sig6_01101
  · exact checks8_sig6_01110
  · exact checks8_sig6_01111
  · exact checks8_sig6_10000
  · exact checks8_sig6_10001
  · exact checks8_sig6_10010
  · exact checks8_sig6_10011
  · exact checks8_sig6_10100
  · exact checks8_sig6_10101
  · exact checks8_sig6_10110
  · exact checks8_sig6_10111
  · exact checks8_sig6_11000
  · exact checks8_sig6_11001
  · exact checks8_sig6_11010
  · exact checks8_sig6_11011
  · exact checks8_sig6_11100
  · exact checks8_sig6_11101
  · exact checks8_sig6_11110
  · exact checks8_sig6_11111

theorem checks8_sigSub7 : sig8Sub7.all sig8Pred = true := by
  refine NTree.all_of_depth 5 sig8Sub7 checks8_sig7_top fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact checks8_sig7_00000
  · exact checks8_sig7_00001
  · exact checks8_sig7_00010
  · exact checks8_sig7_00011
  · exact checks8_sig7_00100
  · exact checks8_sig7_00101
  · exact checks8_sig7_00110
  · exact checks8_sig7_00111
  · exact checks8_sig7_01000
  · exact checks8_sig7_01001
  · exact checks8_sig7_01010
  · exact checks8_sig7_01011
  · exact checks8_sig7_01100
  · exact checks8_sig7_01101
  · exact checks8_sig7_01110
  · exact checks8_sig7_01111
  · exact checks8_sig7_10000
  · exact checks8_sig7_10001
  · exact checks8_sig7_10010
  · exact checks8_sig7_10011
  · exact checks8_sig7_10100
  · exact checks8_sig7_10101
  · exact checks8_sig7_10110
  · exact checks8_sig7_10111
  · exact checks8_sig7_11000
  · exact checks8_sig7_11001
  · exact checks8_sig7_11010
  · exact checks8_sig7_11011
  · exact checks8_sig7_11100
  · exact checks8_sig7_11101
  · exact checks8_sig7_11110
  · exact checks8_sig7_11111

theorem checks8_sigs_top3 : sig8Tree.topOK sig8Pred 3 = true := by decide +kernel

theorem checks8_sigs : checkSigs nerveTable8 bcbFloor8 8 sig8Tree = true := by
  refine NTree.all_of_depth 3 sig8Tree checks8_sigs_top3 fun p hp => ?_
  rcases p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
  all_goals simp at hp
  cases b0 <;> cases b1 <;> cases b2
  · exact checks8_sigSub0
  · exact checks8_sigSub1
  · exact checks8_sigSub2
  · exact checks8_sigSub3
  · exact checks8_sigSub4
  · exact checks8_sigSub5
  · exact checks8_sigSub6
  · exact checks8_sigSub7

theorem checks8_rep57 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 57 []) (rep8 57) = true :=
  checkRepFirstStage_of_bits4 _ _ _ checks8_rep57_0000 checks8_rep57_0001 checks8_rep57_0010 checks8_rep57_0011 checks8_rep57_0100 checks8_rep57_0101 checks8_rep57_0110 checks8_rep57_0111 checks8_rep57_1000 checks8_rep57_1001 checks8_rep57_1010 checks8_rep57_1011 checks8_rep57_1100 checks8_rep57_1101 checks8_rep57_1110 checks8_rep57_1111

theorem checks8_rep61 :
    checkRepFirstStage sig8Tree (survivorPartsByRep8.getD 61 []) (rep8 61) = true :=
  checkRepFirstStage_of_bits4 _ _ _ checks8_rep61_0000 checks8_rep61_0001 checks8_rep61_0010 checks8_rep61_0011 checks8_rep61_0100 checks8_rep61_0101 checks8_rep61_0110 checks8_rep61_0111 checks8_rep61_1000 checks8_rep61_1001 checks8_rep61_1010 checks8_rep61_1011 checks8_rep61_1100 checks8_rep61_1101 checks8_rep61_1110 checks8_rep61_1111

theorem checks8_maps : classMaps8OK = true :=
  classMaps8OK_of_slices checks8_maps_0 checks8_maps_1

theorem checks8_census_meta :
    (census8.length == 1938 && census8.all (fun c => decide (c.1 < 62) && decide (c.2.1 < 4))) = true := by
  decide +kernel

theorem checks8_census_chain : chainLt (census8.map census8Code) = true := by
  have hlen : (census8.map census8Code).length = 1938 := by
    rw [List.length_map]
    have := checks8_census_meta
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have s0 := (census8SliceOK_eq 0 243).symm.trans checks8_census_0
  have s1 := (census8SliceOK_eq 242 485).symm.trans checks8_census_1
  have s2 := (census8SliceOK_eq 484 727).symm.trans checks8_census_2
  have s3 := (census8SliceOK_eq 726 969).symm.trans checks8_census_3
  have s4 := (census8SliceOK_eq 968 1211).symm.trans checks8_census_4
  have s5 := (census8SliceOK_eq 1210 1453).symm.trans checks8_census_5
  have s6 := (census8SliceOK_eq 1452 1695).symm.trans checks8_census_6
  have s7 := (census8SliceOK_eq 1694 1938).symm.trans checks8_census_7
  have h01 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) s0 s1
  have h02 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h01 s2
  have h03 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h02 s3
  have h04 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h03 s4
  have h05 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h04 s5
  have h06 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]; omega) h05 s6
  have h07 := chainLt_slice_merge (by omega) (by omega) (by rw [hlen]) h06 s7
  rw [List.drop_zero, show 1938 - 0 = (census8.map census8Code).length from hlen.symm,
    List.take_length] at h07
  exact h07

theorem checks8_census : census8OK = true := by
  unfold census8OK
  rw [Bool.and_eq_true]
  exact ⟨checks8_census_meta, checks8_census_chain⟩

theorem checks8_surv_mem :
    (List.range 62).all (fun i => (survivorPartsByRep8.getD i []).all fun p =>
      survivorParts8.contains (i, p.1, p.2.1, p.2.2)) = true := by
  decide +kernel

theorem survivorParts8_count :
    (survivorParts8.map (fun p => (survivorCellGroups8.getD p.2.2.2 []).length)).sum = 7092 := by
  decide +kernel

theorem survivorParts8_len : survivorParts8.length = 717 := by decide +kernel

theorem survivorCellGroups8_len : survivorCellGroups8.length = 96 := by decide +kernel

/-- Bundle of all kernel checks of the `t = 8` census and first-stage grouped sweep. -/
structure Checks8 : Prop where
  floors : checkFloors bcbFloor8 = true
  sigs : checkSigs nerveTable8 bcbFloor8 8 sig8Tree = true
  reps : ∀ i < 62, checkRepFirstStage sig8Tree (survivorPartsByRep8.getD i []) (rep8 i) = true
  maps : classMaps8OK = true
  census : census8OK = true
  survMem :
    (List.range 62).all (fun i => (survivorPartsByRep8.getD i []).all fun p =>
      survivorParts8.contains (i, p.1, p.2.1, p.2.2)) = true

/-- All kernel checks of the `t = 8` 62-class census and first-stage grouped sweep. -/
theorem checks8 : Checks8 where
  floors := checks8_floors
  sigs := checks8_sigs
  reps := by
    intro i hi
    interval_cases i
    · exact checks8_rep0
    · exact checks8_rep1
    · exact checks8_rep2
    · exact checks8_rep3
    · exact checks8_rep4
    · exact checks8_rep5
    · exact checks8_rep6
    · exact checks8_rep7
    · exact checks8_rep8
    · exact checks8_rep9
    · exact checks8_rep10
    · exact checks8_rep11
    · exact checks8_rep12
    · exact checks8_rep13
    · exact checks8_rep14
    · exact checks8_rep15
    · exact checks8_rep16
    · exact checks8_rep17
    · exact checks8_rep18
    · exact checks8_rep19
    · exact checks8_rep20
    · exact checks8_rep21
    · exact checks8_rep22
    · exact checks8_rep23
    · exact checks8_rep24
    · exact checks8_rep25
    · exact checks8_rep26
    · exact checks8_rep27
    · exact checks8_rep28
    · exact checks8_rep29
    · exact checks8_rep30
    · exact checks8_rep31
    · exact checks8_rep32
    · exact checks8_rep33
    · exact checks8_rep34
    · exact checks8_rep35
    · exact checks8_rep36
    · exact checks8_rep37
    · exact checks8_rep38
    · exact checks8_rep39
    · exact checks8_rep40
    · exact checks8_rep41
    · exact checks8_rep42
    · exact checks8_rep43
    · exact checks8_rep44
    · exact checks8_rep45
    · exact checks8_rep46
    · exact checks8_rep47
    · exact checks8_rep48
    · exact checks8_rep49
    · exact checks8_rep50
    · exact checks8_rep51
    · exact checks8_rep52
    · exact checks8_rep53
    · exact checks8_rep54
    · exact checks8_rep55
    · exact checks8_rep56
    · exact checks8_rep57
    · exact checks8_rep58
    · exact checks8_rep59
    · exact checks8_rep60
    · exact checks8_rep61
  maps := checks8_maps
  census := checks8_census
  survMem := checks8_surv_mem


end Sweep
end KnotVolume
