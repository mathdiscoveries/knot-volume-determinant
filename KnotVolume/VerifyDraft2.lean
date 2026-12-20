/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume.PaperDraft2

/-!
# Historical Draft 2 Axiom Verification Manifest for `KnotVolume` (161 Declarations)

Limited-scope historical verification manifest retained from Draft 2 covering `161` explicitly
listed declarations (`156` upstream core theorems across `DefsAndMaps`, `TauBounds`,
`CriticalLowering`, `ConstantsAndNerve`, `TutteAndWitnesses`, and `MainTheorems`, plus `5`
alignment theorems in `PaperDraft2`). Later library modules (including `NervePolyhedron`,
`Sweep7*`, `Sweep8*`, `prop_t7_reduction`, `prop_t8_first_stage`, and `thm_tj7`) are NOT listed
here; see `KnotVolume/Verify.lean` for the current `1,349`-declaration axiom audit of the library.
All `161` declarations listed below depend strictly on a subset of Lean 4's three standard
foundational axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

-- DefsAndMaps.lean (31 public theorems)
#print axioms KnotVolume.mem_activeSet_iff
#print axioms KnotVolume.treeTermNat_cast
#print axioms KnotVolume.weightedTauNat_cast
#print axioms KnotVolume.treeTermReal_eq_prod_free
#print axioms KnotVolume.treeTermNat_eq_prod_free
#print axioms KnotVolume.FinMultigraph.adjOn_symm
#print axioms KnotVolume.FinMultigraph.adjOn_mono
#print axioms KnotVolume.FinMultigraph.reach_mono
#print axioms KnotVolume.FinMultigraph.connectedOn_mono
#print axioms KnotVolume.FinMultigraph.reach_symm
#print axioms KnotVolume.FinMultigraph.adjOnBool_eq_true_iff
#print axioms KnotVolume.FinMultigraph.reachSet_mono_step
#print axioms KnotVolume.FinMultigraph.reachSet_mono
#print axioms KnotVolume.FinMultigraph.reachSet_sound
#print axioms KnotVolume.FinMultigraph.reachSet_stabilizes
#print axioms KnotVolume.FinMultigraph.reachSet_complete
#print axioms KnotVolume.FinMultigraph.isConnectedBool_eq_true_iff
#print axioms KnotVolume.FinMultigraph.mem_spanningTrees_iff
#print axioms KnotVolume.FinMultigraph.mem_compOf_iff
#print axioms KnotVolume.FinMultigraph.compOf_eq_iff
#print axioms KnotVolume.FinMultigraph.components_empty_card
#print axioms KnotVolume.FinMultigraph.connectedOn_iff_components_card_one
#print axioms KnotVolume.FinMultigraph.components_insert_diff_card
#print axioms KnotVolume.FinMultigraph.exists_spanningTree_between
#print axioms KnotVolume.FinMultigraph.exists_spanningTree
#print axioms KnotVolume.FinMultigraph.exists_spanningTree_mem
#print axioms KnotVolume.FinMultigraph.exists_spanningTree_notMem
#print axioms KnotVolume.FinMultigraph.exists_tree_active
#print axioms KnotVolume.bcbWeightPrint_le_cons
#print axioms KnotVolume.bcbCutCons_le_print
#print axioms KnotVolume.bcbPrinted_le_bcbUpper

-- TauBounds.lean (9 public theorems)
#print axioms KnotVolume.prod_trees_active_free_eq
#print axioms KnotVolume.rpow_prod_trees_eq
#print axioms KnotVolume.boundA_le_tau
#print axioms KnotVolume.boundB_le_tau
#print axioms KnotVolume.placement_minimization
#print axioms KnotVolume.boundA_min_placement_le_tau
#print axioms KnotVolume.boundA_nat_root_le_tau
#print axioms KnotVolume.boundB_nat_root_le_tau
#print axioms KnotVolume.lem_tau_bounds

-- CriticalLowering.lean (21 public theorems)
#print axioms KnotVolume.weightedTauNat_update_eq
#print axioms KnotVolume.coeffActiveNat_pos
#print axioms KnotVolume.weightedTauNat_update_succ_ge
#print axioms KnotVolume.weightedTauNat_mono
#print axioms KnotVolume.weightedTauNat_add_diff_le
#print axioms KnotVolume.FinMultigraph.weightedTauNat_add_diff_le
#print axioms KnotVolume.weightedTauNat_pos
#print axioms KnotVolume.bcbWeightCons_eq_of_ge_five
#print axioms KnotVolume.bcbCutCons_eq_of_ge_five
#print axioms KnotVolume.bcbWeightPrint_eq_of_ge_five
#print axioms KnotVolume.bcbCutPrint_eq_of_ge_five
#print axioms KnotVolume.le_maxTwist
#print axioms KnotVolume.bcbUpper_eq_of_ge_five_mod
#print axioms KnotVolume.bcbPrinted_eq_of_ge_five_mod
#print axioms KnotVolume.bcbUpper_update_ge_five
#print axioms KnotVolume.MatchesPart.pos
#print axioms KnotVolume.critical_cell_lowering
#print axioms KnotVolume.vol_det_lift_from_lowered
#print axioms KnotVolume.upward_expansion_bound
#print axioms KnotVolume.upward_expansion_finite
#print axioms KnotVolume.lem_critical_lowering

-- ConstantsAndNerve.lean (61 public theorems)
#print axioms KnotVolume.QPair.norm_den_pos
#print axioms KnotVolume.QPair.norm_toReal
#print axioms KnotVolume.QPair.add_den_pos
#print axioms KnotVolume.QPair.mul_den_pos
#print axioms KnotVolume.QPair.divNat_den_pos
#print axioms KnotVolume.QPair.add_toReal
#print axioms KnotVolume.QPair.mul_toReal
#print axioms KnotVolume.QPair.divNat_toReal
#print axioms KnotVolume.QPair.lt_of_ltBool
#print axioms KnotVolume.QPair.le_of_leBool
#print axioms KnotVolume.fwdDiff_zero
#print axioms KnotVolume.fwdDiff_succ
#print axioms KnotVolume.fwdDiff_succ_right
#print axioms KnotVolume.fwdDiff_add
#print axioms KnotVolume.fwdDiff_shift
#print axioms KnotVolume.CompletelyMonotone.antitone_fwdDiff
#print axioms KnotVolume.CompletelyMonotone.add
#print axioms KnotVolume.CompletelyMonotone.shift
#print axioms KnotVolume.CompletelyMonotone.step
#print axioms KnotVolume.CompletelyMonotone.mul
#print axioms KnotVolume.fwdDiff_inv_linear
#print axioms KnotVolume.completelyMonotone_inv_linear
#print axioms KnotVolume.completelyMonotone_inv_sq
#print axioms KnotVolume.summable_fwdDiff
#print axioms KnotVolume.euler_step
#print axioms KnotVolume.euler_accel_eq
#print axioms KnotVolume.euler_accel_bounds
#print axioms KnotVolume.IntIV.sub_contains
#print axioms KnotVolume.listDiffIV_length
#print axioms KnotVolume.listDiffIV_getElem
#print axioms KnotVolume.altListSumIV_contains
#print axioms KnotVolume.eulerIterIV_spec
#print axioms KnotVolume.eulerBoundsIV_sound
#print axioms KnotVolume.intIV_inv_nat_contains
#print axioms KnotVolume.catalanG_eq_div
#print axioms KnotVolume.summable_inv_linear_sq
#print axioms KnotVolume.catalanG_bounds
#print axioms KnotVolume.catalanG_pos
#print axioms KnotVolume.v8_bounds
#print axioms KnotVolume.sqrt3_bounds
#print axioms KnotVolume.v3_bounds
#print axioms KnotVolume.QPair.pow_den_pos
#print axioms KnotVolume.QPair.pow_toReal
#print axioms KnotVolume.expTaylorLoQP_den_pos
#print axioms KnotVolume.expTaylorLoQP_toReal
#print axioms KnotVolume.expTaylorHiQP_den_pos
#print axioms KnotVolume.expTaylorLoQP_le_exp
#print axioms KnotVolume.exp_le_expTaylorHiQP
#print axioms KnotVolume.catalanG_div_pi_bounds
#print axioms KnotVolume.exp_catalanG_div_pi_bounds
#print axioms KnotVolume.orthoscheme_sum_le_catalan
#print axioms KnotVolume.hemisphere_edge_count
#print axioms KnotVolume.abev_lemma32_equiv
#print axioms KnotVolume.nerveThreshold_shift
#print axioms KnotVolume.lem_nerve_bound
#print axioms KnotVolume.nerveExp_floor_and_margin
#print axioms KnotVolume.nerveThreshold_eq_of_cert
#print axioms KnotVolume.nerveThresholds_t5
#print axioms KnotVolume.nerveThresholds_t6
#print axioms KnotVolume.nerveThresholds_t7_and_margin
#print axioms KnotVolume.nerveThresholds_t8_and_margin

-- TutteAndWitnesses.lean (26 public theorems)
#print axioms KnotVolume.tutte_dvd_all
#print axioms KnotVolume.tutteRooted_values
#print axioms KnotVolume.tutte_e6_orbit_sum_and_fault1
#print axioms KnotVolume.log_gt_of_exp16
#print axioms KnotVolume.log_lt_of_exp16
#print axioms KnotVolume.log_1024_bounds
#print axioms KnotVolume.log_1472_bounds
#print axioms KnotVolume.log_1845_bounds
#print axioms KnotVolume.log_6897_bounds
#print axioms KnotVolume.log_8393_bounds
#print axioms KnotVolume.bondGraph_spanningTrees_eq
#print axioms KnotVolume.bondGraph_spanningTrees_card
#print axioms KnotVolume.bondGraph_weightedTau_all_paths
#print axioms KnotVolume.worked_7bond_check
#print axioms KnotVolume.worked_8bond_check
#print axioms KnotVolume.listReach_iff_connectedOn
#print axioms KnotVolume.isTreeList_eq_true_iff
#print axioms KnotVolume.treeTermList_eq
#print axioms KnotVolume.listTreeCountAndSum_eq
#print axioms KnotVolume.spanningTrees_card_and_tau_via_list
#print axioms KnotVolume.witness_E7_21_complete
#print axioms KnotVolume.witness_E8_76_complete
#print axioms KnotVolume.witness_E8_143_ratio
#print axioms KnotVolume.sweep_tallies_exact
#print axioms KnotVolume.exp_v3_div_pi_bounds
#print axioms KnotVolume.burton_thresholds_t7_t8

-- MainTheorems.lean (8 public theorems)
#print axioms KnotVolume.vol_det_of_criticalCellDecided
#print axioms KnotVolume.vol_det_of_rowDecided
#print axioms KnotVolume.vol_det_of_critical_reduction
#print axioms KnotVolume.prop_t7_reduction_conditional
#print axioms KnotVolume.thm_tj7_conditional
#print axioms KnotVolume.prop_t8_reduction_conditional
#print axioms KnotVolume.thm_tj8_conditional
#print axioms KnotVolume.external_hypotheses_nonvacuous

-- PaperDraft2.lean (5 public theorems)
#print axioms KnotVolume.paper_lem2_tau_bounds
#print axioms KnotVolume.paper_lem3_critical_lowering
#print axioms KnotVolume.paper_prop3_kernel_checks
#print axioms KnotVolume.paper_thm1_tj7_conditional
#print axioms KnotVolume.paper_thm2_tj8_conditional
