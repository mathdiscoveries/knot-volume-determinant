/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KnotVolume

/-!
# Pure-Kernel Axiom Verification for `KnotVolume`

Verifies that all 1,349 explicitly listed public theorems and lemmas across the proved
modules of `KnotVolume` depend strictly on Lean 4 standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), excluding compiler-generated auxiliary
equation lemmas (such as `*.eq_1`) and `Sanity.lean`.
-/

-- KnotVolume.ConstantsAndNerve (61 public theorems)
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

-- KnotVolume.CriticalLowering (21 public theorems)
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

-- KnotVolume.DefsAndMaps (31 public theorems)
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

-- KnotVolume.Headline7 (3 public theorems)
#print axioms KnotVolume.Sweep.relabel_sigma
#print axioms KnotVolume.Sweep.reduce_to_rep
#print axioms KnotVolume.Sweep.thm_tj7_of_checks

-- KnotVolume.HeadlineSpec (4 public theorems)
#print axioms KnotVolume.matchesRepTable_rep7
#print axioms KnotVolume.matchesRepTable_iff_eq_rep7
#print axioms KnotVolume.prop_t7_reduction
#print axioms KnotVolume.thm_tj7

-- KnotVolume.MainTheorems (12 public theorems)
#print axioms KnotVolume.TwistReducedConfig.two_le
#print axioms KnotVolume.TwistReducedConfig.toTaitDatum_tau
#print axioms KnotVolume.TwistReducedConfig.odd_tau_of_linkComponentCount_eq_one
#print axioms KnotVolume.vol_det_of_criticalCellDecided
#print axioms KnotVolume.vol_det_of_rowDecided
#print axioms KnotVolume.vol_det_of_critical_reduction
#print axioms KnotVolume.prop_t7_reduction_conditional
#print axioms KnotVolume.thm_tj7_conditional
#print axioms KnotVolume.prop_t8_reduction_conditional
#print axioms KnotVolume.thm_tj8_conditional
#print axioms KnotVolume.spanningTrees_eq_mapTrees_of_iso
#print axioms KnotVolume.external_hypotheses_nonvacuous

-- KnotVolume.MapCensus7 (18 public theorems)
#print axioms KnotVolume.Sweep.commutesAlpha_one
#print axioms KnotVolume.Sweep.CommutesAlpha.inv
#print axioms KnotVolume.Sweep.CommutesAlpha.mul
#print axioms KnotVolume.Sweep.rootedIso_refl
#print axioms KnotVolume.Sweep.RootedIso.symm
#print axioms KnotVolume.Sweep.RootedIso.trans
#print axioms KnotVolume.Sweep.nextLevel_map
#print axioms KnotVolume.Sweep.heapLevel_iso
#print axioms KnotVolume.Sweep.heapList_iso
#print axioms KnotVolume.Sweep.idxOf_map_inj
#print axioms KnotVolume.Sweep.discCode_map
#print axioms KnotVolume.Sweep.heapCode_iso
#print axioms KnotVolume.Sweep.lexLt_irrefl
#print axioms KnotVolume.Sweep.lexLt_trans
#print axioms KnotVolume.Sweep.chainLt_pairwise
#print axioms KnotVolume.Sweep.chainLt_nodup
#print axioms KnotVolume.Sweep.census_pns
#print axioms KnotVolume.Sweep.census7_complete

-- KnotVolume.NervePolyhedron (68 public theorems)
#print axioms KnotVolume.perm_iter_lt_card_gen
#print axioms KnotVolume.perm_exists_pos_period
#print axioms KnotVolume.sameOrbit_refl
#print axioms KnotVolume.sameOrbit_symm
#print axioms KnotVolume.sameOrbit_trans
#print axioms KnotVolume.permOrbitCount_eq_card_quotient
#print axioms KnotVolume.permOrbitCount_conj
#print axioms KnotVolume.permOrbitCount_mul_comm
#print axioms KnotVolume.permOrbitCount_mul_swap_of_same
#print axioms KnotVolume.permOrbitCount_mul_swap_of_not_same
#print axioms KnotVolume.permOrbitCount_mul_swap_le
#print axioms KnotVolume.card_dart_eq
#print axioms KnotVolume.orbitLabel_eq_iff_sameOrbit
#print axioms KnotVolume.vertexOf_eq_iff_sameOrbit
#print axioms KnotVolume.faceOf_eq_iff_sameOrbit
#print axioms KnotVolume.dartCode_lt_two_mul
#print axioms KnotVolume.vertexOf_lt_two_mul
#print axioms KnotVolume.faceOf_lt_two_mul
#print axioms KnotVolume.vertexOf_ne_faceNode
#print axioms KnotVolume.allDarts_nodup'
#print axioms KnotVolume.list_filter_allDarts_length
#print axioms KnotVolume.orbitLabel_filter_eq_permOrbitCount
#print axioms KnotVolume.numVertices_eq_permOrbitCount
#print axioms KnotVolume.numFaces_eq_permOrbitCount
#print axioms KnotVolume.vertexIds_mem_iff'
#print axioms KnotVolume.strandCode_injective
#print axioms KnotVolume.mem_allStrands
#print axioms KnotVolume.allStrands_nodup
#print axioms KnotVolume.card_strand_eq
#print axioms KnotVolume.strandOrbitLabel_eq_iff_sameOrbit
#print axioms KnotVolume.medialOrbitCount_eq_permOrbitCount
#print axioms KnotVolume.mapVAdj_symm
#print axioms KnotVolume.mapVAdj_rt_symm
#print axioms KnotVolume.connectsVertices_iff_rt
#print axioms KnotVolume.alphaSub_empty
#print axioms KnotVolume.alphaSub_univ
#print axioms KnotVolume.alphaSub_insert
#print axioms KnotVolume.alphaSub_mul_compl
#print axioms KnotVolume.permOrbitCount_mul_alphaSub_le
#print axioms KnotVolume.vertexIds_nodup
#print axioms KnotVolume.card_vertexIds_subtype
#print axioms KnotVolume.vCompCount_empty
#print axioms KnotVolume.vCompCount_insert
#print axioms KnotVolume.vCompCount_le_add_card
#print axioms KnotVolume.vCompCount_eq_one_iff
#print axioms KnotVolume.sameOrbit_alphaSub_imp_vComp
#print axioms KnotVolume.permOrbitCount_sigma_alphaSub_of_tree
#print axioms KnotVolume.permOrbitCount_sigma_alphaSub_ge_two_of_not_tree
#print axioms KnotVolume.euler_of_planarNonsep
#print axioms KnotVolume.loopless_of_planarNonsep
#print axioms KnotVolume.facePerm_ne_self_of_planarNonsep
#print axioms KnotVolume.sigma_ne_self_of_planarNonsep
#print axioms KnotVolume.connects_erase_of_planarNonsep
#print axioms KnotVolume.exists_tree_avoiding_of_planarNonsep
#print axioms KnotVolume.bridgeless_of_planarNonsep
#print axioms KnotVolume.card_nerveEdgeId
#print axioms KnotVolume.card_polyEdge
#print axioms KnotVolume.exists_nerveEdgeId_of_mem_nerveEdges
#print axioms KnotVolume.card_polyEdge_whiteFace
#print axioms KnotVolume.memDarkTri_eq_true_iff
#print axioms KnotVolume.card_darkTri_mem
#print axioms KnotVolume.hemisphereEdges_card_and_bounds
#print axioms KnotVolume.hemisphereEdges_card
#print axioms KnotVolume.admissible_of_twistReduced
#print axioms KnotVolume.odd_tau_iff_odd_stateTau
#print axioms KnotVolume.stateTau_cross_eq
#print axioms KnotVolume.even_medialOrbitCount
#print axioms KnotVolume.odd_tau_iff_linkComponentCount_eq_one

-- KnotVolume.PaperDraft2 (5 public theorems)
#print axioms KnotVolume.paper_lem2_tau_bounds
#print axioms KnotVolume.paper_lem3_critical_lowering
#print axioms KnotVolume.paper_prop3_kernel_checks
#print axioms KnotVolume.paper_thm1_tj7_conditional
#print axioms KnotVolume.paper_thm2_tj8_conditional

-- KnotVolume.PlaneMaps (6 public theorems)
#print axioms KnotVolume.dartCode_injective
#print axioms KnotVolume.mem_allDarts
#print axioms KnotVolume.alphaPerm_apply
#print axioms KnotVolume.alphaPerm_mul_self
#print axioms KnotVolume.dualPerm_dualPerm
#print axioms KnotVolume.mirrorPerm_mirrorPerm

-- KnotVolume.RelabelInv (33 public theorems)
#print axioms KnotVolume.SanityHelpers.lobachevskyFn_pi4
#print axioms KnotVolume.SanityHelpers.lobachevskyFn_deriv
#print axioms KnotVolume.SanityHelpers.relabel_preserves_planarNonsep
#print axioms KnotVolume.SanityHelpers.relabel_preserves_crossings
#print axioms KnotVolume.SanityHelpers.relabel_preserves_tau
#print axioms KnotVolume.SanityHelpers.relabel_preserves_admissible
#print axioms KnotVolume.SanityHelpers.relabel_comp
#print axioms KnotVolume.SanityHelpers.relabel_mirror
#print axioms KnotVolume.SanityHelpers.relabel_dual
#print axioms KnotVolume.SanityHelpers.witBase_planar
#print axioms KnotVolume.SanityHelpers.witBase_adm
#print axioms KnotVolume.SanityHelpers.witBase_cross
#print axioms KnotVolume.SanityHelpers.witBase_tau
#print axioms KnotVolume.SanityHelpers.witBase_size_ge3
#print axioms KnotVolume.SanityHelpers.witX0_dual_dual
#print axioms KnotVolume.SanityHelpers.witX0_mirror_mirror
#print axioms KnotVolume.SanityHelpers.commutesAlpha_alphaPerm
#print axioms KnotVolume.SanityHelpers.relabel_alphaPerm_dual_mirror
#print axioms KnotVolume.SanityHelpers.witOrbit_relabel
#print axioms KnotVolume.SanityHelpers.witOrbit_dual
#print axioms KnotVolume.SanityHelpers.witOrbit_mirror
#print axioms KnotVolume.SanityHelpers.sanityCfg5_tau
#print axioms KnotVolume.SanityHelpers.sanityCfg5_not_row
#print axioms KnotVolume.SanityHelpers.sanityCfg5_not_crit
#print axioms KnotVolume.SanityHelpers.rootedPNSSetoid_rep14_not_rel
#print axioms KnotVolume.SanityHelpers.wit8Base_planar
#print axioms KnotVolume.SanityHelpers.wit8Base_adm
#print axioms KnotVolume.SanityHelpers.wit8Base_cross
#print axioms KnotVolume.SanityHelpers.wit8Base_tau
#print axioms KnotVolume.SanityHelpers.wit8Base_size_ge2
#print axioms KnotVolume.SanityHelpers.wit8Orbit_relabel
#print axioms KnotVolume.SanityHelpers.wit8Orbit_dual
#print axioms KnotVolume.SanityHelpers.wit8Orbit_mirror

-- KnotVolume.Sweep7 (1 public theorems)
#print axioms KnotVolume.Sweep.seven_pos

-- KnotVolume.Sweep7Checks (8 public theorems)
#print axioms KnotVolume.Sweep.checks7_floors
#print axioms KnotVolume.Sweep.checks7_sigs
#print axioms KnotVolume.Sweep.checks7_rep14
#print axioms KnotVolume.Sweep.checks7_lefts
#print axioms KnotVolume.Sweep.checks7_maps
#print axioms KnotVolume.Sweep.checks7_census
#print axioms KnotVolume.Sweep.checks7
#print axioms KnotVolume.Sweep.thm_tj7

-- KnotVolume.Sweep7Reps0 (5 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep0
#print axioms KnotVolume.Sweep.checks7_rep1
#print axioms KnotVolume.Sweep.checks7_rep2
#print axioms KnotVolume.Sweep.checks7_rep3
#print axioms KnotVolume.Sweep.checks7_rep4

-- KnotVolume.Sweep7Reps1 (4 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep5_0
#print axioms KnotVolume.Sweep.checks7_rep5_1
#print axioms KnotVolume.Sweep.checks7_rep5
#print axioms KnotVolume.Sweep.checks7_rep6

-- KnotVolume.Sweep7Reps2 (3 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep7
#print axioms KnotVolume.Sweep.checks7_rep8
#print axioms KnotVolume.Sweep.checks7_rep9

-- KnotVolume.Sweep7Reps3 (4 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep10_0
#print axioms KnotVolume.Sweep.checks7_rep10_1
#print axioms KnotVolume.Sweep.checks7_rep10
#print axioms KnotVolume.Sweep.checks7_rep15

-- KnotVolume.Sweep7Reps4 (3 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep11_0
#print axioms KnotVolume.Sweep.checks7_rep11_1
#print axioms KnotVolume.Sweep.checks7_rep11

-- KnotVolume.Sweep7Reps5 (3 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep12_0
#print axioms KnotVolume.Sweep.checks7_rep12_1
#print axioms KnotVolume.Sweep.checks7_rep12

-- KnotVolume.Sweep7Reps6 (3 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep13_0
#print axioms KnotVolume.Sweep.checks7_rep13_1
#print axioms KnotVolume.Sweep.checks7_rep13

-- KnotVolume.Sweep7Reps7 (6 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep16_0
#print axioms KnotVolume.Sweep.checks7_rep16_1
#print axioms KnotVolume.Sweep.checks7_rep16
#print axioms KnotVolume.Sweep.checks7_rep17_0
#print axioms KnotVolume.Sweep.checks7_rep17_1
#print axioms KnotVolume.Sweep.checks7_rep17

-- KnotVolume.Sweep7Reps8 (2 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep14_00
#print axioms KnotVolume.Sweep.checks7_rep14_01

-- KnotVolume.Sweep7Reps9 (2 public theorems)
#print axioms KnotVolume.Sweep.checks7_rep14_10
#print axioms KnotVolume.Sweep.checks7_rep14_11

-- KnotVolume.Sweep7Sigs0 (9 public theorems)
#print axioms KnotVolume.Sweep.checks7_sigs_top
#print axioms KnotVolume.Sweep.checks7_sig_00000
#print axioms KnotVolume.Sweep.checks7_sig_00001
#print axioms KnotVolume.Sweep.checks7_sig_00010
#print axioms KnotVolume.Sweep.checks7_sig_00011
#print axioms KnotVolume.Sweep.checks7_sig_00100
#print axioms KnotVolume.Sweep.checks7_sig_00101
#print axioms KnotVolume.Sweep.checks7_sig_00110
#print axioms KnotVolume.Sweep.checks7_sig_00111

-- KnotVolume.Sweep7Sigs1 (8 public theorems)
#print axioms KnotVolume.Sweep.checks7_sig_01000
#print axioms KnotVolume.Sweep.checks7_sig_01001
#print axioms KnotVolume.Sweep.checks7_sig_01010
#print axioms KnotVolume.Sweep.checks7_sig_01011
#print axioms KnotVolume.Sweep.checks7_sig_01100
#print axioms KnotVolume.Sweep.checks7_sig_01101
#print axioms KnotVolume.Sweep.checks7_sig_01110
#print axioms KnotVolume.Sweep.checks7_sig_01111

-- KnotVolume.Sweep7Sigs2 (8 public theorems)
#print axioms KnotVolume.Sweep.checks7_sig_10000
#print axioms KnotVolume.Sweep.checks7_sig_10001
#print axioms KnotVolume.Sweep.checks7_sig_10010
#print axioms KnotVolume.Sweep.checks7_sig_10011
#print axioms KnotVolume.Sweep.checks7_sig_10100
#print axioms KnotVolume.Sweep.checks7_sig_10101
#print axioms KnotVolume.Sweep.checks7_sig_10110
#print axioms KnotVolume.Sweep.checks7_sig_10111

-- KnotVolume.Sweep7Sigs3 (8 public theorems)
#print axioms KnotVolume.Sweep.checks7_sig_11000
#print axioms KnotVolume.Sweep.checks7_sig_11001
#print axioms KnotVolume.Sweep.checks7_sig_11010
#print axioms KnotVolume.Sweep.checks7_sig_11011
#print axioms KnotVolume.Sweep.checks7_sig_11100
#print axioms KnotVolume.Sweep.checks7_sig_11101
#print axioms KnotVolume.Sweep.checks7_sig_11110
#print axioms KnotVolume.Sweep.checks7_sig_11111

-- KnotVolume.SweepCore (35 public theorems)
#print axioms KnotVolume.Sweep.NTree.all_find?
#print axioms KnotVolume.Sweep.NTree.all_of_depth
#print axioms KnotVolume.Sweep.perm_apply_inv_self
#print axioms KnotVolume.Sweep.perm_inv_apply_self
#print axioms KnotVolume.Sweep.dartOfCode_dartCode
#print axioms KnotVolume.Sweep.cbvNat_eq
#print axioms KnotVolume.Sweep.cbvMax_eq
#print axioms KnotVolume.Sweep.irootAux_pow_le
#print axioms KnotVolume.Sweep.iroot_pow_le
#print axioms KnotVolume.Sweep.bcbWeightCons_le_wUp
#print axioms KnotVolume.Sweep.cutDown_le_bcbCutCons
#print axioms KnotVolume.Sweep.sum_ofFn_eq
#print axioms KnotVolume.Sweep.foldr_max_ofFn
#print axioms KnotVolume.Sweep.foldr_max_perm
#print axioms KnotVolume.Sweep.bcbUpper_le_bcbU
#print axioms KnotVolume.Sweep.floorCert_sound
#print axioms KnotVolume.Sweep.floorCert_pos
#print axioms KnotVolume.Sweep.nerveTable7_sound
#print axioms KnotVolume.Sweep.nerveMaxOfEdges_eq
#print axioms KnotVolume.Sweep.selectDiags_map
#print axioms KnotVolume.Sweep.nerveEdgesFast_eq
#print axioms KnotVolume.Sweep.compatAt_iff
#print axioms KnotVolume.Sweep.diagCompatible_iff_compatAt
#print axioms KnotVolume.Sweep.le_maxCompat_build
#print axioms KnotVolume.Sweep.maxCompat_build_mem
#print axioms KnotVolume.Sweep.foldl_max_le
#print axioms KnotVolume.Sweep.le_foldl_max_init
#print axioms KnotVolume.Sweep.le_foldl_max
#print axioms KnotVolume.Sweep.maxCompat_nerveTree_eq
#print axioms KnotVolume.Sweep.list_all_congr
#print axioms KnotVolume.Sweep.checkRepFast_eq
#print axioms KnotVolume.Sweep.boolLists_succ_all
#print axioms KnotVolume.Sweep.checkRep_of_bits
#print axioms KnotVolume.Sweep.checkRepFastBit_of_bits2
#print axioms KnotVolume.Sweep.checkRep_of_bits2

-- KnotVolume.SweepLists (44 public theorems)
#print axioms KnotVolume.Sweep.mem_boolLists_iff
#print axioms KnotVolume.Sweep.boolLists_nodup
#print axioms KnotVolume.Sweep.bit_ofFn
#print axioms KnotVolume.Sweep.bit_eq_getElem
#print axioms KnotVolume.Sweep.labOf_labList
#print axioms KnotVolume.Sweep.labList_mem
#print axioms KnotVolume.Sweep.labOf_eq_bundle
#print axioms KnotVolume.Sweep.mem_setOf
#print axioms KnotVolume.Sweep.setOf_setList
#print axioms KnotVolume.Sweep.setList_mem
#print axioms KnotVolume.Sweep.setOf_injOn
#print axioms KnotVolume.Sweep.univ_filter_eq_toFinset
#print axioms KnotVolume.Sweep.prod_univ_filter
#print axioms KnotVolume.Sweep.card_univ_filter
#print axioms KnotVolume.Sweep.sum_map_ite_one
#print axioms KnotVolume.Sweep.treeLists_length
#print axioms KnotVolume.Sweep.treeLists_nodup
#print axioms KnotVolume.Sweep.mapTrees_eq
#print axioms KnotVolume.Sweep.sum_mapTrees
#print axioms KnotVolume.Sweep.card_filter_mapTrees
#print axioms KnotVolume.Sweep.activeSet_setOf
#print axioms KnotVolume.Sweep.held_eq
#print axioms KnotVolume.Sweep.held_card
#print axioms KnotVolume.Sweep.mem_activeSet_free
#print axioms KnotVolume.Sweep.mem_freeEdges
#print axioms KnotVolume.Sweep.freeEdges_nodup
#print axioms KnotVolume.Sweep.natInsert_perm
#print axioms KnotVolume.Sweep.natSort_perm
#print axioms KnotVolume.Sweep.natInsert_pairwise
#print axioms KnotVolume.Sweep.natSort_pairwise
#print axioms KnotVolume.Sweep.card_class_eq
#print axioms KnotVolume.Sweep.edgeActiveCount_class_eq
#print axioms KnotVolume.Sweep.card_all_eq
#print axioms KnotVolume.Sweep.edgeActiveCount_all_eq
#print axioms KnotVolume.Sweep.weightedTau_eq
#print axioms KnotVolume.Sweep.mem_descLists
#print axioms KnotVolume.Sweep.mem_sumLists
#print axioms KnotVolume.Sweep.mem_critCells
#print axioms KnotVolume.Sweep.rowFun_ofFn
#print axioms KnotVolume.Sweep.mem_natDedup
#print axioms KnotVolume.Sweep.eraseOne_perm
#print axioms KnotVolume.Sweep.freeAt_map
#print axioms KnotVolume.Sweep.mem_placeRows
#print axioms KnotVolume.Sweep.mem_rowsOf

-- KnotVolume.SweepSound (44 public theorems)
#print axioms KnotVolume.Sweep.zipPow_ofFn
#print axioms KnotVolume.Sweep.zipPow_map
#print axioms KnotVolume.Sweep.rearrange_prod
#print axioms KnotVolume.Sweep.descSort_pairwise
#print axioms KnotVolume.Sweep.descSort_perm
#print axioms KnotVolume.Sweep.natSort_eq_ofFn
#print axioms KnotVolume.Sweep.descSort_eq_ofFn
#print axioms KnotVolume.Sweep.zipPow_sorted_ofFn
#print axioms KnotVolume.Sweep.zipPow_sorted_le
#print axioms KnotVolume.Sweep.boundAReal_nonneg
#print axioms KnotVolume.Sweep.root_le_boundA
#print axioms KnotVolume.Sweep.prod_free_eq
#print axioms KnotVolume.Sweep.classBound_le
#print axioms KnotVolume.Sweep.boundL_A_le
#print axioms KnotVolume.Sweep.classKs_mem_image
#print axioms KnotVolume.Sweep.classKs_nodup
#print axioms KnotVolume.Sweep.boundL_B_le
#print axioms KnotVolume.Sweep.classGe_le
#print axioms KnotVolume.Sweep.classGe_A_le
#print axioms KnotVolume.Sweep.clsGe_B_le
#print axioms KnotVolume.Sweep.nerveOK_sound
#print axioms KnotVolume.Sweep.nerveOK_pos
#print axioms KnotVolume.Sweep.bcbOK_sound
#print axioms KnotVolume.Sweep.nerveOK_mono
#print axioms KnotVolume.Sweep.bcbOK_mono
#print axioms KnotVolume.Sweep.decideBound_mono
#print axioms KnotVolume.Sweep.decideBound_congr
#print axioms KnotVolume.Sweep.cellTarget_sound
#print axioms KnotVolume.Sweep.wUp_of_ge_five
#print axioms KnotVolume.Sweep.cutDown_of_ge_five
#print axioms KnotVolume.Sweep.bcbU_ofFn_eq
#print axioms KnotVolume.Sweep.rowDecided_mono
#print axioms KnotVolume.Sweep.foldl_ite_max
#print axioms KnotVolume.Sweep.foldl_max_mem
#print axioms KnotVolume.Sweep.nerveBest_attained
#print axioms KnotVolume.Sweep.walk_up
#print axioms KnotVolume.Sweep.bumpAt_ofFn
#print axioms KnotVolume.Sweep.getD_ofFn
#print axioms KnotVolume.Sweep.minimumSize_pos
#print axioms KnotVolume.Sweep.decided_of_bound
#print axioms KnotVolume.Sweep.sigOf_A
#print axioms KnotVolume.Sweep.sigOf_B
#print axioms KnotVolume.Sweep.sigOf_D
#print axioms KnotVolume.Sweep.checkRep_sound

-- KnotVolume.TauBounds (9 public theorems)
#print axioms KnotVolume.prod_trees_active_free_eq
#print axioms KnotVolume.rpow_prod_trees_eq
#print axioms KnotVolume.boundA_le_tau
#print axioms KnotVolume.boundB_le_tau
#print axioms KnotVolume.placement_minimization
#print axioms KnotVolume.boundA_min_placement_le_tau
#print axioms KnotVolume.boundA_nat_root_le_tau
#print axioms KnotVolume.boundB_nat_root_le_tau
#print axioms KnotVolume.lem_tau_bounds

-- KnotVolume.TutteAndWitnesses (26 public theorems)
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

-- KnotVolume.HeadlineSpec (3 public theorems)
#print axioms KnotVolume.matchesRepTable8_iff_eq_rep8
#print axioms KnotVolume.matchesRepTable8_rep8
#print axioms KnotVolume.prop_t8_first_stage

-- KnotVolume.Sweep8Base (26 public theorems)
#print axioms KnotVolume.Sweep.boolMaskAux_eq_sum
#print axioms KnotVolume.Sweep.boolMask_ofFn
#print axioms KnotVolume.Sweep.census8SliceOK_eq
#print axioms KnotVolume.Sweep.census8_complete
#print axioms KnotVolume.Sweep.census8_pns
#print axioms KnotVolume.Sweep.chainLt_append_of_overlap
#print axioms KnotVolume.Sweep.chainLt_slice_merge
#print axioms KnotVolume.Sweep.chainLt_take_drop
#print axioms KnotVolume.Sweep.checkLabFirstStage_eq
#print axioms KnotVolume.Sweep.checkRepFirstStageBit_of_bits2
#print axioms KnotVolume.Sweep.checkRepFirstStageBits2_of_bits3
#print axioms KnotVolume.Sweep.checkRepFirstStageBits3_of_bits4
#print axioms KnotVolume.Sweep.checkRepFirstStageFast_eq
#print axioms KnotVolume.Sweep.checkRepFirstStage_of_bits
#print axioms KnotVolume.Sweep.checkRepFirstStage_of_bits2
#print axioms KnotVolume.Sweep.checkRepFirstStage_of_bits3
#print axioms KnotVolume.Sweep.checkRepFirstStage_of_bits4
#print axioms KnotVolume.Sweep.checkRepFirstStage_sound
#print axioms KnotVolume.Sweep.classMaps8OK_of_slices
#print axioms KnotVolume.Sweep.decided_of_bound8
#print axioms KnotVolume.Sweep.eight_pos
#print axioms KnotVolume.Sweep.nerveDiags_getD
#print axioms KnotVolume.Sweep.nerveOK_sound8
#print axioms KnotVolume.Sweep.nerveTable8_sound
#print axioms KnotVolume.Sweep.sigOfPre_eq
#print axioms KnotVolume.Sweep.twistReducedPre_eq

-- KnotVolume.Sweep8Census0 (4 public theorems)
#print axioms KnotVolume.Sweep.checks8_census_0
#print axioms KnotVolume.Sweep.checks8_census_1
#print axioms KnotVolume.Sweep.checks8_floors
#print axioms KnotVolume.Sweep.checks8_maps_0

-- KnotVolume.Sweep8Census1 (3 public theorems)
#print axioms KnotVolume.Sweep.checks8_census_2
#print axioms KnotVolume.Sweep.checks8_census_3
#print axioms KnotVolume.Sweep.checks8_maps_1

-- KnotVolume.Sweep8Census2 (2 public theorems)
#print axioms KnotVolume.Sweep.checks8_census_4
#print axioms KnotVolume.Sweep.checks8_census_5

-- KnotVolume.Sweep8Census3 (2 public theorems)
#print axioms KnotVolume.Sweep.checks8_census_6
#print axioms KnotVolume.Sweep.checks8_census_7

-- KnotVolume.Sweep8Checks (20 public theorems)
#print axioms KnotVolume.Sweep.checks8
#print axioms KnotVolume.Sweep.checks8_census
#print axioms KnotVolume.Sweep.checks8_census_chain
#print axioms KnotVolume.Sweep.checks8_census_meta
#print axioms KnotVolume.Sweep.checks8_maps
#print axioms KnotVolume.Sweep.checks8_rep61
#print axioms KnotVolume.Sweep.checks8_sigSub0
#print axioms KnotVolume.Sweep.checks8_sigSub1
#print axioms KnotVolume.Sweep.checks8_sigSub2
#print axioms KnotVolume.Sweep.checks8_sigSub3
#print axioms KnotVolume.Sweep.checks8_sigSub4
#print axioms KnotVolume.Sweep.checks8_sigSub5
#print axioms KnotVolume.Sweep.checks8_sigSub6
#print axioms KnotVolume.Sweep.checks8_sigSub7
#print axioms KnotVolume.Sweep.checks8_sigs
#print axioms KnotVolume.Sweep.checks8_sigs_top3
#print axioms KnotVolume.Sweep.checks8_surv_mem
#print axioms KnotVolume.Sweep.survivorCellGroups8_len
#print axioms KnotVolume.Sweep.survivorParts8_count
#print axioms KnotVolume.Sweep.survivorParts8_len

-- KnotVolume.Sweep8Reps0 (8 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep61_0000
#print axioms KnotVolume.Sweep.checks8_rep61_0001
#print axioms KnotVolume.Sweep.checks8_rep61_0010
#print axioms KnotVolume.Sweep.checks8_rep61_0011
#print axioms KnotVolume.Sweep.checks8_rep61_0100
#print axioms KnotVolume.Sweep.checks8_rep61_0101
#print axioms KnotVolume.Sweep.checks8_rep61_0110
#print axioms KnotVolume.Sweep.checks8_rep61_0111

-- KnotVolume.Sweep8Reps1 (8 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep61_1000
#print axioms KnotVolume.Sweep.checks8_rep61_1001
#print axioms KnotVolume.Sweep.checks8_rep61_1010
#print axioms KnotVolume.Sweep.checks8_rep61_1011
#print axioms KnotVolume.Sweep.checks8_rep61_1100
#print axioms KnotVolume.Sweep.checks8_rep61_1101
#print axioms KnotVolume.Sweep.checks8_rep61_1110
#print axioms KnotVolume.Sweep.checks8_rep61_1111

-- KnotVolume.Sweep8Reps10 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep2
#print axioms KnotVolume.Sweep.checks8_rep21
#print axioms KnotVolume.Sweep.checks8_rep21_000
#print axioms KnotVolume.Sweep.checks8_rep21_001
#print axioms KnotVolume.Sweep.checks8_rep21_010
#print axioms KnotVolume.Sweep.checks8_rep21_011
#print axioms KnotVolume.Sweep.checks8_rep21_100
#print axioms KnotVolume.Sweep.checks8_rep21_101
#print axioms KnotVolume.Sweep.checks8_rep21_110
#print axioms KnotVolume.Sweep.checks8_rep21_111
#print axioms KnotVolume.Sweep.checks8_rep28
#print axioms KnotVolume.Sweep.checks8_rep51
#print axioms KnotVolume.Sweep.checks8_rep51_00
#print axioms KnotVolume.Sweep.checks8_rep51_01
#print axioms KnotVolume.Sweep.checks8_rep51_10
#print axioms KnotVolume.Sweep.checks8_rep51_11

-- KnotVolume.Sweep8Reps11 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep11
#print axioms KnotVolume.Sweep.checks8_rep11_00
#print axioms KnotVolume.Sweep.checks8_rep11_01
#print axioms KnotVolume.Sweep.checks8_rep11_10
#print axioms KnotVolume.Sweep.checks8_rep11_11
#print axioms KnotVolume.Sweep.checks8_rep35
#print axioms KnotVolume.Sweep.checks8_rep35_00
#print axioms KnotVolume.Sweep.checks8_rep35_01
#print axioms KnotVolume.Sweep.checks8_rep35_10
#print axioms KnotVolume.Sweep.checks8_rep35_11
#print axioms KnotVolume.Sweep.checks8_rep56
#print axioms KnotVolume.Sweep.checks8_rep56_00
#print axioms KnotVolume.Sweep.checks8_rep56_01
#print axioms KnotVolume.Sweep.checks8_rep56_10
#print axioms KnotVolume.Sweep.checks8_rep56_11

-- KnotVolume.Sweep8Reps12 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep15
#print axioms KnotVolume.Sweep.checks8_rep15_00
#print axioms KnotVolume.Sweep.checks8_rep15_01
#print axioms KnotVolume.Sweep.checks8_rep15_10
#print axioms KnotVolume.Sweep.checks8_rep15_11
#print axioms KnotVolume.Sweep.checks8_rep32
#print axioms KnotVolume.Sweep.checks8_rep32_00
#print axioms KnotVolume.Sweep.checks8_rep32_01
#print axioms KnotVolume.Sweep.checks8_rep32_10
#print axioms KnotVolume.Sweep.checks8_rep32_11
#print axioms KnotVolume.Sweep.checks8_rep55
#print axioms KnotVolume.Sweep.checks8_rep55_00
#print axioms KnotVolume.Sweep.checks8_rep55_01
#print axioms KnotVolume.Sweep.checks8_rep55_10
#print axioms KnotVolume.Sweep.checks8_rep55_11

-- KnotVolume.Sweep8Reps13 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep31
#print axioms KnotVolume.Sweep.checks8_rep31_00
#print axioms KnotVolume.Sweep.checks8_rep31_01
#print axioms KnotVolume.Sweep.checks8_rep31_10
#print axioms KnotVolume.Sweep.checks8_rep31_11
#print axioms KnotVolume.Sweep.checks8_rep5
#print axioms KnotVolume.Sweep.checks8_rep52
#print axioms KnotVolume.Sweep.checks8_rep52_00
#print axioms KnotVolume.Sweep.checks8_rep52_01
#print axioms KnotVolume.Sweep.checks8_rep52_10
#print axioms KnotVolume.Sweep.checks8_rep52_11
#print axioms KnotVolume.Sweep.checks8_rep5_00
#print axioms KnotVolume.Sweep.checks8_rep5_01
#print axioms KnotVolume.Sweep.checks8_rep5_10
#print axioms KnotVolume.Sweep.checks8_rep5_11

-- KnotVolume.Sweep8Reps14 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep10
#print axioms KnotVolume.Sweep.checks8_rep14
#print axioms KnotVolume.Sweep.checks8_rep14_00
#print axioms KnotVolume.Sweep.checks8_rep14_01
#print axioms KnotVolume.Sweep.checks8_rep14_10
#print axioms KnotVolume.Sweep.checks8_rep14_11
#print axioms KnotVolume.Sweep.checks8_rep17
#print axioms KnotVolume.Sweep.checks8_rep17_00
#print axioms KnotVolume.Sweep.checks8_rep17_01
#print axioms KnotVolume.Sweep.checks8_rep17_10
#print axioms KnotVolume.Sweep.checks8_rep17_11
#print axioms KnotVolume.Sweep.checks8_rep42
#print axioms KnotVolume.Sweep.checks8_rep42_00
#print axioms KnotVolume.Sweep.checks8_rep42_01
#print axioms KnotVolume.Sweep.checks8_rep42_10
#print axioms KnotVolume.Sweep.checks8_rep42_11

-- KnotVolume.Sweep8Reps15 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep12
#print axioms KnotVolume.Sweep.checks8_rep12_00
#print axioms KnotVolume.Sweep.checks8_rep12_01
#print axioms KnotVolume.Sweep.checks8_rep12_10
#print axioms KnotVolume.Sweep.checks8_rep12_11
#print axioms KnotVolume.Sweep.checks8_rep13
#print axioms KnotVolume.Sweep.checks8_rep13_00
#print axioms KnotVolume.Sweep.checks8_rep13_01
#print axioms KnotVolume.Sweep.checks8_rep13_10
#print axioms KnotVolume.Sweep.checks8_rep13_11
#print axioms KnotVolume.Sweep.checks8_rep3
#print axioms KnotVolume.Sweep.checks8_rep41
#print axioms KnotVolume.Sweep.checks8_rep41_00
#print axioms KnotVolume.Sweep.checks8_rep41_01
#print axioms KnotVolume.Sweep.checks8_rep41_10
#print axioms KnotVolume.Sweep.checks8_rep41_11

-- KnotVolume.Sweep8Reps16 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep1
#print axioms KnotVolume.Sweep.checks8_rep24
#print axioms KnotVolume.Sweep.checks8_rep40
#print axioms KnotVolume.Sweep.checks8_rep40_00
#print axioms KnotVolume.Sweep.checks8_rep40_01
#print axioms KnotVolume.Sweep.checks8_rep40_10
#print axioms KnotVolume.Sweep.checks8_rep40_11
#print axioms KnotVolume.Sweep.checks8_rep50
#print axioms KnotVolume.Sweep.checks8_rep50_00
#print axioms KnotVolume.Sweep.checks8_rep50_01
#print axioms KnotVolume.Sweep.checks8_rep50_10
#print axioms KnotVolume.Sweep.checks8_rep50_11
#print axioms KnotVolume.Sweep.checks8_rep60
#print axioms KnotVolume.Sweep.checks8_rep60_00
#print axioms KnotVolume.Sweep.checks8_rep60_01
#print axioms KnotVolume.Sweep.checks8_rep60_10
#print axioms KnotVolume.Sweep.checks8_rep60_11

-- KnotVolume.Sweep8Reps17 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep0
#print axioms KnotVolume.Sweep.checks8_rep22
#print axioms KnotVolume.Sweep.checks8_rep38
#print axioms KnotVolume.Sweep.checks8_rep38_00
#print axioms KnotVolume.Sweep.checks8_rep38_01
#print axioms KnotVolume.Sweep.checks8_rep38_10
#print axioms KnotVolume.Sweep.checks8_rep38_11
#print axioms KnotVolume.Sweep.checks8_rep49
#print axioms KnotVolume.Sweep.checks8_rep49_00
#print axioms KnotVolume.Sweep.checks8_rep49_01
#print axioms KnotVolume.Sweep.checks8_rep49_10
#print axioms KnotVolume.Sweep.checks8_rep49_11
#print axioms KnotVolume.Sweep.checks8_rep59
#print axioms KnotVolume.Sweep.checks8_rep59_00
#print axioms KnotVolume.Sweep.checks8_rep59_01
#print axioms KnotVolume.Sweep.checks8_rep59_10
#print axioms KnotVolume.Sweep.checks8_rep59_11

-- KnotVolume.Sweep8Reps18 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep19
#print axioms KnotVolume.Sweep.checks8_rep37
#print axioms KnotVolume.Sweep.checks8_rep37_00
#print axioms KnotVolume.Sweep.checks8_rep37_01
#print axioms KnotVolume.Sweep.checks8_rep37_10
#print axioms KnotVolume.Sweep.checks8_rep37_11
#print axioms KnotVolume.Sweep.checks8_rep48
#print axioms KnotVolume.Sweep.checks8_rep48_00
#print axioms KnotVolume.Sweep.checks8_rep48_01
#print axioms KnotVolume.Sweep.checks8_rep48_10
#print axioms KnotVolume.Sweep.checks8_rep48_11
#print axioms KnotVolume.Sweep.checks8_rep58
#print axioms KnotVolume.Sweep.checks8_rep58_00
#print axioms KnotVolume.Sweep.checks8_rep58_01
#print axioms KnotVolume.Sweep.checks8_rep58_10
#print axioms KnotVolume.Sweep.checks8_rep58_11

-- KnotVolume.Sweep8Reps19 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep18
#print axioms KnotVolume.Sweep.checks8_rep36
#print axioms KnotVolume.Sweep.checks8_rep36_00
#print axioms KnotVolume.Sweep.checks8_rep36_01
#print axioms KnotVolume.Sweep.checks8_rep36_10
#print axioms KnotVolume.Sweep.checks8_rep36_11
#print axioms KnotVolume.Sweep.checks8_rep45
#print axioms KnotVolume.Sweep.checks8_rep45_00
#print axioms KnotVolume.Sweep.checks8_rep45_01
#print axioms KnotVolume.Sweep.checks8_rep45_10
#print axioms KnotVolume.Sweep.checks8_rep45_11
#print axioms KnotVolume.Sweep.checks8_rep54
#print axioms KnotVolume.Sweep.checks8_rep54_00
#print axioms KnotVolume.Sweep.checks8_rep54_01
#print axioms KnotVolume.Sweep.checks8_rep54_10
#print axioms KnotVolume.Sweep.checks8_rep54_11

-- KnotVolume.Sweep8Reps2 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep57
#print axioms KnotVolume.Sweep.checks8_rep57_0000
#print axioms KnotVolume.Sweep.checks8_rep57_0001
#print axioms KnotVolume.Sweep.checks8_rep57_0010
#print axioms KnotVolume.Sweep.checks8_rep57_0011
#print axioms KnotVolume.Sweep.checks8_rep57_0100
#print axioms KnotVolume.Sweep.checks8_rep57_0101
#print axioms KnotVolume.Sweep.checks8_rep57_0110
#print axioms KnotVolume.Sweep.checks8_rep57_0111
#print axioms KnotVolume.Sweep.checks8_rep57_1000
#print axioms KnotVolume.Sweep.checks8_rep57_1001
#print axioms KnotVolume.Sweep.checks8_rep57_1010
#print axioms KnotVolume.Sweep.checks8_rep57_1011
#print axioms KnotVolume.Sweep.checks8_rep57_1100
#print axioms KnotVolume.Sweep.checks8_rep57_1101
#print axioms KnotVolume.Sweep.checks8_rep57_1110
#print axioms KnotVolume.Sweep.checks8_rep57_1111

-- KnotVolume.Sweep8Reps3 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep30
#print axioms KnotVolume.Sweep.checks8_rep30_00
#print axioms KnotVolume.Sweep.checks8_rep30_01
#print axioms KnotVolume.Sweep.checks8_rep30_10
#print axioms KnotVolume.Sweep.checks8_rep30_11
#print axioms KnotVolume.Sweep.checks8_rep47
#print axioms KnotVolume.Sweep.checks8_rep53
#print axioms KnotVolume.Sweep.checks8_rep53_000
#print axioms KnotVolume.Sweep.checks8_rep53_001
#print axioms KnotVolume.Sweep.checks8_rep53_010
#print axioms KnotVolume.Sweep.checks8_rep53_011
#print axioms KnotVolume.Sweep.checks8_rep53_100
#print axioms KnotVolume.Sweep.checks8_rep53_101
#print axioms KnotVolume.Sweep.checks8_rep53_110
#print axioms KnotVolume.Sweep.checks8_rep53_111

-- KnotVolume.Sweep8Reps4 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep16
#print axioms KnotVolume.Sweep.checks8_rep29
#print axioms KnotVolume.Sweep.checks8_rep29_00
#print axioms KnotVolume.Sweep.checks8_rep29_01
#print axioms KnotVolume.Sweep.checks8_rep29_10
#print axioms KnotVolume.Sweep.checks8_rep29_11
#print axioms KnotVolume.Sweep.checks8_rep46
#print axioms KnotVolume.Sweep.checks8_rep46_000
#print axioms KnotVolume.Sweep.checks8_rep46_001
#print axioms KnotVolume.Sweep.checks8_rep46_010
#print axioms KnotVolume.Sweep.checks8_rep46_011
#print axioms KnotVolume.Sweep.checks8_rep46_100
#print axioms KnotVolume.Sweep.checks8_rep46_101
#print axioms KnotVolume.Sweep.checks8_rep46_110
#print axioms KnotVolume.Sweep.checks8_rep46_111

-- KnotVolume.Sweep8Reps5 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep27
#print axioms KnotVolume.Sweep.checks8_rep27_00
#print axioms KnotVolume.Sweep.checks8_rep27_01
#print axioms KnotVolume.Sweep.checks8_rep27_10
#print axioms KnotVolume.Sweep.checks8_rep27_11
#print axioms KnotVolume.Sweep.checks8_rep44
#print axioms KnotVolume.Sweep.checks8_rep44_000
#print axioms KnotVolume.Sweep.checks8_rep44_001
#print axioms KnotVolume.Sweep.checks8_rep44_010
#print axioms KnotVolume.Sweep.checks8_rep44_011
#print axioms KnotVolume.Sweep.checks8_rep44_100
#print axioms KnotVolume.Sweep.checks8_rep44_101
#print axioms KnotVolume.Sweep.checks8_rep44_110
#print axioms KnotVolume.Sweep.checks8_rep44_111
#print axioms KnotVolume.Sweep.checks8_rep9

-- KnotVolume.Sweep8Reps6 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep26
#print axioms KnotVolume.Sweep.checks8_rep26_00
#print axioms KnotVolume.Sweep.checks8_rep26_01
#print axioms KnotVolume.Sweep.checks8_rep26_10
#print axioms KnotVolume.Sweep.checks8_rep26_11
#print axioms KnotVolume.Sweep.checks8_rep43
#print axioms KnotVolume.Sweep.checks8_rep43_000
#print axioms KnotVolume.Sweep.checks8_rep43_001
#print axioms KnotVolume.Sweep.checks8_rep43_010
#print axioms KnotVolume.Sweep.checks8_rep43_011
#print axioms KnotVolume.Sweep.checks8_rep43_100
#print axioms KnotVolume.Sweep.checks8_rep43_101
#print axioms KnotVolume.Sweep.checks8_rep43_110
#print axioms KnotVolume.Sweep.checks8_rep43_111
#print axioms KnotVolume.Sweep.checks8_rep8

-- KnotVolume.Sweep8Reps7 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep25
#print axioms KnotVolume.Sweep.checks8_rep25_00
#print axioms KnotVolume.Sweep.checks8_rep25_01
#print axioms KnotVolume.Sweep.checks8_rep25_10
#print axioms KnotVolume.Sweep.checks8_rep25_11
#print axioms KnotVolume.Sweep.checks8_rep39
#print axioms KnotVolume.Sweep.checks8_rep39_000
#print axioms KnotVolume.Sweep.checks8_rep39_001
#print axioms KnotVolume.Sweep.checks8_rep39_010
#print axioms KnotVolume.Sweep.checks8_rep39_011
#print axioms KnotVolume.Sweep.checks8_rep39_100
#print axioms KnotVolume.Sweep.checks8_rep39_101
#print axioms KnotVolume.Sweep.checks8_rep39_110
#print axioms KnotVolume.Sweep.checks8_rep39_111
#print axioms KnotVolume.Sweep.checks8_rep7

-- KnotVolume.Sweep8Reps8 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep23
#print axioms KnotVolume.Sweep.checks8_rep23_00
#print axioms KnotVolume.Sweep.checks8_rep23_01
#print axioms KnotVolume.Sweep.checks8_rep23_10
#print axioms KnotVolume.Sweep.checks8_rep23_11
#print axioms KnotVolume.Sweep.checks8_rep34
#print axioms KnotVolume.Sweep.checks8_rep34_000
#print axioms KnotVolume.Sweep.checks8_rep34_001
#print axioms KnotVolume.Sweep.checks8_rep34_010
#print axioms KnotVolume.Sweep.checks8_rep34_011
#print axioms KnotVolume.Sweep.checks8_rep34_100
#print axioms KnotVolume.Sweep.checks8_rep34_101
#print axioms KnotVolume.Sweep.checks8_rep34_110
#print axioms KnotVolume.Sweep.checks8_rep34_111
#print axioms KnotVolume.Sweep.checks8_rep6

-- KnotVolume.Sweep8Reps9 (15 public theorems)
#print axioms KnotVolume.Sweep.checks8_rep20
#print axioms KnotVolume.Sweep.checks8_rep20_00
#print axioms KnotVolume.Sweep.checks8_rep20_01
#print axioms KnotVolume.Sweep.checks8_rep20_10
#print axioms KnotVolume.Sweep.checks8_rep20_11
#print axioms KnotVolume.Sweep.checks8_rep33
#print axioms KnotVolume.Sweep.checks8_rep33_000
#print axioms KnotVolume.Sweep.checks8_rep33_001
#print axioms KnotVolume.Sweep.checks8_rep33_010
#print axioms KnotVolume.Sweep.checks8_rep33_011
#print axioms KnotVolume.Sweep.checks8_rep33_100
#print axioms KnotVolume.Sweep.checks8_rep33_101
#print axioms KnotVolume.Sweep.checks8_rep33_110
#print axioms KnotVolume.Sweep.checks8_rep33_111
#print axioms KnotVolume.Sweep.checks8_rep4

-- KnotVolume.Sweep8Sigs0 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig0_00000
#print axioms KnotVolume.Sweep.checks8_sig0_00001
#print axioms KnotVolume.Sweep.checks8_sig0_00010
#print axioms KnotVolume.Sweep.checks8_sig0_00011
#print axioms KnotVolume.Sweep.checks8_sig0_00100
#print axioms KnotVolume.Sweep.checks8_sig0_00101
#print axioms KnotVolume.Sweep.checks8_sig0_00110
#print axioms KnotVolume.Sweep.checks8_sig0_00111
#print axioms KnotVolume.Sweep.checks8_sig0_01000
#print axioms KnotVolume.Sweep.checks8_sig0_01001
#print axioms KnotVolume.Sweep.checks8_sig0_01010
#print axioms KnotVolume.Sweep.checks8_sig0_01011
#print axioms KnotVolume.Sweep.checks8_sig0_01100
#print axioms KnotVolume.Sweep.checks8_sig0_01101
#print axioms KnotVolume.Sweep.checks8_sig0_01110
#print axioms KnotVolume.Sweep.checks8_sig0_01111
#print axioms KnotVolume.Sweep.checks8_sig0_top

-- KnotVolume.Sweep8Sigs1 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig0_10000
#print axioms KnotVolume.Sweep.checks8_sig0_10001
#print axioms KnotVolume.Sweep.checks8_sig0_10010
#print axioms KnotVolume.Sweep.checks8_sig0_10011
#print axioms KnotVolume.Sweep.checks8_sig0_10100
#print axioms KnotVolume.Sweep.checks8_sig0_10101
#print axioms KnotVolume.Sweep.checks8_sig0_10110
#print axioms KnotVolume.Sweep.checks8_sig0_10111
#print axioms KnotVolume.Sweep.checks8_sig0_11000
#print axioms KnotVolume.Sweep.checks8_sig0_11001
#print axioms KnotVolume.Sweep.checks8_sig0_11010
#print axioms KnotVolume.Sweep.checks8_sig0_11011
#print axioms KnotVolume.Sweep.checks8_sig0_11100
#print axioms KnotVolume.Sweep.checks8_sig0_11101
#print axioms KnotVolume.Sweep.checks8_sig0_11110
#print axioms KnotVolume.Sweep.checks8_sig0_11111

-- KnotVolume.Sweep8Sigs10 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig5_00000
#print axioms KnotVolume.Sweep.checks8_sig5_00001
#print axioms KnotVolume.Sweep.checks8_sig5_00010
#print axioms KnotVolume.Sweep.checks8_sig5_00011
#print axioms KnotVolume.Sweep.checks8_sig5_00100
#print axioms KnotVolume.Sweep.checks8_sig5_00101
#print axioms KnotVolume.Sweep.checks8_sig5_00110
#print axioms KnotVolume.Sweep.checks8_sig5_00111
#print axioms KnotVolume.Sweep.checks8_sig5_01000
#print axioms KnotVolume.Sweep.checks8_sig5_01001
#print axioms KnotVolume.Sweep.checks8_sig5_01010
#print axioms KnotVolume.Sweep.checks8_sig5_01011
#print axioms KnotVolume.Sweep.checks8_sig5_01100
#print axioms KnotVolume.Sweep.checks8_sig5_01101
#print axioms KnotVolume.Sweep.checks8_sig5_01110
#print axioms KnotVolume.Sweep.checks8_sig5_01111
#print axioms KnotVolume.Sweep.checks8_sig5_top

-- KnotVolume.Sweep8Sigs11 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig5_10000
#print axioms KnotVolume.Sweep.checks8_sig5_10001
#print axioms KnotVolume.Sweep.checks8_sig5_10010
#print axioms KnotVolume.Sweep.checks8_sig5_10011
#print axioms KnotVolume.Sweep.checks8_sig5_10100
#print axioms KnotVolume.Sweep.checks8_sig5_10101
#print axioms KnotVolume.Sweep.checks8_sig5_10110
#print axioms KnotVolume.Sweep.checks8_sig5_10111
#print axioms KnotVolume.Sweep.checks8_sig5_11000
#print axioms KnotVolume.Sweep.checks8_sig5_11001
#print axioms KnotVolume.Sweep.checks8_sig5_11010
#print axioms KnotVolume.Sweep.checks8_sig5_11011
#print axioms KnotVolume.Sweep.checks8_sig5_11100
#print axioms KnotVolume.Sweep.checks8_sig5_11101
#print axioms KnotVolume.Sweep.checks8_sig5_11110
#print axioms KnotVolume.Sweep.checks8_sig5_11111

-- KnotVolume.Sweep8Sigs12 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig6_00000
#print axioms KnotVolume.Sweep.checks8_sig6_00001
#print axioms KnotVolume.Sweep.checks8_sig6_00010
#print axioms KnotVolume.Sweep.checks8_sig6_00011
#print axioms KnotVolume.Sweep.checks8_sig6_00100
#print axioms KnotVolume.Sweep.checks8_sig6_00101
#print axioms KnotVolume.Sweep.checks8_sig6_00110
#print axioms KnotVolume.Sweep.checks8_sig6_00111
#print axioms KnotVolume.Sweep.checks8_sig6_01000
#print axioms KnotVolume.Sweep.checks8_sig6_01001
#print axioms KnotVolume.Sweep.checks8_sig6_01010
#print axioms KnotVolume.Sweep.checks8_sig6_01011
#print axioms KnotVolume.Sweep.checks8_sig6_01100
#print axioms KnotVolume.Sweep.checks8_sig6_01101
#print axioms KnotVolume.Sweep.checks8_sig6_01110
#print axioms KnotVolume.Sweep.checks8_sig6_01111
#print axioms KnotVolume.Sweep.checks8_sig6_top

-- KnotVolume.Sweep8Sigs13 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig6_10000
#print axioms KnotVolume.Sweep.checks8_sig6_10001
#print axioms KnotVolume.Sweep.checks8_sig6_10010
#print axioms KnotVolume.Sweep.checks8_sig6_10011
#print axioms KnotVolume.Sweep.checks8_sig6_10100
#print axioms KnotVolume.Sweep.checks8_sig6_10101
#print axioms KnotVolume.Sweep.checks8_sig6_10110
#print axioms KnotVolume.Sweep.checks8_sig6_10111
#print axioms KnotVolume.Sweep.checks8_sig6_11000
#print axioms KnotVolume.Sweep.checks8_sig6_11001
#print axioms KnotVolume.Sweep.checks8_sig6_11010
#print axioms KnotVolume.Sweep.checks8_sig6_11011
#print axioms KnotVolume.Sweep.checks8_sig6_11100
#print axioms KnotVolume.Sweep.checks8_sig6_11101
#print axioms KnotVolume.Sweep.checks8_sig6_11110
#print axioms KnotVolume.Sweep.checks8_sig6_11111

-- KnotVolume.Sweep8Sigs14 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig7_00000
#print axioms KnotVolume.Sweep.checks8_sig7_00001
#print axioms KnotVolume.Sweep.checks8_sig7_00010
#print axioms KnotVolume.Sweep.checks8_sig7_00011
#print axioms KnotVolume.Sweep.checks8_sig7_00100
#print axioms KnotVolume.Sweep.checks8_sig7_00101
#print axioms KnotVolume.Sweep.checks8_sig7_00110
#print axioms KnotVolume.Sweep.checks8_sig7_00111
#print axioms KnotVolume.Sweep.checks8_sig7_01000
#print axioms KnotVolume.Sweep.checks8_sig7_01001
#print axioms KnotVolume.Sweep.checks8_sig7_01010
#print axioms KnotVolume.Sweep.checks8_sig7_01011
#print axioms KnotVolume.Sweep.checks8_sig7_01100
#print axioms KnotVolume.Sweep.checks8_sig7_01101
#print axioms KnotVolume.Sweep.checks8_sig7_01110
#print axioms KnotVolume.Sweep.checks8_sig7_01111
#print axioms KnotVolume.Sweep.checks8_sig7_top

-- KnotVolume.Sweep8Sigs15 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig7_10000
#print axioms KnotVolume.Sweep.checks8_sig7_10001
#print axioms KnotVolume.Sweep.checks8_sig7_10010
#print axioms KnotVolume.Sweep.checks8_sig7_10011
#print axioms KnotVolume.Sweep.checks8_sig7_10100
#print axioms KnotVolume.Sweep.checks8_sig7_10101
#print axioms KnotVolume.Sweep.checks8_sig7_10110
#print axioms KnotVolume.Sweep.checks8_sig7_10111
#print axioms KnotVolume.Sweep.checks8_sig7_11000
#print axioms KnotVolume.Sweep.checks8_sig7_11001
#print axioms KnotVolume.Sweep.checks8_sig7_11010
#print axioms KnotVolume.Sweep.checks8_sig7_11011
#print axioms KnotVolume.Sweep.checks8_sig7_11100
#print axioms KnotVolume.Sweep.checks8_sig7_11101
#print axioms KnotVolume.Sweep.checks8_sig7_11110
#print axioms KnotVolume.Sweep.checks8_sig7_11111

-- KnotVolume.Sweep8Sigs2 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig1_00000
#print axioms KnotVolume.Sweep.checks8_sig1_00001
#print axioms KnotVolume.Sweep.checks8_sig1_00010
#print axioms KnotVolume.Sweep.checks8_sig1_00011
#print axioms KnotVolume.Sweep.checks8_sig1_00100
#print axioms KnotVolume.Sweep.checks8_sig1_00101
#print axioms KnotVolume.Sweep.checks8_sig1_00110
#print axioms KnotVolume.Sweep.checks8_sig1_00111
#print axioms KnotVolume.Sweep.checks8_sig1_01000
#print axioms KnotVolume.Sweep.checks8_sig1_01001
#print axioms KnotVolume.Sweep.checks8_sig1_01010
#print axioms KnotVolume.Sweep.checks8_sig1_01011
#print axioms KnotVolume.Sweep.checks8_sig1_01100
#print axioms KnotVolume.Sweep.checks8_sig1_01101
#print axioms KnotVolume.Sweep.checks8_sig1_01110
#print axioms KnotVolume.Sweep.checks8_sig1_01111
#print axioms KnotVolume.Sweep.checks8_sig1_top

-- KnotVolume.Sweep8Sigs3 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig1_10000
#print axioms KnotVolume.Sweep.checks8_sig1_10001
#print axioms KnotVolume.Sweep.checks8_sig1_10010
#print axioms KnotVolume.Sweep.checks8_sig1_10011
#print axioms KnotVolume.Sweep.checks8_sig1_10100
#print axioms KnotVolume.Sweep.checks8_sig1_10101
#print axioms KnotVolume.Sweep.checks8_sig1_10110
#print axioms KnotVolume.Sweep.checks8_sig1_10111
#print axioms KnotVolume.Sweep.checks8_sig1_11000
#print axioms KnotVolume.Sweep.checks8_sig1_11001
#print axioms KnotVolume.Sweep.checks8_sig1_11010
#print axioms KnotVolume.Sweep.checks8_sig1_11011
#print axioms KnotVolume.Sweep.checks8_sig1_11100
#print axioms KnotVolume.Sweep.checks8_sig1_11101
#print axioms KnotVolume.Sweep.checks8_sig1_11110
#print axioms KnotVolume.Sweep.checks8_sig1_11111

-- KnotVolume.Sweep8Sigs4 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig2_00000
#print axioms KnotVolume.Sweep.checks8_sig2_00001
#print axioms KnotVolume.Sweep.checks8_sig2_00010
#print axioms KnotVolume.Sweep.checks8_sig2_00011
#print axioms KnotVolume.Sweep.checks8_sig2_00100
#print axioms KnotVolume.Sweep.checks8_sig2_00101
#print axioms KnotVolume.Sweep.checks8_sig2_00110
#print axioms KnotVolume.Sweep.checks8_sig2_00111
#print axioms KnotVolume.Sweep.checks8_sig2_01000
#print axioms KnotVolume.Sweep.checks8_sig2_01001
#print axioms KnotVolume.Sweep.checks8_sig2_01010
#print axioms KnotVolume.Sweep.checks8_sig2_01011
#print axioms KnotVolume.Sweep.checks8_sig2_01100
#print axioms KnotVolume.Sweep.checks8_sig2_01101
#print axioms KnotVolume.Sweep.checks8_sig2_01110
#print axioms KnotVolume.Sweep.checks8_sig2_01111
#print axioms KnotVolume.Sweep.checks8_sig2_top

-- KnotVolume.Sweep8Sigs5 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig2_10000
#print axioms KnotVolume.Sweep.checks8_sig2_10001
#print axioms KnotVolume.Sweep.checks8_sig2_10010
#print axioms KnotVolume.Sweep.checks8_sig2_10011
#print axioms KnotVolume.Sweep.checks8_sig2_10100
#print axioms KnotVolume.Sweep.checks8_sig2_10101
#print axioms KnotVolume.Sweep.checks8_sig2_10110
#print axioms KnotVolume.Sweep.checks8_sig2_10111
#print axioms KnotVolume.Sweep.checks8_sig2_11000
#print axioms KnotVolume.Sweep.checks8_sig2_11001
#print axioms KnotVolume.Sweep.checks8_sig2_11010
#print axioms KnotVolume.Sweep.checks8_sig2_11011
#print axioms KnotVolume.Sweep.checks8_sig2_11100
#print axioms KnotVolume.Sweep.checks8_sig2_11101
#print axioms KnotVolume.Sweep.checks8_sig2_11110
#print axioms KnotVolume.Sweep.checks8_sig2_11111

-- KnotVolume.Sweep8Sigs6 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig3_00000
#print axioms KnotVolume.Sweep.checks8_sig3_00001
#print axioms KnotVolume.Sweep.checks8_sig3_00010
#print axioms KnotVolume.Sweep.checks8_sig3_00011
#print axioms KnotVolume.Sweep.checks8_sig3_00100
#print axioms KnotVolume.Sweep.checks8_sig3_00101
#print axioms KnotVolume.Sweep.checks8_sig3_00110
#print axioms KnotVolume.Sweep.checks8_sig3_00111
#print axioms KnotVolume.Sweep.checks8_sig3_01000
#print axioms KnotVolume.Sweep.checks8_sig3_01001
#print axioms KnotVolume.Sweep.checks8_sig3_01010
#print axioms KnotVolume.Sweep.checks8_sig3_01011
#print axioms KnotVolume.Sweep.checks8_sig3_01100
#print axioms KnotVolume.Sweep.checks8_sig3_01101
#print axioms KnotVolume.Sweep.checks8_sig3_01110
#print axioms KnotVolume.Sweep.checks8_sig3_01111
#print axioms KnotVolume.Sweep.checks8_sig3_top

-- KnotVolume.Sweep8Sigs7 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig3_10000
#print axioms KnotVolume.Sweep.checks8_sig3_10001
#print axioms KnotVolume.Sweep.checks8_sig3_10010
#print axioms KnotVolume.Sweep.checks8_sig3_10011
#print axioms KnotVolume.Sweep.checks8_sig3_10100
#print axioms KnotVolume.Sweep.checks8_sig3_10101
#print axioms KnotVolume.Sweep.checks8_sig3_10110
#print axioms KnotVolume.Sweep.checks8_sig3_10111
#print axioms KnotVolume.Sweep.checks8_sig3_11000
#print axioms KnotVolume.Sweep.checks8_sig3_11001
#print axioms KnotVolume.Sweep.checks8_sig3_11010
#print axioms KnotVolume.Sweep.checks8_sig3_11011
#print axioms KnotVolume.Sweep.checks8_sig3_11100
#print axioms KnotVolume.Sweep.checks8_sig3_11101
#print axioms KnotVolume.Sweep.checks8_sig3_11110
#print axioms KnotVolume.Sweep.checks8_sig3_11111

-- KnotVolume.Sweep8Sigs8 (17 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig4_00000
#print axioms KnotVolume.Sweep.checks8_sig4_00001
#print axioms KnotVolume.Sweep.checks8_sig4_00010
#print axioms KnotVolume.Sweep.checks8_sig4_00011
#print axioms KnotVolume.Sweep.checks8_sig4_00100
#print axioms KnotVolume.Sweep.checks8_sig4_00101
#print axioms KnotVolume.Sweep.checks8_sig4_00110
#print axioms KnotVolume.Sweep.checks8_sig4_00111
#print axioms KnotVolume.Sweep.checks8_sig4_01000
#print axioms KnotVolume.Sweep.checks8_sig4_01001
#print axioms KnotVolume.Sweep.checks8_sig4_01010
#print axioms KnotVolume.Sweep.checks8_sig4_01011
#print axioms KnotVolume.Sweep.checks8_sig4_01100
#print axioms KnotVolume.Sweep.checks8_sig4_01101
#print axioms KnotVolume.Sweep.checks8_sig4_01110
#print axioms KnotVolume.Sweep.checks8_sig4_01111
#print axioms KnotVolume.Sweep.checks8_sig4_top

-- KnotVolume.Sweep8Sigs9 (16 public theorems)
#print axioms KnotVolume.Sweep.checks8_sig4_10000
#print axioms KnotVolume.Sweep.checks8_sig4_10001
#print axioms KnotVolume.Sweep.checks8_sig4_10010
#print axioms KnotVolume.Sweep.checks8_sig4_10011
#print axioms KnotVolume.Sweep.checks8_sig4_10100
#print axioms KnotVolume.Sweep.checks8_sig4_10101
#print axioms KnotVolume.Sweep.checks8_sig4_10110
#print axioms KnotVolume.Sweep.checks8_sig4_10111
#print axioms KnotVolume.Sweep.checks8_sig4_11000
#print axioms KnotVolume.Sweep.checks8_sig4_11001
#print axioms KnotVolume.Sweep.checks8_sig4_11010
#print axioms KnotVolume.Sweep.checks8_sig4_11011
#print axioms KnotVolume.Sweep.checks8_sig4_11100
#print axioms KnotVolume.Sweep.checks8_sig4_11101
#print axioms KnotVolume.Sweep.checks8_sig4_11110
#print axioms KnotVolume.Sweep.checks8_sig4_11111

-- KnotVolume Tutte unconditional census & headline theorems (147 public theorems)
#print axioms KnotVolume.Sweep.castDart_injective
#print axioms KnotVolume.Sweep.castDart_ne_lastDart0
#print axioms KnotVolume.Sweep.castDart_ne_lastDart1
#print axioms KnotVolume.Sweep.castDart_oppositeDart
#print axioms KnotVolume.Sweep.checkIsoPair_sound
#print axioms KnotVolume.Sweep.checkParentRow_sound
#print axioms KnotVolume.Sweep.checkStep_of_slices
#print axioms KnotVolume.Sweep.dartCode_castDart
#print axioms KnotVolume.Sweep.dartCode_dartOfCode_lt
#print axioms KnotVolume.Sweep.dartCode_lastDart0
#print axioms KnotVolume.Sweep.dartCode_lastDart1
#print axioms KnotVolume.Sweep.dartCode_lt
#print axioms KnotVolume.Sweep.dartCode_oppositeDart
#print axioms KnotVolume.Sweep.dartOfCode_xor_one
#print axioms KnotVolume.Sweep.dart_succ_cases
#print axioms KnotVolume.Sweep.isRootedIsoB_sound
#print axioms KnotVolume.Sweep.lastDart0_ne_lastDart1
#print axioms KnotVolume.Sweep.liftPerm_castDart
#print axioms KnotVolume.Sweep.liftPerm_lastDart0
#print axioms KnotVolume.Sweep.liftPerm_lastDart1
#print axioms KnotVolume.Sweep.mem_tableFaceRestAux_of_iter
#print axioms KnotVolume.Sweep.mem_tableFaceRest_of_iter
#print axioms KnotVolume.Sweep.tableDual_getD
#print axioms KnotVolume.Sweep.tableRepresents_permOfTable
#print axioms KnotVolume.Sweep.tableRepresents_tableClassOp
#print axioms KnotVolume.Sweep.tableRepresents_tableDual
#print axioms KnotVolume.Sweep.tableRepresents_tableInsEdge
#print axioms KnotVolume.Sweep.tableRepresents_tableInv
#print axioms KnotVolume.Sweep.tableRepresents_tableOfPerm
#print axioms KnotVolume.Sweep.tableValid_getD_lt
#print axioms KnotVolume.Sweep.tableValid_len
#print axioms KnotVolume.Sweep.tableValid_ok
#print axioms KnotVolume.Sweep.two_mul_add_one_xor_one
#print axioms KnotVolume.Sweep.two_mul_xor_one
#print axioms KnotVolume.Sweep.xor_one_lt
#print axioms KnotVolume.Tutte.allDarts_nodup
#print axioms KnotVolume.Tutte.base2_complete
#print axioms KnotVolume.Tutte.census7TablesPerm_rep
#print axioms KnotVolume.Tutte.census7_bounds
#print axioms KnotVolume.Tutte.census7_surjective
#print axioms KnotVolume.Tutte.census8TablesPerm_rep
#print axioms KnotVolume.Tutte.census8_bounds
#print axioms KnotVolume.Tutte.census8_surjective
#print axioms KnotVolume.Tutte.checkStep23_ok
#print axioms KnotVolume.Tutte.checkStep34_ok
#print axioms KnotVolume.Tutte.checkStep45_ok
#print axioms KnotVolume.Tutte.checkStep56_ok
#print axioms KnotVolume.Tutte.checkStep67_ok
#print axioms KnotVolume.Tutte.checkStep78_ok
#print axioms KnotVolume.Tutte.checkStep78_slice0
#print axioms KnotVolume.Tutte.checkStep78_slice1
#print axioms KnotVolume.Tutte.checkStep78_slice2
#print axioms KnotVolume.Tutte.checkStep78_slice3
#print axioms KnotVolume.Tutte.connectsVertices_iff
#print axioms KnotVolume.Tutte.cycleCount_congr_equiv
#print axioms KnotVolume.Tutte.cycleCount_conj
#print axioms KnotVolume.Tutte.cycleCount_eq_inducePerm_add_fixed
#print axioms KnotVolume.Tutte.cycleCount_inducePerm
#print axioms KnotVolume.Tutte.cycleCount_inv
#print axioms KnotVolume.Tutte.cycleCount_mul_comm
#print axioms KnotVolume.Tutte.cycleCount_mul_prodEdgeSwaps_le
#print axioms KnotVolume.Tutte.cycleCount_mul_swap_le
#print axioms KnotVolume.Tutte.cycleCount_mul_swap_of_not_sameOrb
#print axioms KnotVolume.Tutte.cycleCount_mul_swap_of_sameOrb
#print axioms KnotVolume.Tutte.cycleCount_pos
#print axioms KnotVolume.Tutte.dart_to_vertex_path
#print axioms KnotVolume.Tutte.delEdgePerm_connected
#print axioms KnotVolume.Tutte.delEdgePerm_counts
#print axioms KnotVolume.Tutte.delEdgePerm_face_eq
#print axioms KnotVolume.Tutte.delLast_basic
#print axioms KnotVolume.Tutte.delLast_eq_delEdgePerm
#print axioms KnotVolume.Tutte.del_or_dual_del_planarNonsep
#print axioms KnotVolume.Tutte.dualPerm_preserves_planarNonsep
#print axioms KnotVolume.Tutte.euler_le_of_connected
#print axioms KnotVolume.Tutte.euler_le_subMapConnected
#print axioms KnotVolume.Tutte.exists_period_pos
#print axioms KnotVolume.Tutte.firstReturn_mem
#print axioms KnotVolume.Tutte.firstReturn_min
#print axioms KnotVolume.Tutte.firstReturn_pos
#print axioms KnotVolume.Tutte.hasNoCutVertex_dualPerm
#print axioms KnotVolume.Tutte.hasNoCutVertex_iff
#print axioms KnotVolume.Tutte.inducePerm_apply_val
#print axioms KnotVolume.Tutte.inducePerm_eq_of_mem
#print axioms KnotVolume.Tutte.isDartConnected_dualPerm
#print axioms KnotVolume.Tutte.isDartConnected_iff
#print axioms KnotVolume.Tutte.isLoopless_dualPerm
#print axioms KnotVolume.Tutte.isLoopless_iff
#print axioms KnotVolume.Tutte.iterN_eq_iterate
#print axioms KnotVolume.Tutte.level2_complete
#print axioms KnotVolume.Tutte.level3_complete
#print axioms KnotVolume.Tutte.level4_complete
#print axioms KnotVolume.Tutte.level5_complete
#print axioms KnotVolume.Tutte.level6_complete
#print axioms KnotVolume.Tutte.level7_complete
#print axioms KnotVolume.Tutte.level8_complete
#print axioms KnotVolume.Tutte.levelPerm_rep
#print axioms KnotVolume.Tutte.level_complete_step
#print axioms KnotVolume.Tutte.mem_vertexIds_iff
#print axioms KnotVolume.Tutte.not_sameOrb_mul_swap_of_sameOrb
#print axioms KnotVolume.Tutte.numFaces_dualPerm
#print axioms KnotVolume.Tutte.numFaces_eq_cycleCount
#print axioms KnotVolume.Tutte.numVertices_dualPerm
#print axioms KnotVolume.Tutte.numVertices_eq_cycleCount
#print axioms KnotVolume.Tutte.orbitLabel_eq_iff_sameOrb
#print axioms KnotVolume.Tutte.orbitLabel_eq_self_exists
#print axioms KnotVolume.Tutte.planarNonsep_conj
#print axioms KnotVolume.Tutte.planarNonsep_ne_self
#print axioms KnotVolume.Tutte.planarNonsep_of_parts
#print axioms KnotVolume.Tutte.planarNonsep_parts
#print axioms KnotVolume.Tutte.prodEdgeSwaps_empty
#print axioms KnotVolume.Tutte.prodEdgeSwaps_erase
#print axioms KnotVolume.Tutte.prodEdgeSwaps_univ
#print axioms KnotVolume.Tutte.relabel_root_to_lastDart0
#print axioms KnotVolume.Tutte.rep7Tables_valid
#print axioms KnotVolume.Tutte.rep8Tables_valid
#print axioms KnotVolume.Tutte.rootedIso_dualPerm
#print axioms KnotVolume.Tutte.rootedIso_facePerm_sameOrb
#print axioms KnotVolume.Tutte.rootedIso_insEdgePerm
#print axioms KnotVolume.Tutte.rootedPNSCount_eight
#print axioms KnotVolume.Tutte.rootedPNSCount_seven
#print axioms KnotVolume.Tutte.sameOrb_apply_right
#print axioms KnotVolume.Tutte.sameOrb_delLast_iff
#print axioms KnotVolume.Tutte.sameOrb_inducePerm_iff
#print axioms KnotVolume.Tutte.sameOrb_inv_iff
#print axioms KnotVolume.Tutte.sameOrb_inv_right
#print axioms KnotVolume.Tutte.sameOrb_iterate
#print axioms KnotVolume.Tutte.sameOrb_mul_swap_of_not_sameOrb
#print axioms KnotVolume.Tutte.sameOrb_refl
#print axioms KnotVolume.Tutte.sameOrb_symm
#print axioms KnotVolume.Tutte.sameOrb_trans
#print axioms KnotVolume.Tutte.tableRepresents_rep7
#print axioms KnotVolume.Tutte.tableRepresents_rep8
#print axioms KnotVolume.Tutte.tutteMaps2_ok
#print axioms KnotVolume.Tutte.tutteMaps3_ok
#print axioms KnotVolume.Tutte.tutteMaps4_ok
#print axioms KnotVolume.Tutte.tutteMaps5_ok
#print axioms KnotVolume.Tutte.tutteMaps6_ok
#print axioms KnotVolume.Tutte.vertexAdj_symm
#print axioms KnotVolume.Tutte.vertexOf_mem_vertexIds
#print axioms KnotVolume.Tutte.vertexReach_symm
#print axioms KnotVolume.Tutte.vertex_to_dart_path
#print axioms KnotVolume.paper_thm2_tj8_unconditional_census
#print axioms KnotVolume.prop_t7_reduction_unconditional
#print axioms KnotVolume.prop_t8_first_stage_unconditional
#print axioms KnotVolume.thm_tj7_unconditional_census
#print axioms KnotVolume.tutteCountEight
#print axioms KnotVolume.tutteCountSeven

-- KnotVolume.T8Core, T8Trees, T8Keys0..7, T8Parts0..35, T8Sound, T8Terminal (83 public theorems)
#print axioms KnotVolume.Sweep.bit_bitsOf8
#print axioms KnotVolume.Sweep.bitsOf8_eq_of_boolMask
#print axioms KnotVolume.Sweep.bitsOf8_length
#print axioms KnotVolume.Sweep.boolMask_bitsOf8
#print axioms KnotVolume.Sweep.closeCover_sound
#print axioms KnotVolume.Sweep.countOddKeys_eq_filter_length
#print axioms KnotVolume.Sweep.decideBoundFast_sound
#print axioms KnotVolume.Sweep.getBoolTree_build
#print axioms KnotVolume.Sweep.keyOddTau_iff
#print axioms KnotVolume.Sweep.keyRowValid_sound
#print axioms KnotVolume.Sweep.keyTree_mem
#print axioms KnotVolume.Sweep.keysValid_sound
#print axioms KnotVolume.Sweep.list_all_drop_of_take
#print axioms KnotVolume.Sweep.list_ofFn_rowFun
#print axioms KnotVolume.Sweep.ofGaps_length
#print axioms KnotVolume.Sweep.partAllSet_card
#print axioms KnotVolume.Sweep.partAllSet_witness
#print axioms KnotVolume.Sweep.partKnotSet_card
#print axioms KnotVolume.Sweep.partKnotSet_subset
#print axioms KnotVolume.Sweep.partRawOK_of_chunks
#print axioms KnotVolume.Sweep.partRawOK_sound
#print axioms KnotVolume.Sweep.placeCover_sound
#print axioms KnotVolume.Sweep.rowKey_rowOfKey
#print axioms KnotVolume.Sweep.rowOfKey_add_pow64
#print axioms KnotVolume.Sweep.rowOfKey_getD
#print axioms KnotVolume.Sweep.rowOfKey_getElem
#print axioms KnotVolume.Sweep.rowOfKey_injOn
#print axioms KnotVolume.Sweep.rowOfKey_length
#print axioms KnotVolume.Sweep.rowOfKey_rowKey
#print axioms KnotVolume.Sweep.rowsCont_length_le
#print axioms KnotVolume.Sweep.runCloseChunks_append
#print axioms KnotVolume.Sweep.runPlaceChunks_append
#print axioms KnotVolume.Sweep.t8_shard_0_ok
#print axioms KnotVolume.Sweep.t8_shard_1_ok
#print axioms KnotVolume.Sweep.t8_shard_2_ok
#print axioms KnotVolume.Sweep.t8_shard_3_ok
#print axioms KnotVolume.Sweep.t8_shard_4_ok
#print axioms KnotVolume.Sweep.t8_shard_5_ok
#print axioms KnotVolume.Sweep.t8_shard_6_ok
#print axioms KnotVolume.Sweep.t8_shard_7_ok
#print axioms KnotVolume.Sweep.t8_shard_8_ok
#print axioms KnotVolume.Sweep.t8_shard_9_ok
#print axioms KnotVolume.Sweep.t8_shard_10_ok
#print axioms KnotVolume.Sweep.t8_shard_11_ok
#print axioms KnotVolume.Sweep.t8_shard_12_ok
#print axioms KnotVolume.Sweep.t8_shard_13_ok
#print axioms KnotVolume.Sweep.t8_shard_14_ok
#print axioms KnotVolume.Sweep.t8_shard_15_ok
#print axioms KnotVolume.Sweep.t8_shard_16_ok
#print axioms KnotVolume.Sweep.t8_shard_17_ok
#print axioms KnotVolume.Sweep.t8_shard_18_ok
#print axioms KnotVolume.Sweep.t8_shard_19_ok
#print axioms KnotVolume.Sweep.t8_shard_20_ok
#print axioms KnotVolume.Sweep.t8_shard_21_ok
#print axioms KnotVolume.Sweep.t8_shard_22_ok
#print axioms KnotVolume.Sweep.t8_shard_23_ok
#print axioms KnotVolume.Sweep.t8_shard_24_ok
#print axioms KnotVolume.Sweep.t8_shard_25_ok
#print axioms KnotVolume.Sweep.t8_shard_26_ok
#print axioms KnotVolume.Sweep.t8_shard_27_ok
#print axioms KnotVolume.Sweep.t8_shard_28_ok
#print axioms KnotVolume.Sweep.t8_shard_29_ok
#print axioms KnotVolume.Sweep.t8_shard_30_ok
#print axioms KnotVolume.Sweep.t8_shard_31_ok
#print axioms KnotVolume.Sweep.t8_shard_32_ok
#print axioms KnotVolume.Sweep.t8_shard_33_ok
#print axioms KnotVolume.Sweep.t8_shard_34_ok
#print axioms KnotVolume.Sweep.t8_shard_35_ok
#print axioms KnotVolume.Sweep.t8_terminal_of_entries
#print axioms KnotVolume.Sweep.t8_trees_ok
#print axioms KnotVolume.Sweep.t8keys_shard0_ok
#print axioms KnotVolume.Sweep.t8keys_shard1_ok
#print axioms KnotVolume.Sweep.t8keys_shard2_ok
#print axioms KnotVolume.Sweep.t8keys_shard3_ok
#print axioms KnotVolume.Sweep.t8keys_shard4_ok
#print axioms KnotVolume.Sweep.t8keys_shard5_ok
#print axioms KnotVolume.Sweep.t8keys_shard6_ok
#print axioms KnotVolume.Sweep.t8keys_shard7_ok
#print axioms KnotVolume.Sweep.takeKeyTree_mem
#print axioms KnotVolume.Sweep.tauFast_eq_tauL
#print axioms KnotVolume.Sweep.tauFast_eq_tauL_row
#print axioms KnotVolume.Sweep.tauFast_mod2
#print axioms KnotVolume.prop_t8_terminal_reduction

-- KnotVolume.Theorem2Composed (1 public theorem)
#print axioms KnotVolume.paper_thm2_tj8_composed
