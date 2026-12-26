/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Ordered `#print axioms` audit for the 78 selected declarations in software edition 1.1.0.
Every theorem must stay strictly within `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

import CampaignV60

-- Module 1: RatLog
#print axioms CampaignV60.QRat.mkRed_eqv
#print axioms CampaignV60.QRat.le_iff_scaleInt
#print axioms CampaignV60.QRat.geom_tail_nat_bound

-- Module 2: RankinTier456Sweep (31 brand-new Rankin records + Tao 4c)
#print axioms CampaignV60.RankinTier456Sweep.tao_4c_v60_new_world_record_bracket
#print axioms CampaignV60.RankinTier456Sweep.k8_symmetric_quadratic_lift_v60_world_record
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k14_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k15_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k16_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k17_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k18_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k19_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k20_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d4_m3_k21_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.d8_mixed_k27_all12_certified
#print axioms CampaignV60.RankinTier456Sweep.tier5_octic_k27_v60_certified
#print axioms CampaignV60.RankinTier456Sweep.tier45_nine_new_world_records_v60
#print axioms CampaignV60.RankinTier456Sweep.tier6_s2_and_s5_density_beats_lewis
#print axioms CampaignV60.RankinTier456Sweep.tier6_records_k44_to_54_v60
#print axioms CampaignV60.RankinTier456Sweep.tier6_records_k55_to_64_v60

-- Module 3: QuantitativeRothAllPrime (Unconditional All-Odd-Prime Meshulam-Roth over ℤ)
#print axioms CampaignV60.QuantitativeRothAllPrime.trilinear_3ap_bound_over_Int
#print axioms CampaignV60.QuantitativeRothAllPrime.hyperplane_density_increment_all_odd_p
#print axioms CampaignV60.QuantitativeRothAllPrime.all_odd_prime_meshulam_roth_bound
#print axioms CampaignV60.QuantitativeRothAllPrime.m01_conditional_columns_barrier_exact

-- Module 4: U3InverseF2 (Unconditional Quantitative U³(𝔽₂ⁿ) & Quadratic Phase Engine)
#print axioms CampaignV60.U3InverseF2.walsh_orthogonality
#print axioms CampaignV60.U3InverseF2.parseval_f2
#print axioms CampaignV60.U3InverseF2.walsh_fourth_eq_U2
#print axioms CampaignV60.U3InverseF2.U3_eq_sum_walsh_fourth
#print axioms CampaignV60.U3InverseF2.u3_deriv_walsh_peak
#print axioms CampaignV60.U3InverseF2.quadPolar_eq_bilin
#print axioms CampaignV60.U3InverseF2.quadPhase_deriv_identity
#print axioms CampaignV60.U3InverseF2.quadPhase_correlation_identity
#print axioms CampaignV60.U3InverseF2.bent_f2_2_exact_u2_u3_separation

-- Module 5: Corners2DAndChangF2 (Unconditional 2D Corners Box-Norm & Chang-Bogolyubov Engine)
#print axioms CampaignV60.Corners2DAndChangF2.cauchy_schwarz_sumFin
#print axioms CampaignV60.Corners2DAndChangF2.corners2D_box_norm_bound
#print axioms CampaignV60.Corners2DAndChangF2.chang_parseval_spectrum_bound
#print axioms CampaignV60.Corners2DAndChangF2.rep4A_walsh_identity
#print axioms CampaignV60.Corners2DAndChangF2.bogolyubov_4A_subspace_f2
#print axioms CampaignV60.Corners2DAndChangF2.bogolyubov_f2_3_concrete_nonvacuity

-- Module 6: CompositeTorsionAndExtremals (All-Dim Torsion + 25 Paley Primes + Erdos #160 M(4)=22)
#print axioms CampaignV60.CompositeTorsionAndExtremals.composite_torsion_lift_3ap_free
#print axioms CampaignV60.CompositeTorsionAndExtremals.composite_torsion_fiber_3ap_free
#print axioms CampaignV60.CompositeTorsionAndExtremals.paley_sarkozy_primes_5_to_157
#print axioms CampaignV60.CompositeTorsionAndExtremals.paley_sarkozy_primes_173_to_257
#print axioms CampaignV60.CompositeTorsionAndExtremals.corners_z6_witness_15
#print axioms CampaignV60.CompositeTorsionAndExtremals.z4_squared_exact_r3_6_and_r4_10
#print axioms CampaignV60.CompositeTorsionAndExtremals.erdos160_M3_eq_12
#print axioms CampaignV60.CompositeTorsionAndExtremals.erdos160_M4_eq_22

-- Module 7: MB5PotentialAndMenu (Unconditional Erdős-Selfridge Soundness & Tactical Fork Soundness)
#print axioms CampaignV60.MB5PotentialAndMenu.potential_maker_move
#print axioms CampaignV60.MB5PotentialAndMenu.potential_breaker_move
#print axioms CampaignV60.MB5PotentialAndMenu.erdos_selfridge_loss
#print axioms CampaignV60.MB5PotentialAndMenu.immediate_win_sound
#print axioms CampaignV60.MB5PotentialAndMenu.double_threat_fork_sound
#print axioms CampaignV60.MB5PotentialAndMenu.lines31_count_eq_105
#print axioms CampaignV60.MB5PotentialAndMenu.lines31_after_center_eq_82
#print axioms CampaignV60.MB5PotentialAndMenu.center_opening_initial_potential
#print axioms CampaignV60.MB5PotentialAndMenu.es_pruning_witness_31

-- Module 8: SovereignReductionsAndBridges
#print axioms CampaignV60.SovereignReductionsAndBridges.erdos160_monotone
#print axioms CampaignV60.SovereignReductionsAndBridges.superlog_implies_erdos142
#print axioms CampaignV60.SovereignReductionsAndBridges.superlog_reduction_nonvacuous
#print axioms CampaignV60.SovereignReductionsAndBridges.superlog_reduction_adversarial_sharp
#print axioms CampaignV60.SovereignReductionsAndBridges.density_increment_termination
#print axioms CampaignV60.SovereignReductionsAndBridges.density_increment_nonvacuous
#print axioms CampaignV60.SovereignReductionsAndBridges.m07_adjacent_ghost_window_14_to_21
#print axioms CampaignV60.SovereignReductionsAndBridges.m24_saturation_pure_kernel_witnesses
#print axioms CampaignV60.SovereignReductionsAndBridges.m26_cameron_erdos_exact_counts_1_to_12
#print axioms CampaignV60.SovereignReductionsAndBridges.m27_sos4_sos6_exact_identities

-- Recurrence hypotheses and the numerical obstruction
#print axioms CampaignV60.Scope.bound_of_controlled_slices
#print axioms CampaignV60.Scope.strict_size_alone_fails

-- Raw incidence counts, centred identities and a concrete affine square
#print axioms CampaignV60.RawMoments.centred_pair
#print axioms CampaignV60.RawMoments.centred_triple
#print axioms CampaignV60.RawMoments.parseval_of_counts
#print axioms CampaignV60.RawMoments.energy_of_counts
#print axioms CampaignV60.RawMoments.bound_of_counts
#print axioms CampaignV60.RawMoments.square_profile

-- The two shifted inequalities and the sharp uniform shift at numerator two
#print axioms CampaignV60.ShiftedBound.shifted_one
#print axioms CampaignV60.ShiftedBound.shifted_two
#print axioms CampaignV60.ShiftedBound.increment_of_counts
#print axioms CampaignV60.ShiftedBound.shifted_of_counts
#print axioms CampaignV60.ShiftedBound.shift_three_fails
