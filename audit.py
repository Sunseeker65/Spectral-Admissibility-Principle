#!/usr/bin/env python3
"""SAP dynamic audit. Root-level Lemniscatic.lean and SAP*.lean modules.
The initial inventory is a deletion guard, not a fixed audit count.
New modules and declarations are discovered on every run.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

BASELINE = {'Lemniscatic.lean': ['LemScalar.hubble_identity', 'LemScalar.cubic_factor', 'LemScalar.weierstrass_form', 'LemScalar.bardeen_potential', 'LemScalar.hubble_weierstrass', 'LemScalar.hp_flat', 'LemScalar.mukhanov_flat', 'LemScalar.edge_factor', 'LemScalar.cubic_factor_complex', 'LemScalar.band_edges', 'LemScalar.g2_flat', 'LemScalar.g3_flat', 'LemScalar.gauss_root', 'LemScalar.gauss_g2', 'LemScalar.weierstrass_scaling', 'LemScalar.lame_sn', 'LemScalar.lame_cn', 'LemScalar.lame_dn', 'LemScalar.cn_friedmann', 'LemScalar.ampSq_pos', 'LemScalar.phaseSq_pos', 'LemScalar.ampSq_deriv', 'LemScalar.ampJet_deriv', 'LemScalar.amplitude_identity', 'LemScalar.rescaled_potential', 'LemScalar.regular_energy_identity', 'LemScalar.regular_energy_bound', 'LemScalar.regularEnergy_deriv', 'LemScalar.regularEnergy_constant', 'LemScalar.regularEnergy_uniform_bound', 'LemScalar.regularEnergy_zero', 'LemScalar.regularSystem_zero_unique', 'LemScalar.regularSystem_unique', 'LemScalar.scalar_frame_inverse', 'LemScalar.scalar_frame_q', 'LemScalar.scalar_frame_p', 'LemScalar.scalar_to_regular', 'LemScalar.regular_frame_u', 'LemScalar.regular_frame_w', 'LemScalar.regular_to_scalar', 'LemScalar.crossing_frame_data', 'LemScalar.scalar_frame_flip', 'LemScalar.scalar_frame_det', 'LemScalar.cycleAngle_deriv', 'LemScalar.regular_trig_solution', 'LemScalar.regularFlow_exists', 'LemScalar.regularFlow_formula', 'LemScalar.ampSq_flip', 'LemScalar.cycleAngle_periodic', 'LemScalar.regularFlow_period', 'LemScalar.scalar_monodromy_action', 'LemScalar.scalarMonodromy_trace_det', 'LemScalar.scalarMonodromy_trace_bound', 'LemScalar.scalarMonodromy_resonant', 'LemScalar.scalarMonodromy_orthogonal', 'LemScalar.ampSq_explicit_bound', 'LemScalar.background_global_bound', 'LemScalar.background_velocity_flip', 'LemScalar.scalar_global_lift_exists', 'LemScalar.scalar_frame_injective', 'LemScalar.scalarMonodromy_conjugate_trace', 'LemScalar.scalarFrame_inverse', 'LemScalar.scalarCauchyMonodromy_trace', 'LemScalar.background_scalar_period', 'LemScalar.scalar_global_lift_unique', 'LemScalar.scalarMonodromy_action_vec', 'LemScalar.crossing_state_deriv', 'LemScalar.allEnergyF_deriv', 'LemScalar.allEnergy_cancellation', 'LemScalar.allEnergy_q_equation', 'LemScalar.allEnergy_frame_inverse', 'LemScalar.allEnergy_wronskian_deriv', 'LemScalar.allEnergy_crossing', 'LemScalar.scalar_zero_mode', 'LemScalar.frobenius_indicial', 'LemScalar.frobenius_cubic_coefficient', 'LemScalar.tensor_amplitude_identity', 'LemScalar.tensorD_deriv', 'LemScalar.tensorD1_deriv', 'LemScalar.tensor_upper_positive', 'LemScalar.tensor_gap_discriminant', 'LemScalar.tensor_to_regular', 'LemScalar.tensor_global_bound', 'LemScalar.closed_tensor_gap_threshold', 'LemScalar.closed_tensor_threshold_edge', 'LemScalar.allEnergy_scalar_to_regular', 'LemScalar.allEnergy_regular_to_scalar', 'LemScalar.allEnergy_wronskian_constant', 'LemScalar.crossing_slope_limit', 'LemScalar.frobenius_residue_limit', 'LemScalar.crossing_cubic_primitive_limit', 'LemScalar.regular_normalized_q_deriv', 'LemScalar.frobenius_regular_limit', 'LemScalar.zeroScalar_denominators', 'LemScalar.zeroScalarG_deriv', 'LemScalar.zeroScalar_wronskian', 'LemScalar.zeroScalar_second_identity', 'LemScalar.zeroScalar_second_solution', 'LemScalar.zeroScalarG_negative', 'LemScalar.tensor_comparison_wronskian', 'LemScalar.tensor_lower_edge_solution', 'LemScalar.tensor_turning_factor', 'LemScalar.tensor_upper_edge_jet', 'LemScalar.tensor_reflected_trace_gap', 'LemScalar.tensor_upper_edge_jordan', 'LemScalar.allEnergy_form_det', 'LemScalar.allEnergy_form_identities', 'LemScalar.allEnergyL_deriv', 'LemScalar.allEnergyQ_deriv', 'LemScalar.allEnergyInvariant_deriv', 'LemScalar.allEnergyInvariant_constant', 'LemScalar.allEnergyInvariant_at_zero', 'LemScalar.scalar_negative_discriminant', 'LemScalar.negative_minkowski_trace', 'LemScalar.zeroScalarPrimitive_deriv', 'LemScalar.zeroScalarPrimitive_period', 'LemScalar.zeroScalar_basis_period', 'LemScalar.bloch_parameter_exists', 'LemScalar.bloch_tensor_parameter', 'LemScalar.blochKernel_continuous', 'LemScalar.blochPrimitive_deriv', 'LemScalar.blochPrimitive_period', 'LemScalar.blochPrimitive_pos', 'LemScalar.blochPrimitive_strict_decrease', 'LemScalar.bloch_parameter_order', 'LemScalar.negative_exception_unique', 'LemScalar.scalarBlochRFactor_deriv', 'LemScalar.scalarBloch_equations', 'LemScalar.scalarBloch_regular_jet', 'LemScalar.scalarBloch_wronskian_zero', 'LemScalar.scalarBloch_period', 'LemScalar.tensorBlochWFactor_deriv', 'LemScalar.tensorBloch_equation', 'LemScalar.tensorBlochScale_deriv', 'LemScalar.tensorBloch_jet', 'LemScalar.tensorBloch_period', 'LemScalar.tensor_lower_edge_pair', 'LemScalar.bloch_iterates', 'LemScalar.allEnergy_basis_spans', 'LemScalar.clock_global_inverse', 'LemScalar.background_turning_amplitude', 'LemScalar.background_periodic_exists', 'LemScalar.blochKernel_deriv', 'LemScalar.tensorBlochRate_deriv', 'LemScalar.tensor_upper_edge_pair', 'LemScalar.tensor_upper_edge_period', 'LemScalar.triangular_iterates', 'LemScalar.crossing_meromorphic_quotient', 'LemScalar.tensorBloch_wronskian_zero', 'LemScalar.tensor_gap_actual_mode', 'LemScalar.allEnergy_basis_initial_data', 'LemScalar.negative_regular_global_exists', 'LemScalar.radiationCycle_exists', 'LemScalar.cycle_continuous', 'LemScalar.cycle_nonzero', 'LemScalar.cycle_velocity_sq_zero', 'LemScalar.squaredPrimitive_deriv', 'LemScalar.squaredPrimitive_period', 'LemScalar.cycle_squaredPrimitive_pos', 'LemScalar.cycle_zeroBlochS', 'LemScalar.scalarPhasePrimitive_deriv', 'LemScalar.zeroBloch_bridge_jet', 'LemScalar.cycle_zeroBloch_bridge', 'LemScalar.blochPrimitive_clamped_continuous', 'LemScalar.cycle_blochPrimitive_lt_half', 'LemScalar.negative_root_gt_zero_root', 'LemScalar.negative_root_from_S', 'LemScalar.negative_exception_exists_iff', 'LemScalar.negative_exception_real_criterion', 'LemScalar.negative_exception_energy_unique', 'LemScalar.negative_exception_absent_nonnegative_curvature', 'LemScalar.secondOrder_wronskian_on', 'LemScalar.secondOrder_basis_on', 'LemScalar.secondOrder_zero_unique_on', 'LemScalar.zeroRegularRpart_deriv', 'LemScalar.zeroRegular_part_equations', 'LemScalar.zeroRegular_basis_jet', 'LemScalar.cycle_zeroRegular_wronskian', 'LemScalar.zero_regular_global_exists', 'LemScalar.cycle_scalar_global_cauchy', 'LemScalar.cycle_scalar_interval_complete', 'LemScalar.scalarPhasePrimitive_period', 'LemScalar.zeroRegular_scalar_period', 'LemScalar.affine_sequence_unbounded', 'LemScalar.triangular_plus_iterates', 'LemScalar.triangular_plus_unbounded', 'LemScalar.triangular_minus_unbounded', 'LemScalar.cycle_regular_nonzero_velocity', 'LemScalar.cycle_zero_scalar_secular', 'LemScalar.geometric_sequence_unbounded', 'LemScalar.cycle_tensor_upper_basis', 'LemScalar.cycle_tensor_upper_wronskian', 'LemScalar.cycle_tensor_upper_unbounded', 'LemScalar.cycle_tensor_upper_all_linear', 'LemScalar.cycle_tensor_lower_basis', 'LemScalar.cycle_tensor_lower_wronskian', 'LemScalar.cycle_tensor_lower_period', 'LemScalar.cycle_tensor_lower_unbounded', 'LemScalar.cycle_tensor_gap_unbounded', 'LemScalar.cycle_tensor_above_bounded', 'LemScalar.cycle_closed_tensor_bounded_iff', 'LemScalar.complex_local_primitive', 'LemScalar.complex_local_inverse', 'LemScalar.complex_local_square_root', 'LemScalar.complex_eventually_local_eq', 'LemScalar.complex_square_root_jet', 'LemScalar.complex_background_crossing', 'LemScalar.complex_normalized_linear_germ', 'LemScalar.complex_regular_crossing_exists', 'LemScalar.complex_ampSq_deriv', 'LemScalar.complex_regular_frame_u', 'LemScalar.complex_regular_frame_w', 'LemScalar.complex_regular_to_scalar', 'LemScalar.complex_meromorphic_scalar_crossing', 'LemScalar.crossingVectorField_contDiffAt', 'LemScalar.crossingVectorField_real_unique', 'LemScalar.complex_crossing_matches_real', 'LemScalar.amplitude_allEnergy_shear', 'LemScalar.cycle_scalar_negative_growth', 'LemScalar.cycle_tensor_lower_all_linear', 'LemScalar.cycle_flat_tensor_bounded_iff', 'LemScalar.allEnergy_to_amplitude_jet', 'LemScalar.allEnergy_complex_crossing', 'LemScalar.cycle_negative_exception_period', 'LemScalar.cycle_zero_scalar_no_drift', 'LemScalar.fg6_kdv_squared_eigenfunction', 'LemScalar.fg6_kdv_lax_coefficients', 'LemScalar.fg6_spectral_jet_square', 'LemScalar.fg6_tensor_cubic_translation', 'LemScalar.fg6_isogeny_affine', 'LemScalar.fg6_isogeny_x_coordinate', 'LemScalar.fg6_tensor_kdv', 'LemScalar.fg6_scalar_kdv', 'LemScalar.fg9_inverse_shear_algebra', 'LemScalar.fg9_amplitude_to_allEnergy', 'LemScalar.fg9_regular_exists', 'LemScalar.fg9_regular_unique', 'LemScalar.fg9_scalar_canonical_cauchy', 'LemScalar.fg9_square_periodic', 'LemScalar.fg9_square_integer_period', 'LemScalar.fg9_zero_lattice', 'LemScalar.fg9_crossing_simple', 'LemScalar.fg9_positive_physical_bound', 'LemScalar.fg9_physical_energies', 'LemScalar.fg9_bardeen_reduction', 'LemScalar.fg9_complex_residue', 'LemScalar.fg9_all_crossings', 'LemScalar.fg9_scalar_canonical_meromorphic', 'LemScalar.fg9_positive_stability', 'LemScalar.h1_analytic_factor', 'LemScalar.h1_cancel_power_at_zero', 'LemScalar.h1_regular_cubic', 'LemScalar.h1_complex_regular_branch', 'LemScalar.h1_complex_regular_branch_exists', 'LemScalar.h1_isogeny_moving_divisor', 'LemScalar.h1_isogeny_derivative', 'LemScalar.h1_isogeny_invariant_differential', 'LemScalar.h1_isogeny_fibre_x', 'LemScalar.h1_isogeny_deck', 'LemScalar.h1_isogeny_dual_x', 'LemScalar.h1_spectral_discriminants', 'LemScalar.h1_lax_commutator', 'LemScalar.h1_stationary_commutation', 'LemScalar.h1_tensor_potential_jets', 'LemScalar.h1_scalar_potential_jets', 'LemScalar.h1_tensor_lax_commutation', 'LemScalar.h1_scalar_lax_commutation', 'LemScalar.h1_complex_crossing_matches_real_jet', 'LemScalar.h1_cycle_regular_laurent', 'LemScalar.h1_background_rotation_algebra', 'LemScalar.h1_background_angle_rotation', 'LemScalar.h1_background_half_turn', 'LemScalar.h1_phase_kernel_identity', 'LemScalar.h1_positive_isogeny_parameters', 'LemScalar.h1_isogeny_phase_trajectory', 'LemScalar.h1_isogeny_floquet_phase', 'LemScalar.h1_isogeny_floquet_trace', 'LemScalar.h1_positive_isogeny_inverse', 'LemScalar.h1_tensor_period_rotation', 'LemScalar.h1_zeta_derivative', 'LemScalar.h1_zeta_period_increment', 'LemScalar.h1_zeta_exception_bridge', 'LemScalar.h4_background_unique', 'LemScalar.h4_background_parity', 'LemScalar.h4_complementary_amplitudes', 'LemScalar.h4_turning_condition', 'LemScalar.h4_turning_exists', 'LemScalar.h4_quarter_jet', 'LemScalar.h4_cycle_quarter_shift', 'LemScalar.h4_turning_lattice', 'LemScalar.h4_jet_re', 'LemScalar.h4_jet_im', 'LemScalar.h4_jet_const', 'LemScalar.h4_jet_add', 'LemScalar.h4_jet_sub', 'LemScalar.h4_jet_mul', 'LemScalar.h4_jet_scale', 'LemScalar.h4_jet_sq', 'LemScalar.h4_jet_div', 'LemScalar.h4_jet_holomorphic', 'LemScalar.h4_rectangle_norm', 'LemScalar.h4_rectangle_denominator', 'LemScalar.h4_rectangle_cover', 'LemScalar.h4_rectangle_continuous', 'LemScalar.h4_A_CR', 'LemScalar.h4_R_CR', 'LemScalar.h4_A_deriv', 'LemScalar.h4_R_deriv', 'LemScalar.h4_charts_inverse', 'LemScalar.h4_A_analytic', 'LemScalar.h4_R_analytic', 'LemScalar.h4_chart_reciprocal', 'LemScalar.h4_global_meromorphic', 'LemScalar.h4_zero_grid', 'LemScalar.h4_pole_grid', 'LemScalar.h4_real_restriction', 'LemScalar.h4_real_antiperiod', 'LemScalar.h4_imag_antiperiod', 'LemScalar.h4_square_real_period', 'LemScalar.h4_square_imag_period', 'LemScalar.h7_R_derivative', 'LemScalar.h7_pole_simple', 'LemScalar.h7_pole_factor', 'LemScalar.h7_square_lattice_period', 'LemScalar.h7_pole_preserving_period', 'LemScalar.h7_diagonal_denominator', 'LemScalar.h7_gaussian_cubic', 'LemScalar.h10_square_discontinuous_at_pole', 'LemScalar.h10_square_continuous_iff', 'LemScalar.h10_fundamental_period_lattice', 'LemScalar.h10_flat_cycles', 'LemScalar.h10_origin_derivative', 'LemScalar.h10_normalized_principal_part', 'LemScalar.h10_gaussian_real_axis', 'LemScalar.h13_W_meromorphic', 'LemScalar.h13_W_lattice_period', 'LemScalar.h13_W_exact_periods', 'LemScalar.h13_W_analytic_at_background_pole', 'LemScalar.h14_A_comp_meromorphic', 'LemScalar.h14_W_comp_meromorphic', 'LemScalar.h14_meromorphic_identity', 'LemScalar.h14_gaussian_global', 'LemScalar.h14_half_shift_real', 'LemScalar.h14_half_shift_global', 'LemScalar.h14_gaussian_trace', 'LemScalar.h24_lattice', 'LemScalar.h24_W_analytic_off_lattice', 'LemScalar.h24_real_complex_deriv', 'LemScalar.h24_A_analytic_real', 'LemScalar.h24_A_real_jets', 'LemScalar.h24_A_origin_jets', 'LemScalar.h24_factor_second', 'LemScalar.h24_A_cubic_factor', 'LemScalar.h24_W_regular_part', 'LemScalar.h24_classical_regular_part', 'LemScalar.h24_difference_period', 'LemScalar.h24_difference_analytic_zero', 'LemScalar.h24_difference_entire', 'LemScalar.h24_difference_zero', 'LemScalar.h24_weierstrass_identification', 'LemScalar.h24_weierstrass_global', 'LemScalar.h24_classical_gaussian', 'LemScalar.h24_lattice_series', 'LemScalar.h24_classical_tensor', 'LemScalar.h24_classical_scalar_trace', 'LemScalar.h24_delta_coordinates', 'LemScalar.h24_half_im_not_lattice', 'LemScalar.h24_delta_not_lattice', 'LemScalar.h24_two_delta_lattice', 'LemScalar.h24_scalar_lattice_cosets', 'LemScalar.h24_classical_lattice_trace', 'LemScalar.h24_classical_delta_value', 'LemScalar.h24_scalar_weierstrass_global', 'LemScalar.h24_real_off_lattices', 'LemScalar.h24_real_lattice_values', 'LemScalar.h24_real_complex_deriv_local', 'LemScalar.h24_scalar_cubic_comparison', 'LemScalar.h24_tensor_cubic_algebra', 'LemScalar.h24_tensor_cubic_comparison', 'LemScalar.h24_cubic_coefficients_unique', 'LemScalar.h24_distinct_lattice_values', 'LemScalar.h24_actual_lattice_invariants', 'LemScalar.h25_zeta_term_rational', 'LemScalar.h25_zeta_zero_term', 'LemScalar.h25_sigma_zero_factor', 'LemScalar.h25_sigma_factor_origin', 'LemScalar.h25_sigma_factor_zero_iff', 'LemScalar.h25_zeta_term_deriv', 'LemScalar.h25_sigma_factor_deriv', 'LemScalar.h25_finite_sigma_deriv', 'LemScalar.h25_real_zeta_classical_deriv', 'LemScalar.h25_zeta_bridge_deriv', 'LemScalar.h26_lattice_majorant', 'LemScalar.h26_zeta_bound', 'LemScalar.h26_zeta_convergence', 'LemScalar.h26_zeta_summable', 'LemScalar.h26_sigma_cubic_factor', 'LemScalar.h26_sigma_local_bound', 'LemScalar.h26_sigma_tail_bound', 'LemScalar.h26_sigma_factor_differentiable', 'LemScalar.h26_lattice_eventually_large', 'LemScalar.h26_sigma_product_convergence', 'LemScalar.h26_sigma_entire', 'LemScalar.h26_zeta_differentiable', 'LemScalar.h26_zeta_deriv'], 'SAPMonodromy.lean': ['SAP.invariant_coefficients', 'SAP.invariant_intertwining', 'SAP.invariant_trace_identity', 'SAP.triangular_admissible_scalar', 'SAP.invariant_nonscalar_elliptic', 'SAP.monodromy_admissible_iff', 'SAP.hyperbolic_trace_obstruction', 'SAP.parabolic_admissible_iff', 'SAP.elliptic_offdiag_ne', 'SAP.invariant_canonical_ray', 'SAP.elliptic_normalized_unique', 'SAP.admissible_normalized_iff', 'SAP.adjugate_covariance_invariant', 'SAP.pure_covariance_normalization', 'SAP.pure_covariance_admissible_iff', 'SAP.positive_scaled_form', 'SAP.elliptic_pure_covariance_unique', 'SAP.uncertainty_covariance_admissible_iff'], 'SAPCovariance.lean': ['SAP.covariance_scale_det', 'SAP.covariance_pure_factor', 'SAP.pure_factor_covariance', 'SAP.elliptic_covariance_ray', 'SAP.covariance_ray_scale_unique', 'SAP.covariance_mixed_threshold', 'SAP.covariance_identity_iff', 'SAP.covariance_minus_identity_iff', 'SAP.pure_resonance_parameterization', 'SAP.pure_complex_structure_square', 'SAP.pure_complex_structure_positive', 'SAP.invariant_complex_structure_commutes', 'SAP.normalized_mode_covariance', 'SAP.pure_covariance_mode_exists', 'SAP.symplectic_gram_det', 'SAP.pure_covariance_edge_identity', 'SAP.pure_covariance_edge_bound', 'SAP.hyperbolic_interval_no_covariance', 'SAP.pure_covariance_edge_identity_second', 'SAP.pure_covariance_edge_escape', 'SAP.dense_covariance_trace_bound'], 'SAPSpectral.lean': ['SAP.spectral_delta_pos', 'SAP.spectral_b_ne', 'SAP.spectral_positive_root', 'SAP.spectral_covariance_formula', 'SAP.spectral_formula_pure', 'SAP.spectral_formula_all_covariances', 'SAP.spectral_delta_continuous', 'SAP.spectral_U_continuousOn', 'SAP.spectral_W_continuousOn', 'SAP.spectral_V_continuousOn', 'SAP.spectral_edge_shear', 'SAP.spectral_edge_neighborhood', 'SAP.spectral_jordan_escape', 'SAP.spectral_hyperbolic_open', 'SAP.spectral_ae_trace_bound', 'SAP.spectral_volume_open_nonzero', 'SAP.spectral_positive_energy_ae', 'SAP.spectral_nonnegative_energy_bound'], 'SAPHill.lean': ['SAP.hill_wronskian', 'SAP.hill_frame_det', 'SAP.hill_solution_coordinates', 'SAP.hill_solution_unique', 'SAP.hill_linear_solution', 'SAP.hill_shift_solution', 'SAP.hill_period_transfer', 'SAP.hill_frame_period', 'SAP.hill_monodromy_covariance_iff', 'SAP.hill_hyperbolic_no_covariance', 'SAP.hill_nonnegative_discriminant', 'SAP.hill_frames_agree'], 'SAPHillExistence.lean': ['SAP.hill_linear_local', 'SAP.hill_uniform_local', 'SAP.hill_join_solution', 'SAP.hill_extend_solution', 'SAP.hill_linear_global', 'SAP.hill_generator_continuous', 'SAP.hill_generator_bound', 'SAP.hill_matrix_entry_derivative', 'SAP.hill_matrix_column', 'SAP.hill_periodic_frame_exists', 'SAP.hill_periodic_potential_bound', 'SAP.hill_energy_gronwall', 'SAP.hill_cross_bound', 'SAP.hill_four_energy_bound', 'SAP.hill_energy_difference', 'SAP.hill_abs_from_square', 'SAP.hill_joint_continuity', 'SAP.hill_normalized_family_joint', 'SAP.hill_frame_joint_continuity', 'SAP.hill_periodic_family_joint', 'SAP.hill_periodic_nonnegative_discriminant'], 'SAPHillBands.lean': ['SAP.hill_eigenvector_characteristic', 'SAP.hill_characteristic_eigenvector', 'SAP.hill_real_multiplier_iff', 'SAP.hill_complex_multiplier_iff', 'SAP.hill_multiplier_real_imag', 'SAP.hill_unit_multiplier_trace', 'SAP.hill_unit_root_iff', 'SAP.hill_real_root_iff', 'SAP.hill_hyperbolic_real_roots', 'SAP.hill_edge_root', 'SAP.hill_complex_coordinates', 'SAP.hill_complex_linear_solution', 'SAP.hill_bloch_multiplier_iff', 'SAP.hill_bloch_band_iff', 'SAP.hill_periodic_boundary_iff', 'SAP.hill_antiperiodic_boundary_iff', 'SAP.hill_two_eigenvectors_scalar', 'SAP.hill_scalar_two_eigenvectors', 'SAP.hill_bloch_band_closed', 'SAP.hill_covariance_forces_bloch_halfline', 'SAP.hill_complex_endpoint_transfer', 'SAP.hill_bloch_endpoint_iff', 'SAP.hill_unit_bloch_norm_periodic', 'SAP.hill_bloch_band_bounded_solution'], 'SAPHillOperator.lean': ['SAP.hill_differential_eigen', 'SAP.hill_cutoff_residual', 'SAP.hill_cutoff_residual_bound', 'SAP.hill_cell_density_nonnegative', 'SAP.hill_cell_density_continuous', 'SAP.hill_cell_density_periodic', 'SAP.hill_cell_primitive_deriv', 'SAP.hill_cell_primitive_period', 'SAP.hill_cell_primitive_nat', 'SAP.hill_position_nonzero_near_zero', 'SAP.hill_bloch_cell_mass_pos', 'SAP.hill_bloch_cell_mass_growth'], 'SAPWeyl.lean': ['SAP.hill_weyl_cut_one', 'SAP.hill_weyl_cut_zero', 'SAP.hill_weyl_bump_deriv_regular', 'SAP.hill_weyl_cut_deriv', 'SAP.hill_weyl_cut_second', 'SAP.hill_weyl_derivative_bounds', 'SAP.hill_weyl_residual_exact', 'SAP.hill_weyl_residual_bound', 'SAP.hill_weyl_mass_lower', 'SAP.hill_weyl_residual_integral', 'SAP.hill_weyl_bloch_data', 'SAP.hill_weyl_quantitative', 'SAP.hill_weyl_cut_derivatives_zero', 'SAP.hill_weyl_whole_integral', 'SAP.hill_weyl_whole_mass', 'SAP.hill_weyl_whole_residual', 'SAP.hill_weyl_whole_ratio', 'SAP.hill_weyl_normalized_pair'], 'SAPHillForms.lean': ['SAP.hill_jet2_expression', 'SAP.hill_green_deriv', 'SAP.hill_green_identity', 'SAP.hill_form_symmetric', 'SAP.hill_energy_form_identity', 'SAP.hill_energy_form_lower', 'SAP.hill_periodic_energy_form_lower', 'SAP.hill_approximate_inverse_obstruction'], 'SAPHillGreen.lean': ['SAP.hill_distinct_eigenvectors_independent', 'SAP.hill_hyperbolic_root_separation', 'SAP.hill_real_bloch_from_eigenvector', 'SAP.hill_hyperbolic_fundamental_pair', 'SAP.hill_bloch_forward_iterates', 'SAP.hill_bloch_backward_iterates', 'SAP.hill_bloch_forward_decay', 'SAP.hill_green_variation', 'SAP.hill_green_kernel_jump'], 'SAP.lean': ['SAP.complete_square', 'SAP.complete_square_other', 'SAP.positive_second', 'SAP.quad_positive', 'SAP.quad_coercive_x', 'SAP.quad_scale', 'SAP.invariant_eigenvalue_square', 'SAP.expanding_eigenvalue_obstruction', 'SAP.shear_obstruction', 'SAP.identity_invariant', 'SAP.minus_identity_invariant', 'SAP.rotation_invariant', 'SAP.canonical_invariant', 'SAP.canonical_discriminant', 'SAP.negative_form_invariant', 'SAP.elliptic_invariant_exists', 'SAP.normalize_form', 'SAP.scaled_form_invariant', 'SAP.inverse_covariance_identity', 'SAP.phase_admissible_bound', 'SAP.glt_gap_obstruction', 'SAP.glt_upper_edge_obstruction', 'SAP.glt_lower_edge_obstruction', 'SAP.energy_precision', 'SAP.energy_precision_positive', 'SAP.glt_upper_band_admissible', 'SAP.glt_flat_admissible_iff']}


ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
MODULE = re.compile(r'(?:Lemniscatic|SAP[A-Za-z0-9_]*)\.lean\Z')
DECL = re.compile(r'^\s*(?:(?:public|private|protected|noncomputable|local)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\']*)\b', re.M)
PRINT = re.compile(r'^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_.\']*)\s*$', re.M)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", re.M)

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def inventory(name, source, *, historical=False):
    # Remove nested Lean comments before scanning declarations.
    depth = 0
    out = []
    for part in re.split(r'(/-|-/|--[^\n]*|\n)', source):
        if part == '/-': depth += 1
        elif part == '-/' and depth: depth -= 1
        elif part == '\n': out.append(part)
        elif not depth and not part.startswith('--'): out.append(part)
    require(depth == 0, f'{name}: unclosed comment')
    source = ''.join(out)
    ns = 'LemScalar' if name == 'Lemniscatic.lean' else 'SAP'
    names = [ns + '.' + n for n in DECL.findall(source)]
    reports = PRINT.findall(source)
    if historical:
        # A broken predecessor may contain duplicate declarations or prints.
        # Preserve every distinct historical declaration AND audit target.
        # Only the current revision must satisfy strict one-to-one counts.
        if len(names) != len(set(names)) or Counter(names) != Counter(reports):
            print(f'Historical inventory anomaly in {name}; preserving all distinct names and audit targets.')
    else:
        require(len(names) == len(set(names)), f'{name}: duplicate theorem names')
        require(Counter(names) == Counter(reports), f'{name}: declaration/print mismatch; missing={sorted(set(names)-set(reports))}; extra={sorted(set(reports)-set(names))}')
    # Existing convention: public, unqualified theorem/lemma declarations and one print each.
    # Reject unrecognised declaration lines rather than silently undercounting.
    for line in source.splitlines():
        if re.match(r'^\s*(?:(?:public|private|protected|noncomputable|local)\s+)*(?:theorem|lemma)\b', line):
            require(DECL.match(line), f'{name}: unsupported declaration syntax: {line}')
    return set(names) | set(reports) if historical else set(names)

def current_inventory():
    files = sorted(p for p in Path('.').glob('*.lean') if MODULE.fullmatch(p.name))
    result = {p.name: inventory(p.name, p.read_text()) for p in files}
    for name, names in BASELINE.items():
        require(name in result, f'Baseline module missing: {name}')
        require(set(names) <= result[name], f'Baseline declarations missing in {name}: {sorted(set(names)-result[name])}')
    all_names = [n for names in result.values() for n in names]
    require(len(all_names) == len(set(all_names)), 'Duplicate qualified declarations across modules')
    return result

def check_previous(current):
    base = os.environ.get('SAP_AUDIT_BASE', '').strip()
    if not base or set(base) == {'0'}:
        print('No previous revision supplied; permanent baseline still enforced.')
        return
    require(re.fullmatch(r'[0-9a-f]{40,64}', base), 'Invalid base commit')
    paths = subprocess.check_output(['git','ls-tree','--name-only',base], text=True).splitlines()
    for name in paths:
        if MODULE.fullmatch(name):
            old = inventory(name, subprocess.check_output(['git','show',f'{base}:{name}'], text=True), historical=True)
            require(name in current, f'Previous module missing: {name}')
            require(old <= current[name], f'Previous declarations missing in {name}: {sorted(old-current[name])}')

def prepare(current):
    p = Path('lakefile.toml')
    original = p.read_text()
    cfg = tomllib.loads(original)
    libs = {lib['name'] for lib in cfg.get('lean_lib', [])}
    modules = [Path(name).stem for name in current]
    targets = list(dict.fromkeys(cfg.get('defaultTargets', []) + modules))
    replacement = 'defaultTargets = ' + json.dumps(targets)
    if re.search(r'^defaultTargets\s*=.*$', original, re.M):
        build = re.sub(r'^defaultTargets\s*=.*$', lambda _: replacement, original, count=1, flags=re.M)
    else:
        build = replacement + '\n' + original
    for lib in modules:
        if lib not in libs:
            build += '\n[[lean_lib]]\nname = ' + json.dumps(lib) + '\n'
    parsed = tomllib.loads(build)
    require(set(modules) <= {x['name'] for x in parsed['lean_lib']}, 'Library registration failed')
    require(set(modules) <= set(parsed['defaultTargets']), 'Target registration failed')
    p.write_text(build)
    print('Dynamic modules:', ', '.join(modules))
    print('Expected reports:', sum(map(len,current.values())))

def evaluate(log, expected):
    reports = REPORT.findall(log)
    counts = Counter(n for n,_ in reports)
    invalid = {}
    for n, deps in reports:
        bad = {x.strip() for x in deps.split(',') if x.strip()} - ALLOWED
        if bad:
            invalid[n] = sorted(set(invalid.get(n, [])) | bad)
    missing = sorted(expected-set(counts)); unexpected = sorted(set(counts)-expected)
    duplicates = {n:c for n,c in counts.items() if c != 1}
    diagnostics = bool(re.search(r'(?m)^.*\.lean:\d+:\d+:\s*(?:warning|error)(?:\b|\()', log))
    print('Unique reports:',len(counts),'/',len(expected))
    print('Missing:',missing); print('Unexpected:',unexpected)
    print('Duplicates:',duplicates); print('Forbidden dependencies:',invalid)
    print('Lean warnings/errors:',diagnostics)
    return not (missing or unexpected or duplicates or invalid or diagnostics)

def audit(current, logpath):
    expected = set().union(*current.values())
    statuses = {}
    with logpath.open('w') as log:
        def emit(line):
            print(line, flush=True); log.write(line+'\n'); log.flush()
        emit('Commit: '+os.environ.get('GITHUB_SHA','local'))
        emit('Expected reports: '+str(len(expected)))
        for name in current:
            emit(f'{name}: {len(current[name])} declarations; SHA256 {hashlib.sha256(Path(name).read_bytes()).hexdigest()}')
            with subprocess.Popen(['lake','env','lean',name],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace') as proc:
                for line in proc.stdout:
                    emit(line.rstrip('\n'))
                statuses[name]=proc.wait()
        emit('Module exit codes: '+str(statuses))
    import contextlib, io
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        ok=evaluate(logpath.read_text(),expected)
    result=buf.getvalue()
    print(result,end='')
    with logpath.open('a') as f: f.write(result)
    require(ok and all(v==0 for v in statuses.values()),'Audit failed')
    msg=f'All {len(expected)} theorem dependency reports accepted ({len(current)} modules).'
    print(msg)
    with logpath.open('a') as f: f.write(msg+'\n')

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('command',choices=['prepare','audit'])
    parser.add_argument('--log',type=Path,default=Path('sap-dynamic.log'))
    args=parser.parse_args()
    current=current_inventory()
    check_previous(current)
    if args.command=='prepare': prepare(current)
    else: audit(current,args.log)

if __name__=='__main__':
    main()
