import SemanticD4
import MultiOrder
import Lean.Util.CollectAxioms

/-! The target declarations must elaborate, and their transitive dependencies
must pass a name-based allowlist independently of the printed formatting. -/

#print axioms SemanticD4Core.hilbert_ratio_mono
#print axioms SemanticD4Core.product_approximator
#print axioms SemanticD4Core.D4.axiom_annihilation
#print axioms SemanticD4Core.D4.circuit_size_from_rank
#print axioms SemanticD4Core.D4.cnf_size_from_safe
#print axioms SemanticD4Core.D4.coherence
#print axioms SemanticD4Core.D4.coherent_standard
#print axioms SemanticD4Core.D4.common_multiplier
#print axioms SemanticD4Core.D4.degree_preserved
#print axioms SemanticD4Core.D4.degree_soundness
#print axioms SemanticD4Core.D4.empty_support_fixed
#print axioms SemanticD4Core.D4.empty_support_independent
#print axioms SemanticD4Core.D4.empty_support_rank
#print axioms SemanticD4Core.D4.error_estimate
#print axioms SemanticD4Core.D4.falsity_zero_iff
#print axioms SemanticD4Core.D4.kernel_bound
#print axioms SemanticD4Core.D4.mon_independent
#print axioms SemanticD4Core.D4.multiplication_closure
#print axioms SemanticD4Core.D4.multiplication_lift
#print axioms SemanticD4Core.D4.normal_unique
#print axioms SemanticD4Core.D4.odd_multiplicity
#print axioms SemanticD4Core.D4.ordinary_cnf_pseudo_reduction
#print axioms SemanticD4Core.D4.pair_cancel
#print axioms SemanticD4Core.D4.positive_rank_soundness
#print axioms SemanticD4Core.D4.restricted_rank_bound
#print axioms SemanticD4Core.D4.scaled_degree
#print axioms SemanticD4Core.D4.semantic_identity
#print axioms SemanticD4Core.D4.simultaneous_approximants
#print axioms SemanticD4Core.D4.size_from_rank
#print axioms SemanticD4Core.D4.small_supports
#print axioms SemanticD4Core.D4.supp_empty
#print axioms SemanticD4Core.D4.support_absorption
#print axioms SemanticD4Core.D4.top_le_size
#print axioms SemanticD4Core.D4.mon_mul
#print axioms SemanticD4Core.D4.Xmon
#print axioms SemanticD4Core.D4.NF_on_mon
#print axioms SemanticD4Core.D4.NF_spec
#print axioms SemanticD4Core.D4.NF_zero
#print axioms SemanticD4Core.D4.normal_local
#print axioms SemanticD4Core.D4.common_normal_form
#print axioms SemanticD4Core.D4.taut_zero
#print axioms SemanticD4Core.D4.width_degree
#print axioms SemanticD4Core.D4.lift_mon
#print axioms SemanticD4Core.D4.pull_kill
#print axioms SemanticD4Core.D4.pull_ideal
#print axioms SemanticD4Core.D4.simulate

#print axioms SemanticD4Core.product_approximator_factored
#print axioms SemanticD4Core.D4.ind_nn
#print axioms SemanticD4Core.D4.ind_le
#print axioms SemanticD4Core.D4.ind_true
#print axioms SemanticD4Core.D4.ind_false
#print axioms SemanticD4Core.D4.ind_and
#print axioms SemanticD4Core.D4.avg_ind
#print axioms SemanticD4Core.D4.avg_le
#print axioms SemanticD4Core.D4.avg_add
#print axioms SemanticD4Core.D4.avg_sub
#print axioms SemanticD4Core.D4.avg_const
#print axioms SemanticD4Core.D4.avg_mul
#print axioms SemanticD4Core.D4.avg_sum
#print axioms SemanticD4Core.D4.finite_markov
#print axioms SemanticD4Core.D4.avg_refresh
#print axioms SemanticD4Core.D4.avg_independent
#print axioms SemanticD4Core.D4.cycleAt_nn
#print axioms SemanticD4Core.D4.cycle_mean
#print axioms SemanticD4Core.D4.E2
#print axioms SemanticD4Core.D4.density_one
#print axioms SemanticD4Core.D4.R_ge
#print axioms SemanticD4Core.D4.cutoff_eventually
#print axioms SemanticD4Core.D4.cutoff_bound
#print axioms SemanticD4Core.D4.head_bound
#print axioms SemanticD4Core.D4.E3
#print axioms SemanticD4Core.D4.eventual_budget
#print axioms SemanticD4Core.D4.typical_score
#print axioms SemanticD4Core.D4.floor_ratio
#print axioms SemanticD4Core.D4.score_ratio
#print axioms SemanticD4Core.D4.exponent_pos
#print axioms SemanticD4Core.D4.exponent_gap
#print axioms SemanticD4Core.D4.score_exponential
#print axioms SemanticD4Core.D4.weight_nn
#print axioms SemanticD4Core.D4.bern_nn
#print axioms SemanticD4Core.D4.bern_mgf
#print axioms SemanticD4Core.D4.weight_sum
#print axioms SemanticD4Core.D4.weight_pair
#print axioms SemanticD4Core.D4.harris_pair
#print axioms SemanticD4Core.D4.harris_decreasing_prod
#print axioms SemanticD4Core.D4.exp_neg_two_le
#print axioms SemanticD4Core.D4.bern_cover
#print axioms SemanticD4Core.D4.bern_avoid
#print axioms SemanticD4Core.D4.factor_range
#print axioms SemanticD4Core.D4.rate_negative
#print axioms SemanticD4Core.D4.first_moment_limit
#print axioms SemanticD4Core.D4.eventually_radius
#print axioms SemanticD4Core.D4.expansion_whp
#print axioms SemanticD4Core.D4.unsat_and_expansion
#print axioms SemanticD4Core.D4.typical_large
#print axioms SemanticD4Core.D4.main_random_lcnf
#print axioms SemanticD4Core.D4.threshold_three
#print axioms SemanticD4Core.D4.random_3cnf_w2
#print axioms SemanticD4Core.D4.mem_sets
#print axioms SemanticD4Core.D4.sets_card
#print axioms SemanticD4Core.D4.countZ_nn
#print axioms SemanticD4Core.D4.mean_bound
#print axioms SemanticD4Core.D4.variance_sum
#print axioms SemanticD4Core.D4.pair_count
#print axioms SemanticD4Core.D4.covariance_join
#print axioms SemanticD4Core.D4.pairs_estimate
#print axioms SemanticD4Core.D4.variance_bound
#print axioms SemanticD4Core.D4.count_failure
#print axioms SemanticD4Core.D4.incidence_count
#print axioms SemanticD4Core.D4.small_neighborhood
#print axioms SemanticD4Core.D4.choose_exp
#print axioms SemanticD4Core.D4.census_estimate
#print axioms SemanticD4Core.D4.census_base_ge
#print axioms SemanticD4Core.D4.deficit_estimate
#print axioms SemanticD4Core.D4.gamma_range
#print axioms SemanticD4Core.D4.expansion_at_size
#print axioms SemanticD4Core.D4.expansion_failure_bound
#print axioms SemanticD4Core.D4.freq_antitone
#print axioms SemanticD4Core.D4.bern_layer_le
#print axioms SemanticD4Core.D4.two_exp_small
#print axioms SemanticD4Core.D4.prefix_tail
#print axioms SemanticD4Core.D4.monotone_prefix_extraction
#print axioms SemanticD4Core.D4.risk_sum
#print axioms SemanticD4Core.D4.single_risk
#print axioms SemanticD4Core.D4.short_boundary
#print axioms SemanticD4Core.D4.short_risk
#print axioms SemanticD4Core.D4.short_sum
#print axioms SemanticD4Core.D4.long_exponent
#print axioms SemanticD4Core.D4.long_risk
#print axioms SemanticD4Core.D4.long_sum
#print axioms SemanticD4Core.D4.loss_exact
#print axioms SemanticD4Core.D4.risk_bound
#print axioms SemanticD4Core.D4.chance_nn
#print axioms SemanticD4Core.D4.chance_le
#print axioms SemanticD4Core.D4.chance_eq
#print axioms SemanticD4Core.D4.chance_not
#print axioms SemanticD4Core.D4.chance_union
#print axioms SemanticD4Core.D4.chance_or
#print axioms SemanticD4Core.D4.iid_all
#print axioms SemanticD4Core.D4.iid_on
#print axioms SemanticD4Core.D4.scope_card
#print axioms SemanticD4Core.D4.uniform_width
#print axioms SemanticD4Core.D4.draw_card
#print axioms SemanticD4Core.D4.draw_pos
#print axioms SemanticD4Core.D4.panel_pos
#print axioms SemanticD4Core.D4.chance_sum
#print axioms SemanticD4Core.D4.fail_iff
#print axioms SemanticD4Core.D4.single_sat
#print axioms SemanticD4Core.D4.first_moment_unsat
#print axioms SemanticD4Core.D4.single_inside
#print axioms SemanticD4Core.D4.choose_ratio_le
#print axioms SemanticD4Core.D4.fixed_inside
#print axioms SemanticD4Core.D4.mon_top_product
#print axioms SemanticD4Core.D4.admits_display
#print axioms SemanticD4Core.D4.root_accounting_exists
#print axioms SemanticD4Core.D4.unsat_has_refutation
#print axioms SemanticD4Core.D4.weighted_nn
#print axioms SemanticD4Core.D4.half_tail
#print axioms SemanticD4Core.D4.weighted_avg
#print axioms SemanticD4Core.D4.weighted_split
#print axioms SemanticD4Core.D4.E4
#print axioms SemanticD4Core.D4.Arbor.closed
#print axioms SemanticD4Core.D4.Arbor.congr
#print axioms SemanticD4Core.D4.joined_parent
#print axioms SemanticD4Core.D4.joined_vars
#print axioms SemanticD4Core.D4.joined_side
#print axioms SemanticD4Core.D4.joined_union
#print axioms SemanticD4Core.D4.joined_reads
#print axioms SemanticD4Core.D4.variable_hit
#print axioms SemanticD4Core.D4.parent_hit
#print axioms SemanticD4Core.D4.Arbor.nonempty
#print axioms SemanticD4Core.D4.links_bound
#print axioms SemanticD4Core.D4.joined_bound
#print axioms SemanticD4Core.D4.Likely.inter
#print axioms SemanticD4Core.D4.Likely.transfer
#print axioms SemanticD4Core.D4.Likely.to_one
#print axioms SemanticD4Core.D4.census_whp
#print axioms SemanticD4Core.D4.linear_limit
#print axioms SemanticD4Core.D4.floor_limit
#print axioms SemanticD4Core.D4.small_log
#print axioms SemanticD4Core.D4.delta_pos
#print axioms SemanticD4Core.D4.rate_pos
#print axioms SemanticD4Core.D4.choose_tuning
#print axioms SemanticD4Core.D4.markov_gap
#print axioms SemanticD4Core.D4.bdry_of_split
#print axioms SemanticD4Core.D4.connected_witness_reduction
#print axioms SemanticD4Core.D4.connected_harris
#print axioms SemanticD4Core.D4.safe_fraction
#print axioms SemanticD4Core.D4.cnf_size_from_risk

#print axioms MultiOrder.functional_mon
#print axioms MultiOrder.functional_low
#print axioms MultiOrder.functional_one
#print axioms MultiOrder.dual_pairing
#print axioms MultiOrder.parity_vanish
#print axioms MultiOrder.lower_parity
#print axioms MultiOrder.nots_degree
#print axioms MultiOrder.functional_kill
#print axioms MultiOrder.falsity_eq
#print axioms MultiOrder.smallRep.degree
#print axioms MultiOrder.mon_prod
#print axioms MultiOrder.match_bit
#print axioms MultiOrder.point_expansion
#print axioms MultiOrder.small_restriction
#print axioms MultiOrder.dual_poly_degree_drop
#print axioms MultiOrder.column_mem
#print axioms MultiOrder.rk_le
#print axioms MultiOrder.rk_zero
#print axioms MultiOrder.rk_add
#print axioms MultiOrder.rk_sum
#print axioms MultiOrder.rk_scale
#print axioms MultiOrder.rk_factored
#print axioms MultiOrder.rk_factored_mul
#print axioms MultiOrder.diff_identity
#print axioms MultiOrder.eq_rank_lower
#print axioms MultiOrder.rank_eq_monomial
#print axioms MultiOrder.cell_pin
#print axioms MultiOrder.mask_monomial
#print axioms MultiOrder.mask_rank_upper
#print axioms MultiOrder.eq_mask_ranks
#print axioms MultiOrder.lower_median
#print axioms MultiOrder.Pool.sub_refl
#print axioms MultiOrder.Pool.Sub.trans
#print axioms MultiOrder.Pool.Sub.own
#print axioms MultiOrder.Pool.Separated.sub
#print axioms MultiOrder.Pool.split_pool
#print axioms MultiOrder.Pool.advance
#print axioms MultiOrder.Pool.halve_size
#print axioms MultiOrder.Pool.refine_pools
#print axioms MultiOrder.Pool.initial_split
#print axioms MultiOrder.block_medians
#print axioms MultiOrder.Program.positive
#print axioms MultiOrder.Program.eval_symbolic
#print axioms MultiOrder.Program.eval_poly
#print axioms MultiOrder.Program.run_append
#print axioms MultiOrder.Program.run_congr
#print axioms MultiOrder.Program.index_early
#print axioms MultiOrder.Program.index_late
#print axioms MultiOrder.Program.factor_forward
#print axioms MultiOrder.Program.factor
#print axioms MultiOrder.roabp_transfer
#print axioms MultiOrder.forward_of_placement
#print axioms MultiOrder.localCut_of_placement
#print axioms MultiOrder.Certificate.pointwise
#print axioms MultiOrder.Certificate.table_identity
#print axioms MultiOrder.Certificate.ips_width_lower
#print axioms MultiOrder.finite_multiorder_bridge
#print axioms MultiOrder.power_lower
#print axioms MultiOrder.eventual_parameters
#print axioms MultiOrder.random_placement_bound

set_option format.width 500
open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[``SemanticD4Core.hilbert_ratio_mono,
    ``SemanticD4Core.product_approximator,
    ``SemanticD4Core.D4.axiom_annihilation,
    ``SemanticD4Core.D4.circuit_size_from_rank,
    ``SemanticD4Core.D4.cnf_size_from_safe,
    ``SemanticD4Core.D4.coherence,
    ``SemanticD4Core.D4.coherent_standard,
    ``SemanticD4Core.D4.common_multiplier,
    ``SemanticD4Core.D4.degree_preserved,
    ``SemanticD4Core.D4.degree_soundness,
    ``SemanticD4Core.D4.empty_support_fixed,
    ``SemanticD4Core.D4.empty_support_independent,
    ``SemanticD4Core.D4.empty_support_rank,
    ``SemanticD4Core.D4.error_estimate,
    ``SemanticD4Core.D4.falsity_zero_iff,
    ``SemanticD4Core.D4.kernel_bound,
    ``SemanticD4Core.D4.mon_independent,
    ``SemanticD4Core.D4.multiplication_closure,
    ``SemanticD4Core.D4.multiplication_lift,
    ``SemanticD4Core.D4.normal_unique,
    ``SemanticD4Core.D4.odd_multiplicity,
    ``SemanticD4Core.D4.ordinary_cnf_pseudo_reduction,
    ``SemanticD4Core.D4.pair_cancel,
    ``SemanticD4Core.D4.positive_rank_soundness,
    ``SemanticD4Core.D4.restricted_rank_bound,
    ``SemanticD4Core.D4.scaled_degree,
    ``SemanticD4Core.D4.semantic_identity,
    ``SemanticD4Core.D4.simultaneous_approximants,
    ``SemanticD4Core.D4.size_from_rank,
    ``SemanticD4Core.D4.small_supports,
    ``SemanticD4Core.D4.supp_empty,
    ``SemanticD4Core.D4.support_absorption,
    ``SemanticD4Core.D4.top_le_size,
    ``SemanticD4Core.D4.mon_mul,
    ``SemanticD4Core.D4.Xmon,
    ``SemanticD4Core.D4.NF_on_mon,
    ``SemanticD4Core.D4.NF_spec,
    ``SemanticD4Core.D4.NF_zero,
    ``SemanticD4Core.D4.normal_local,
    ``SemanticD4Core.D4.common_normal_form,
    ``SemanticD4Core.D4.taut_zero,
    ``SemanticD4Core.D4.width_degree,
    ``SemanticD4Core.D4.lift_mon,
    ``SemanticD4Core.D4.pull_kill,
    ``SemanticD4Core.D4.pull_ideal,
    ``SemanticD4Core.D4.simulate,
    ``SemanticD4Core.product_approximator_factored,
    ``SemanticD4Core.D4.ind_nn,
    ``SemanticD4Core.D4.ind_le,
    ``SemanticD4Core.D4.ind_true,
    ``SemanticD4Core.D4.ind_false,
    ``SemanticD4Core.D4.ind_and,
    ``SemanticD4Core.D4.avg_ind,
    ``SemanticD4Core.D4.avg_le,
    ``SemanticD4Core.D4.avg_add,
    ``SemanticD4Core.D4.avg_sub,
    ``SemanticD4Core.D4.avg_const,
    ``SemanticD4Core.D4.avg_mul,
    ``SemanticD4Core.D4.avg_sum,
    ``SemanticD4Core.D4.finite_markov,
    ``SemanticD4Core.D4.avg_refresh,
    ``SemanticD4Core.D4.avg_independent,
    ``SemanticD4Core.D4.cycleAt_nn,
    ``SemanticD4Core.D4.cycle_mean,
    ``SemanticD4Core.D4.E2,
    ``SemanticD4Core.D4.density_one,
    ``SemanticD4Core.D4.R_ge,
    ``SemanticD4Core.D4.cutoff_eventually,
    ``SemanticD4Core.D4.cutoff_bound,
    ``SemanticD4Core.D4.head_bound,
    ``SemanticD4Core.D4.E3,
    ``SemanticD4Core.D4.eventual_budget,
    ``SemanticD4Core.D4.typical_score,
    ``SemanticD4Core.D4.floor_ratio,
    ``SemanticD4Core.D4.score_ratio,
    ``SemanticD4Core.D4.exponent_pos,
    ``SemanticD4Core.D4.exponent_gap,
    ``SemanticD4Core.D4.score_exponential,
    ``SemanticD4Core.D4.weight_nn,
    ``SemanticD4Core.D4.bern_nn,
    ``SemanticD4Core.D4.bern_mgf,
    ``SemanticD4Core.D4.weight_sum,
    ``SemanticD4Core.D4.weight_pair,
    ``SemanticD4Core.D4.harris_pair,
    ``SemanticD4Core.D4.harris_decreasing_prod,
    ``SemanticD4Core.D4.exp_neg_two_le,
    ``SemanticD4Core.D4.bern_cover,
    ``SemanticD4Core.D4.bern_avoid,
    ``SemanticD4Core.D4.factor_range,
    ``SemanticD4Core.D4.rate_negative,
    ``SemanticD4Core.D4.first_moment_limit,
    ``SemanticD4Core.D4.eventually_radius,
    ``SemanticD4Core.D4.expansion_whp,
    ``SemanticD4Core.D4.unsat_and_expansion,
    ``SemanticD4Core.D4.typical_large,
    ``SemanticD4Core.D4.main_random_lcnf,
    ``SemanticD4Core.D4.threshold_three,
    ``SemanticD4Core.D4.random_3cnf_w2,
    ``SemanticD4Core.D4.mem_sets,
    ``SemanticD4Core.D4.sets_card,
    ``SemanticD4Core.D4.countZ_nn,
    ``SemanticD4Core.D4.mean_bound,
    ``SemanticD4Core.D4.variance_sum,
    ``SemanticD4Core.D4.pair_count,
    ``SemanticD4Core.D4.covariance_join,
    ``SemanticD4Core.D4.pairs_estimate,
    ``SemanticD4Core.D4.variance_bound,
    ``SemanticD4Core.D4.count_failure,
    ``SemanticD4Core.D4.incidence_count,
    ``SemanticD4Core.D4.small_neighborhood,
    ``SemanticD4Core.D4.choose_exp,
    ``SemanticD4Core.D4.census_estimate,
    ``SemanticD4Core.D4.census_base_ge,
    ``SemanticD4Core.D4.deficit_estimate,
    ``SemanticD4Core.D4.gamma_range,
    ``SemanticD4Core.D4.expansion_at_size,
    ``SemanticD4Core.D4.expansion_failure_bound,
    ``SemanticD4Core.D4.freq_antitone,
    ``SemanticD4Core.D4.bern_layer_le,
    ``SemanticD4Core.D4.two_exp_small,
    ``SemanticD4Core.D4.prefix_tail,
    ``SemanticD4Core.D4.monotone_prefix_extraction,
    ``SemanticD4Core.D4.risk_sum,
    ``SemanticD4Core.D4.single_risk,
    ``SemanticD4Core.D4.short_boundary,
    ``SemanticD4Core.D4.short_risk,
    ``SemanticD4Core.D4.short_sum,
    ``SemanticD4Core.D4.long_exponent,
    ``SemanticD4Core.D4.long_risk,
    ``SemanticD4Core.D4.long_sum,
    ``SemanticD4Core.D4.loss_exact,
    ``SemanticD4Core.D4.risk_bound,
    ``SemanticD4Core.D4.chance_nn,
    ``SemanticD4Core.D4.chance_le,
    ``SemanticD4Core.D4.chance_eq,
    ``SemanticD4Core.D4.chance_not,
    ``SemanticD4Core.D4.chance_union,
    ``SemanticD4Core.D4.chance_or,
    ``SemanticD4Core.D4.iid_all,
    ``SemanticD4Core.D4.iid_on,
    ``SemanticD4Core.D4.scope_card,
    ``SemanticD4Core.D4.uniform_width,
    ``SemanticD4Core.D4.draw_card,
    ``SemanticD4Core.D4.draw_pos,
    ``SemanticD4Core.D4.panel_pos,
    ``SemanticD4Core.D4.chance_sum,
    ``SemanticD4Core.D4.fail_iff,
    ``SemanticD4Core.D4.single_sat,
    ``SemanticD4Core.D4.first_moment_unsat,
    ``SemanticD4Core.D4.single_inside,
    ``SemanticD4Core.D4.choose_ratio_le,
    ``SemanticD4Core.D4.fixed_inside,
    ``SemanticD4Core.D4.mon_top_product,
    ``SemanticD4Core.D4.admits_display,
    ``SemanticD4Core.D4.root_accounting_exists,
    ``SemanticD4Core.D4.unsat_has_refutation,
    ``SemanticD4Core.D4.weighted_nn,
    ``SemanticD4Core.D4.half_tail,
    ``SemanticD4Core.D4.weighted_avg,
    ``SemanticD4Core.D4.weighted_split,
    ``SemanticD4Core.D4.E4,
    ``SemanticD4Core.D4.Arbor.closed,
    ``SemanticD4Core.D4.Arbor.congr,
    ``SemanticD4Core.D4.joined_parent,
    ``SemanticD4Core.D4.joined_vars,
    ``SemanticD4Core.D4.joined_side,
    ``SemanticD4Core.D4.joined_union,
    ``SemanticD4Core.D4.joined_reads,
    ``SemanticD4Core.D4.variable_hit,
    ``SemanticD4Core.D4.parent_hit,
    ``SemanticD4Core.D4.Arbor.nonempty,
    ``SemanticD4Core.D4.links_bound,
    ``SemanticD4Core.D4.joined_bound,
    ``SemanticD4Core.D4.Likely.inter,
    ``SemanticD4Core.D4.Likely.transfer,
    ``SemanticD4Core.D4.Likely.to_one,
    ``SemanticD4Core.D4.census_whp,
    ``SemanticD4Core.D4.linear_limit,
    ``SemanticD4Core.D4.floor_limit,
    ``SemanticD4Core.D4.small_log,
    ``SemanticD4Core.D4.delta_pos,
    ``SemanticD4Core.D4.rate_pos,
    ``SemanticD4Core.D4.choose_tuning,
    ``SemanticD4Core.D4.markov_gap,
    ``SemanticD4Core.D4.bdry_of_split,
    ``SemanticD4Core.D4.connected_witness_reduction,
    ``SemanticD4Core.D4.connected_harris,
    ``SemanticD4Core.D4.safe_fraction,
    ``SemanticD4Core.D4.cnf_size_from_risk,
    ``MultiOrder.functional_mon,
    ``MultiOrder.functional_low,
    ``MultiOrder.functional_one,
    ``MultiOrder.dual_pairing,
    ``MultiOrder.parity_vanish,
    ``MultiOrder.lower_parity,
    ``MultiOrder.nots_degree,
    ``MultiOrder.functional_kill,
    ``MultiOrder.falsity_eq,
    ``MultiOrder.smallRep.degree,
    ``MultiOrder.mon_prod,
    ``MultiOrder.match_bit,
    ``MultiOrder.point_expansion,
    ``MultiOrder.small_restriction,
    ``MultiOrder.dual_poly_degree_drop,
    ``MultiOrder.column_mem,
    ``MultiOrder.rk_le,
    ``MultiOrder.rk_zero,
    ``MultiOrder.rk_add,
    ``MultiOrder.rk_sum,
    ``MultiOrder.rk_scale,
    ``MultiOrder.rk_factored,
    ``MultiOrder.rk_factored_mul,
    ``MultiOrder.diff_identity,
    ``MultiOrder.eq_rank_lower,
    ``MultiOrder.rank_eq_monomial,
    ``MultiOrder.cell_pin,
    ``MultiOrder.mask_monomial,
    ``MultiOrder.mask_rank_upper,
    ``MultiOrder.eq_mask_ranks,
    ``MultiOrder.lower_median,
    ``MultiOrder.Pool.sub_refl,
    ``MultiOrder.Pool.Sub.trans,
    ``MultiOrder.Pool.Sub.own,
    ``MultiOrder.Pool.Separated.sub,
    ``MultiOrder.Pool.split_pool,
    ``MultiOrder.Pool.advance,
    ``MultiOrder.Pool.halve_size,
    ``MultiOrder.Pool.refine_pools,
    ``MultiOrder.Pool.initial_split,
    ``MultiOrder.block_medians,
    ``MultiOrder.Program.positive,
    ``MultiOrder.Program.eval_symbolic,
    ``MultiOrder.Program.eval_poly,
    ``MultiOrder.Program.run_append,
    ``MultiOrder.Program.run_congr,
    ``MultiOrder.Program.index_early,
    ``MultiOrder.Program.index_late,
    ``MultiOrder.Program.factor_forward,
    ``MultiOrder.Program.factor,
    ``MultiOrder.roabp_transfer,
    ``MultiOrder.forward_of_placement,
    ``MultiOrder.localCut_of_placement,
    ``MultiOrder.Certificate.pointwise,
    ``MultiOrder.Certificate.table_identity,
    ``MultiOrder.Certificate.ips_width_lower,
    ``MultiOrder.finite_multiorder_bridge,
    ``MultiOrder.power_lower,
    ``MultiOrder.eventual_parameters,
    ``MultiOrder.random_placement_bound]
  let required := #[``MultiOrder.Lift.virtual_and_physical_lift,
    ``MultiOrder.Lift.main_multiorder_roabp_ips, ``MultiOrder.Lift.Outcome,
    ``MultiOrder.Lift.size_bounds, ``MultiOrder.Lift.all_lists]
  let h := (← getEnv).header
  let mut seen : NameSet := {}
  let mut allNames : Array Name := #[]
  for i in [:h.modules.size] do
    let mod := h.modules[i]!.module
    if [`SemanticD4Core,`SemanticD4,`MultiOrder].any (fun root => root.isPrefixOf mod) then
      for c in h.moduleData[i]!.constNames do
        unless seen.contains c do
          allNames := allNames.push c
          seen := seen.insert c
  for decl in targets ++ required do
    unless seen.contains decl do
      throwError "Target missing from project: {decl}"
  -- The first 249 directives preserve the original A transcript. Run the
  -- same Lean command on every additional kernel declaration in sorted order.
  for decl in allNames.qsort Name.lt do
    unless targets.contains decl do
      elabCommand (← `(#print axioms $(mkIdent decl)))
    let used ← collectAxioms decl
    for dep in used do
      unless allowed.contains dep do
        throwError "Unapproved dependency {dep} used by {decl}"


open SemanticD4Core in
example {n j k : ℕ} (a : BoolFn n) (hjk : j ≤ k) (hkn : k ≤ n) :
    (Module.finrank (ZMod 2) (mulSubspace a (degLe n j)) : ℚ) / H n j ≥
    (Module.finrank (ZMod 2) (mulSubspace a (degLe n k)) : ℚ) / H n k :=
  hilbert_ratio_mono a hjk hkn

open SemanticD4Core in
example {m n w k : ℕ} (hw : 1 ≤ w) (hwk : w ≤ k) (hkn : k ≤ n)
    (r : ℕ) (g : Fin m → BoolFn n) (hg : ∀ i, g i ∈ degLe n w) :
    let T := ∏ i, g i
    ∃ a ∈ degLe n (r * w), a * T = T ∧
      (Module.finrank (ZMod 2) (mulSubspace (T + a) (degLe n k)) : ℝ) ≤
        (H n k : ℝ) * (1 - (H n (k - w) : ℝ) / (2 * H n k)) ^ r :=
  product_approximator hw hwk hkn r g hg

/-! Independent checks of the main map domains and numerical inequalities. -/
open SemanticD4Core SemanticD4Core.D4
section
variable {n m w k d s K : ℕ} {F : Set (BoolFn n)} {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W]

example (π : Refutation n w F) (hF : ∀ p ∈ F, p ∈ degLe n d)
    (hw : 1 ≤ w) (hk : 2*w ≤ k) (r : ℕ) (hb : 3*(k + max d (r*w)) ≤ n)
    (R : degLe n (3*(k + max d (r*w))) →ₗ[ZMod 2] W)
    (hR : IsPseudoReduction n (3*(k + max d (r*w))) F R) :
    (2:ℝ) * topCount π * n.choose k * Real.exp (-(r / 4 : ℝ) * ((k:ℝ)/(2*n))^w) ≥
      (Module.finrank (ZMod 2)
        (R.comp (Submodule.inclusion (deg_mono (by omega : k ≤ 3*(k + max d (r*w)))))).range : ℝ) :=
  size_from_rank π hF hw hk r hb R hR

example (G : CNF n m) (c : ℝ) (h : Expands G s c)
    (hK : K+1 ≤ ⌊c * s / 2⌋₊) (hw : ∀ u, (G u).vars.card ≤ K) :
    IsPseudoReduction n K (axiomsOf G) (reduction G s K) :=
  ordinary_cnf_pseudo_reduction h hK hw

example (G : CNF n m) (hk : k ≤ K) :
    (safeLevel G s k).card ≤ Module.finrank (ZMod 2)
      ((reduction G s K).comp (Submodule.inclusion (deg_mono hk))).range :=
  empty_support_rank G s hk
end


/- Full statements elaborated against the public API, including the exact finite
law and the order of the quantifiers (one c for all dimensions and proofs). -/
section
open SemanticD4Core SemanticD4Core.D4 Filter Topology
example {ℓ : ℕ} {α : ℝ} (hl : 3 ≤ ℓ)
    (ha : Real.log 2 / (-Real.log (1-1/(2:ℝ)^ℓ)) < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      chance (fun z : Panel n ⌊α*n⌋₊ ℓ =>
        (¬∃ x : Cube n, ∀ i, falsity (formula z i) x = 0) ∧
        ∀ π : Refutation n (ℓ-1) (axiomsOf (formula z)),
          (2:ℝ)^(c*n) ≤ (topCount π:ℝ) ∧
          ∀ roots : RootAccounting π, topCount π ≤ roots.size)) atTop (𝓝 1) :=
  main_random_lcnf hl ha

example {α : ℝ} (ha : Real.log 2 / Real.log (8/7) < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      chance (fun z : Panel n ⌊α*n⌋₊ 3 =>
        Unsat (formula z) ∧ ∀ π : Refutation n 2 (axiomsOf (formula z)),
          (2:ℝ)^(c*n) ≤ (topCount π:ℝ) ∧
          ∀ roots : RootAccounting π, topCount π ≤ roots.size)) atTop (𝓝 1) :=
  random_3cnf_w2 ha
end
