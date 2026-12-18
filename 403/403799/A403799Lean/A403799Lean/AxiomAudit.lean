import A403799Lean.Tabu
import A403799Lean.PackingGuards
import A403799Lean.AxisKeys
import A403799Lean.PaschCount
import A403799Lean.ClassKeys
import A403799Lean.GraphRun
import A403799Lean.Callback
import A403799Lean.STSCheck
import A403799Lean.Truncation
import A403799Lean.Pasch
import A403799Lean.Main
import A403799Lean.PackingCounts

/-! Check the public results and intermediate mathematical reductions. -/

-- Alternating
#print axioms A403799.MatchingOn.remove
#print axioms A403799.extract_ring
#print axioms A403799.alternating_cycles
#print axioms A403799.cycle_shapes

-- AxisKeys
#print axioms A403799.axes_iff
#print axioms A403799.oriented_key
#print axioms A403799.grid_key_iff

-- BatchGate
#print axioms A403799.strengthen_peels
#print axioms A403799.mask_projection
#print axioms A403799.fast_projection
#print axioms A403799.paid_sums

-- Callback
#print axioms A403799.Count.trace_exists
#print axioms A403799.Count.trace_exact
#print axioms A403799.Count.callback_count

-- Canonical
#print axioms A403799.triple_order
#print axioms A403799.key_injective
#print axioms A403799.best_exists
#print axioms A403799.copies_relabel
#print axioms A403799.same_minimum
#print axioms A403799.key_iff_iso
#print axioms A403799.best_count
#print axioms A403799.canonical_mass

-- Catalogue
#print axioms A403799.partial_of_subset
#print axioms A403799.family_trans
#print axioms A403799.seed_projection
#print axioms A403799.forced_projection
#print axioms A403799.catalogue_complete

-- Cherries
#print axioms A403799.support_pair
#print axioms A403799.Repeat.restrict
#print axioms A403799.triangles_linear
#print axioms A403799.incident_repeat
#print axioms A403799.base_isolated

-- ClassKeys
#print axioms A403799.mask_bit
#print axioms A403799.faceMask_inj
#print axioms A403799.sortedCodes_inj
#print axioms A403799.classCode_inj
#print axioms A403799.family_undo
#print axioms A403799.class_key_move
#print axioms A403799.least_key_exists
#print axioms A403799.extraPool_seventh
#print axioms A403799.seventh_key_exists
#print axioms A403799.skip_larger_type
#print axioms A403799.class_key_iff_iso
#print axioms A403799.class_reps_unique

-- ClassPairs
#print axioms A403799.cover_inter
#print axioms A403799.zero_degree
#print axioms A403799.zero_row
#print axioms A403799.zero_col
#print axioms A403799.fiber_matching
#print axioms A403799.pair_types

-- ColorClasses
#print axioms A403799.erase_injective
#print axioms A403799.repeat_unique
#print axioms A403799.extend_four
#print axioms A403799.Repeat.mono
#print axioms A403799.unique_on_small

-- Compact
#print axioms A403799.raw_star
#print axioms A403799.centered_all
#print axioms A403799.role_unique
#print axioms A403799.token_correct
#print axioms A403799.token_onto
#print axioms A403799.within_board
#print axioms A403799.compressed_branch

-- Components
#print axioms A403799.alone_base
#print axioms A403799.alone_outside
#print axioms A403799.arms_incident
#print axioms A403799.absent_disjoint
#print axioms A403799.alone_disjoint
#print axioms A403799.outside_not_base
#print axioms A403799.base_inj
#print axioms A403799.component_cover

-- Counting
#print axioms A403799.packed_edges
#print axioms A403799.packing_bound
#print axioms A403799.extension_count

-- Crossings
#print axioms A403799.straight_hit
#print axioms A403799.crossing_iff
#print axioms A403799.two_updates

-- Decomposition
#print axioms A403799.base_facts
#print axioms A403799.base_missing
#print axioms A403799.center_disjoint
#print axioms A403799.triangle_disjoint
#print axioms A403799.sum_centers
#print axioms A403799.sum_col_centers
#print axioms A403799.outside_total
#print axioms A403799.local_contribution
#print axioms A403799.decomposition

-- Definitions
#print axioms A403799.palette_mono
#print axioms A403799.some_palette
#print axioms A403799.le_iff
#print axioms A403799.exact_value
#print axioms A403799.four_bound

-- EqualityCase
#print axioms A403799.tight_vertex
#print axioms A403799.tight_base
#print axioms A403799.tight_equation
#print axioms A403799.missing_total
#print axioms A403799.spare_total
#print axioms A403799.thirteen

-- Equivariance
#print axioms A403799.push_valid
#print axioms A403799.push_local
#print axioms A403799.push_deg
#print axioms A403799.push_support
#print axioms A403799.push_centers
#print axioms A403799.push_arms
#print axioms A403799.push_packed
#print axioms A403799.push_classes
#print axioms A403799.push_triangles

-- ExactCover
#print axioms A403799.pivot
#print axioms A403799.compact_injective
#print axioms A403799.nonfull
#print axioms A403799.zero_missing
#print axioms A403799.exact_columns
#print axioms A403799.column_nonempty
#print axioms A403799.star_cost
#print axioms A403799.budget_prune
#print axioms A403799.reconstruction
#print axioms A403799.all_lifts

-- Exceptional
#print axioms A403799.local_star
#print axioms A403799.extra_sum
#print axioms A403799.star_limits
#print axioms A403799.mixed_of_single
#print axioms A403799.remainder_five
#print axioms A403799.geometry31

-- FastRows
#print axioms A403799.within_packed
#print axioms A403799.packed_inside_card
#print axioms A403799.active_subset
#print axioms A403799.own_projection
#print axioms A403799.arm_card_raw
#print axioms A403799.tail_projection
#print axioms A403799.regular_projection
#print axioms A403799.shape_projection

-- Fifteen
#print axioms A403799.base_sum
#print axioms A403799.mark_exists
#print axioms A403799.mark_le
#print axioms A403799.row_budget
#print axioms A403799.totals
#print axioms A403799.case_bounds
#print axioms A403799.max_defect

-- Filter30
#print axioms A403799.ordinary_profile
#print axioms A403799.filter30
#print axioms A403799.block_unique
#print axioms A403799.lane

-- Filter31
#print axioms A403799.no_excess
#print axioms A403799.cases31
#print axioms A403799.filter31

-- FivePoints
#print axioms A403799.triple_in
#print axioms A403799.five_points
#print axioms A403799.no_outside_pair
#print axioms A403799.free_size
#print axioms A403799.base_free

-- Fork
#print axioms A403799.fork_swap
#print axioms A403799.fork_exists
#print axioms A403799.event_data
#print axioms A403799.partner

-- Fourteen
#print axioms A403799.arm_mem
#print axioms A403799.arms_size
#print axioms A403799.arm_partition
#print axioms A403799.count310

-- GeneratedRows
#print axioms A403799.bottom_count
#print axioms A403799.raw_costs
#print axioms A403799.erase_parts
#print axioms A403799.footprint_eq
#print axioms A403799.raw_partition
#print axioms A403799.centre_in
#print axioms A403799.legal_projection
#print axioms A403799.generated_rows

-- GraphRun
#print axioms A403799.Count.eval_shift
#print axioms A403799.Count.shift_entries
#print axioms A403799.Count.eval_path
#print axioms A403799.Count.eval_run
#print axioms A403799.Count.runs_agree
#print axioms A403799.Count.full_degree
#print axioms A403799.Count.run_exists
#print axioms A403799.Count.verify_counts

-- Incidence
#print axioms A403799.local_pair
#print axioms A403799.degree_le
#print axioms A403799.centered_image
#print axioms A403799.centered_card
#print axioms A403799.degree_identity
#print axioms A403799.vertex_identity
#print axioms A403799.switch_count
#print axioms A403799.degree_sum
#print axioms A403799.color_identity

-- Independence
#print axioms A403799.Count.mem_sets
#print axioms A403799.Count.free_sub
#print axioms A403799.Count.deletion
#print axioms A403799.Count.factor
#print axioms A403799.Count.empty
#print axioms A403799.Count.complete

-- Lift
#print axioms A403799.raw_write
#print axioms A403799.decoder_hit
#print axioms A403799.bottom_hit
#print axioms A403799.decode_restores
#print axioms A403799.decode_passes

-- LinkSeed
#print axioms A403799.push_outside
#print axioms A403799.second_seed

-- Links
#print axioms A403799.mate_of_unique
#print axioms A403799.root_mates
#print axioms A403799.link_types

-- LowDegree
#print axioms A403799.Count.parity
#print axioms A403799.Count.cut_size
#print axioms A403799.Count.connected_erase
#print axioms A403799.Count.drop_neighbor

-- LowerBounds
#print axioms A403799.star_mem
#print axioms A403799.star_card
#print axioms A403799.center_fields
#print axioms A403799.center_cherry
#print axioms A403799.missing_base
#print axioms A403799.pair_in_star
#print axioms A403799.two_centers
#print axioms A403799.linear_lower
#print axioms A403799.nine_to_twelve

-- Main
#print axioms A403799.completion
#print axioms A403799.sts_branch
#print axioms A403799.lower14
#print axioms A403799.on_interval
#print axioms A403799.twelve_terms

-- MatrixSeeds
#print axioms A403799.axis_labels
#print axioms A403799.line_transport
#print axioms A403799.row_size5
#print axioms A403799.normalize_pair

-- Orbits
#print axioms A403799.fibre_size
#print axioms A403799.orbit_formula
#print axioms A403799.accepted_count
#print axioms A403799.labelled_mass

-- OrderExists
#print axioms A403799.map_triple
#print axioms A403799.third_relabel
#print axioms A403799.forced_unique
#print axioms A403799.swap_forced
#print axioms A403799.prefix_step
#print axioms A403799.ordered_copy

-- Ordered
#print axioms A403799.order_candidates

-- OrdinaryBlocks
#print axioms A403799.own_unique
#print axioms A403799.own_fan
#print axioms A403799.own_mix
#print axioms A403799.group_blocks
#print axioms A403799.three_blocks
#print axioms A403799.active_mem
#print axioms A403799.partition_bound
#print axioms A403799.fast_threshold

-- PackingCounts
#print axioms A403799.Count.conflict_sym
#print axioms A403799.Count.conflict_irr
#print axioms A403799.Count.packing_iff
#print axioms A403799.Count.by_size

-- ParallelClasses
#print axioms A403799.arm_cover_size
#print axioms A403799.parallel_cover
#print axioms A403799.arm_unique
#print axioms A403799.arm_exists
#print axioms A403799.extra_count
#print axioms A403799.seven_bound

-- Pasch
#print axioms A403799.distinct_crossings
#print axioms A403799.event_undo
#print axioms A403799.increment_move
#print axioms A403799.mem_increments
#print axioms A403799.pasch_invariant
#print axioms A403799.order_iff
#print axioms A403799.sts_order_count

-- PaschCount
#print axioms A403799.skipped_pair
#print axioms A403799.update_iff
#print axioms A403799.scores_iff
#print axioms A403799.scored_iff
#print axioms A403799.completion_scores

-- Paths
#print axioms A403799.Count.reduced
#print axioms A403799.Count.rest_eq
#print axioms A403799.Count.path_value
#print axioms A403799.Count.cycle_value

-- Peeling
#print axioms A403799.mem_remaining
#print axioms A403799.peel_cover
#print axioms A403799.image_cover

-- Records
#print axioms A403799.emitted_decode
#print axioms A403799.emitted_collision
#print axioms A403799.new_class
#print axioms A403799.added_projection
#print axioms A403799.records_catalogue

-- Relabel
#print axioms A403799.transport_trans
#print axioms A403799.transport_undo
#print axioms A403799.relabel_trans
#print axioms A403799.relabel_undo
#print axioms A403799.sts_collision
#print axioms A403799.family_collision
#print axioms A403799.extend_relabel
#print axioms A403799.key_exact
#print axioms A403799.project_masks

-- Reorder
#print axioms A403799.writes_permuted
#print axioms A403799.permuted_hit
#print axioms A403799.permuted_passes

-- RootTransfer
#print axioms A403799.restrict_perm
#print axioms A403799.root_transfer

-- RootedSearch
#print axioms A403799.outside_free
#print axioms A403799.center_inner
#print axioms A403799.last_edge
#print axioms A403799.tail_size
#print axioms A403799.tail_eq
#print axioms A403799.tail_reduction
#print axioms A403799.tail14
#print axioms A403799.rooted_projection

-- RowParts
#print axioms A403799.positive_missing
#print axioms A403799.block_size
#print axioms A403799.region_total
#print axioms A403799.row_partition

-- RowPrefix
#print axioms A403799.within_row
#print axioms A403799.prefix_projection

-- STSCheck
#print axioms A403799.same_block
#print axioms A403799.third_completion
#print axioms A403799.stored_mass

-- SearchEnd
#print axioms A403799.clean_full
#print axioms A403799.ready_projection
#print axioms A403799.lifted_projection
#print axioms A403799.paid_projection
#print axioms A403799.lower15

-- SearchPacking
#print axioms A403799.parallel_projection
#print axioms A403799.fixed_blocks
#print axioms A403799.packed_all
#print axioms A403799.unused_projection
#print axioms A403799.pack_card
#print axioms A403799.packing_projection

-- Seventh
#print axioms A403799.saturated
#print axioms A403799.seventh

-- SmallValues
#print axioms A403799.pair_data
#print axioms A403799.cost_eq
#print axioms A403799.double_count
#print axioms A403799.endpoint_bound
#print axioms A403799.fibre_total
#print axioms A403799.affine_bound
#print axioms A403799.small_exclusions
#print axioms A403799.dp_bound
#print axioms A403799.dp_profile
#print axioms A403799.dp_exclusion

-- Steiner
#print axioms A403799.incident_triangle
#print axioms A403799.outside_parity
#print axioms A403799.outside_degrees
#print axioms A403799.rooted_of_twelve

-- Symmetry
#print axioms A403799.valid_rename
#print axioms A403799.representatives
#print axioms A403799.keep_key

-- ThirdTable
#print axioms A403799.third_size
#print axioms A403799.pair_covered
#print axioms A403799.triple_ne
#print axioms A403799.table_exists
#print axioms A403799.lookup_ne
#print axioms A403799.lookup_undo
#print axioms A403799.lookup_swap

-- Tomita
#print axioms A403799.Tomita.round_sound
#print axioms A403799.Tomita.prefix_colours
#print axioms A403799.Tomita.prefix_bound
#print axioms A403799.Tomita.visits
#print axioms A403799.packing_visited

-- TrianglePacking
#print axioms A403799.support_inj
#print axioms A403799.extra_packing
#print axioms A403799.split_packing
#print axioms A403799.tomita_bound

-- Truncation
#print axioms A403799.Count.low_coeff
#print axioms A403799.Count.truncated_packings

-- UpperBounds
#print axioms A403799.passes_iff
#print axioms A403799.upper
#print axioms A403799.small_lower
#print axioms A403799.small_exact
#print axioms A403799.cyclic_cancel
#print axioms A403799.midpoint_obstruction
#print axioms A403799.midpoint_incident

-- Verification
#print axioms A403799.class_count
#print axioms A403799.anchors
#print axioms A403799.isolated_projection
#print axioms A403799.bases_projection
#print axioms A403799.arms_projection
#print axioms A403799.projection15
#print axioms A403799.distinct_rows
#print axioms A403799.restores_self
#print axioms A403799.compatible_iff_edge_disjoint
#print axioms A403799.mask_tests
#print axioms A403799.extraPool_by_edges
#print axioms A403799.incident_capacity
#print axioms A403799.block_size_three
#print axioms A403799.packing_linear
#print axioms A403799.packing_capacity
#print axioms A403799.five_union
#print axioms A403799.within_five_le_two
#print axioms A403799.batch_capacity
#print axioms A403799.paid_sorted_break
#print axioms A403799.paid_column_break
#print axioms A403799.split_occurrences
#print axioms A403799.update_occurrences
#print axioms A403799.update_distinct
#print axioms A403799.untouched
#print axioms A403799.update_energy
#print axioms A403799.energy_zero_iff
#print axioms A403799.zero_after_move
#print axioms A403799.Count.connected_degree_pos
#print axioms A403799.Count.connected_pair_complete
#print axioms A403799.Count.regular_of_min_ne_one
