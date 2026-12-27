module

import TTOrder

/-! Statements and transitive dependencies of the exported theorems. -/

-- TTOrder.Basic
#check TTOrder.hasOrder_mono
#print axioms TTOrder.hasOrder_mono

-- TTOrder.Cuts
#check TTOrder.cutRank_compl
#print axioms TTOrder.cutRank_compl
#check TTOrder.cutRank_empty_le_one
#print axioms TTOrder.cutRank_empty_le_one
#check TTOrder.cutRank_univ_le_one
#print axioms TTOrder.cutRank_univ_le_one
#check TTOrder.cutRank_zero
#print axioms TTOrder.cutRank_zero

-- TTOrder.Minors
#check TTOrder.row_basis
#print axioms TTOrder.row_basis
#check TTOrder.rank_minor
#print axioms TTOrder.rank_minor
#check TTOrder.matrix_rank_map
#print axioms TTOrder.matrix_rank_map
#check TTOrder.cutRank_map
#print axioms TTOrder.cutRank_map

-- TTOrder.Contraction
#check TTOrder.contracted_eq_mul
#print axioms TTOrder.contracted_eq_mul
#check TTOrder.contracted_rank_le
#print axioms TTOrder.contracted_rank_le
#check TTOrder.contracted_rank_le_map
#print axioms TTOrder.contracted_rank_le_map

-- TTOrder.Walk
#check TTOrder.prefix_mono
#print axioms TTOrder.prefix_mono
#check TTOrder.prefix_succ
#print axioms TTOrder.prefix_succ
#check TTOrder.Walk.last
#print axioms TTOrder.Walk.last
#check TTOrder.Walk.inside
#print axioms TTOrder.Walk.inside
#check TTOrder.Walk.mem
#print axioms TTOrder.Walk.mem
#check TTOrder.walk_append
#print axioms TTOrder.walk_append
#check TTOrder.walk_split
#print axioms TTOrder.walk_split
#check TTOrder.prefix_filter_orig
#print axioms TTOrder.prefix_filter_orig
#check TTOrder.walk_project
#print axioms TTOrder.walk_project
#check TTOrder.walk_reverse
#print axioms TTOrder.walk_reverse
#check TTOrder.walk_univ_iff
#print axioms TTOrder.walk_univ_iff
#check TTOrder.reach_univ_iff
#print axioms TTOrder.reach_univ_iff
#check TTOrder.hasOrder_zero
#print axioms TTOrder.hasOrder_zero
#check TTOrder.hasOrder_of_card_le_one
#print axioms TTOrder.hasOrder_of_card_le_one

-- TTOrder.Train
#check TTOrder.Train.run_congr
#print axioms TTOrder.Train.run_congr
#check TTOrder.Train.factor
#print axioms TTOrder.Train.factor
#check TTOrder.Train.cutRank_le_bond
#print axioms TTOrder.Train.cutRank_le_bond

-- TTOrder.TT
#check TTOrder.fill_addCell
#print axioms TTOrder.fill_addCell
#check TTOrder.cutRank_pos
#print axioms TTOrder.cutRank_pos
#check TTOrder.row_expansion
#print axioms TTOrder.row_expansion
#check TTOrder.exact_bonds
#print axioms TTOrder.exact_bonds
#check TTOrder.Train.zeros_bond
#print axioms TTOrder.Train.zeros_bond
#check TTOrder.Train.zeros_eval
#print axioms TTOrder.Train.zeros_eval
#check TTOrder.verify_reconstruct
#print axioms TTOrder.verify_reconstruct

-- TTOrder.Rows
#check TTOrder.extend_row
#print axioms TTOrder.extend_row
#check TTOrder.addCell_surjective
#print axioms TTOrder.addCell_surjective
#check TTOrder.extend_span
#print axioms TTOrder.extend_span
#check TTOrder.candidate_rank
#print axioms TTOrder.candidate_rank

-- TTOrder.Cost.Labels
#check TTOrder.padIndex_injective
#print axioms TTOrder.padIndex_injective
#check TTOrder.pad_apply
#print axioms TTOrder.pad_apply
#check TTOrder.pad_other
#print axioms TTOrder.pad_other

-- TTOrder.Cost.Padding
#check TTOrder.rank_add_identity
#print axioms TTOrder.rank_add_identity
#check TTOrder.rank_supported
#print axioms TTOrder.rank_supported
#check TTOrder.Padding.project
#print axioms TTOrder.Padding.project
#check TTOrder.Padding.combine
#print axioms TTOrder.Padding.combine
#check TTOrder.Padding.pad_support
#print axioms TTOrder.Padding.pad_support
#check TTOrder.Padding.pad_block
#print axioms TTOrder.Padding.pad_block
#check TTOrder.rank_pad
#print axioms TTOrder.rank_pad
#check TTOrder.rank_pad_prefix
#print axioms TTOrder.rank_pad_prefix
#check TTOrder.fits_pad
#print axioms TTOrder.fits_pad
#check TTOrder.hasOrder_pad
#print axioms TTOrder.hasOrder_pad

-- TTOrder.Cost.PadTrain
#check TTOrder.Train.Pad.bond_suffix
#print axioms TTOrder.Train.Pad.bond_suffix
#check TTOrder.Train.Pad.sum_oldRow
#print axioms TTOrder.Train.Pad.sum_oldRow
#check TTOrder.Train.Pad.step
#print axioms TTOrder.Train.Pad.step
#check TTOrder.Train.Pad.step_old
#print axioms TTOrder.Train.Pad.step_old
#check TTOrder.Train.Pad.step_fresh
#print axioms TTOrder.Train.Pad.step_fresh
#check TTOrder.Train.Pad.run_old
#print axioms TTOrder.Train.Pad.run_old
#check TTOrder.Train.Pad.support_old
#print axioms TTOrder.Train.Pad.support_old
#check TTOrder.Train.Pad.run_fresh
#print axioms TTOrder.Train.Pad.run_fresh
#check TTOrder.Train.Pad.eval_initial
#print axioms TTOrder.Train.Pad.eval_initial
#check TTOrder.Train.bond_pad
#print axioms TTOrder.Train.bond_pad
#check TTOrder.Train.bond_pad_internal
#print axioms TTOrder.Train.bond_pad_internal
#check TTOrder.Train.bond_pad_boundary
#print axioms TTOrder.Train.bond_pad_boundary
#check TTOrder.Train.bounded_pad
#print axioms TTOrder.Train.bounded_pad
#check TTOrder.Train.eval_pad
#print axioms TTOrder.Train.eval_pad

-- TTOrder.Upper.Project
#check TTOrder.leftWeights_self
#print axioms TTOrder.leftWeights_self
#check TTOrder.contraction_support
#print axioms TTOrder.contraction_support
#check TTOrder.project_support
#print axioms TTOrder.project_support
#check TTOrder.project_rank
#print axioms TTOrder.project_rank
#check TTOrder.evaluationRank_attained
#print axioms TTOrder.evaluationRank_attained
#check TTOrder.project_rank_map
#print axioms TTOrder.project_rank_map
#check TTOrder.project_walk
#print axioms TTOrder.project_walk
#check TTOrder.single_axis_projection
#print axioms TTOrder.single_axis_projection

-- TTOrder.Upper.Witness
#check TTOrder.small_witness
#print axioms TTOrder.small_witness
#check TTOrder.follows_iff
#print axioms TTOrder.follows_iff
#check TTOrder.Follows.requires_mem
#print axioms TTOrder.Follows.requires_mem
#check TTOrder.Follows.forced_mem
#print axioms TTOrder.Follows.forced_mem
#check TTOrder.maximal_cover
#print axioms TTOrder.maximal_cover
#check TTOrder.Follows.erase
#print axioms TTOrder.Follows.erase
#check TTOrder.implication_cube
#print axioms TTOrder.implication_cube
#check TTOrder.partialRank_sound
#print axioms TTOrder.partialRank_sound

-- TTOrder.Upper.Threshold
#check TTOrder.SoundTests.cap
#print axioms TTOrder.SoundTests.cap
#check TTOrder.LocalGain.cap
#print axioms TTOrder.LocalGain.cap
#check TTOrder.capped_equality
#print axioms TTOrder.capped_equality
#check TTOrder.small_witness_four
#print axioms TTOrder.small_witness_four
#check TTOrder.implication_cube_four
#print axioms TTOrder.implication_cube_four

-- TTOrder.Upper.Monotone
#check TTOrder.contracted_swap
#print axioms TTOrder.contracted_swap
#check TTOrder.contracted_enlarge_left
#print axioms TTOrder.contracted_enlarge_left
#check TTOrder.contracted_enlarge
#print axioms TTOrder.contracted_enlarge
#check TTOrder.rank_le_partialRank
#print axioms TTOrder.rank_le_partialRank
#check TTOrder.partialRank_attained
#print axioms TTOrder.partialRank_attained
#check TTOrder.partialRank_mono
#print axioms TTOrder.partialRank_mono
#check TTOrder.partialRank_swap
#print axioms TTOrder.partialRank_swap

-- TTOrder.Upper.Endpoints
#check TTOrder.contracted_coordinate
#print axioms TTOrder.contracted_coordinate
#check TTOrder.partialRank_pos
#print axioms TTOrder.partialRank_pos
#check TTOrder.partialRank_empty
#print axioms TTOrder.partialRank_empty
#check TTOrder.contracted_compl_rank
#print axioms TTOrder.contracted_compl_rank
#check TTOrder.partialRank_compl
#print axioms TTOrder.partialRank_compl
#check TTOrder.partialRank_one_side
#print axioms TTOrder.partialRank_one_side

-- TTOrder.Upper.Deletion
#check TTOrder.partialRank_sound_map
#print axioms TTOrder.partialRank_sound_map
#check TTOrder.witness_projection
#print axioms TTOrder.witness_projection
#check TTOrder.eraseBlocks_single
#print axioms TTOrder.eraseBlocks_single
#check TTOrder.delete_singleton
#print axioms TTOrder.delete_singleton
#check TTOrder.small_witness_map
#print axioms TTOrder.small_witness_map

-- TTOrder.Upper.Grid.Rectangle
#check TTOrder.Grid.pivot_factor
#print axioms TTOrder.Grid.pivot_factor
#check TTOrder.Grid.rectangle
#print axioms TTOrder.Grid.rectangle
#check TTOrder.Grid.rank_grid
#print axioms TTOrder.Grid.rank_grid

-- TTOrder.Upper.Grid.Interpolation
#check TTOrder.Grid.interpolate
#print axioms TTOrder.Grid.interpolate

-- TTOrder.Upper.Grid
#check TTOrder.gain_partial
#print axioms TTOrder.gain_partial
#check TTOrder.gain_local
#print axioms TTOrder.gain_local

-- TTOrder.Upper.Implication
#check TTOrder.gain_map
#print axioms TTOrder.gain_map
#check TTOrder.witness_four
#print axioms TTOrder.witness_four
#check TTOrder.tensor_follows_iff
#print axioms TTOrder.tensor_follows_iff
#check TTOrder.eraseBlocks_subset
#print axioms TTOrder.eraseBlocks_subset
#check TTOrder.tensor_cube
#print axioms TTOrder.tensor_cube
#check TTOrder.singleton_reach
#print axioms TTOrder.singleton_reach

-- TTOrder.Algebra.Orbit
#check TTOrder.orbitMap_apply
#print axioms TTOrder.orbitMap_apply
#check TTOrder.mem_orbit
#print axioms TTOrder.mem_orbit
#check TTOrder.orbit_le_of_mem
#print axioms TTOrder.orbit_le_of_mem
#check TTOrder.acts_zero_on_orbit
#print axioms TTOrder.acts_zero_on_orbit
#check TTOrder.exists_max_orbit
#print axioms TTOrder.exists_max_orbit
#check TTOrder.ann_image_lt
#print axioms TTOrder.ann_image_lt
#check TTOrder.ann_image_bound
#print axioms TTOrder.ann_image_bound
#check TTOrder.orbit_bound
#print axioms TTOrder.orbit_bound
#check TTOrder.small_faithful
#print axioms TTOrder.small_faithful
#check TTOrder.faithful_le_five
#print axioms TTOrder.faithful_le_five
#check TTOrder.two_character_bound
#print axioms TTOrder.two_character_bound
#check TTOrder.dualOrbitMap_apply
#print axioms TTOrder.dualOrbitMap_apply
#check TTOrder.dualOrbitMap_action
#print axioms TTOrder.dualOrbitMap_action
#check TTOrder.faithful_two_regular
#print axioms TTOrder.faithful_two_regular
#check TTOrder.faithful_two_plus
#print axioms TTOrder.faithful_two_plus
#check TTOrder.character_split
#print axioms TTOrder.character_split
#check TTOrder.faithful_three
#print axioms TTOrder.faithful_three
#check TTOrder.dualRegularAction_apply
#print axioms TTOrder.dualRegularAction_apply
#check TTOrder.regular_model
#print axioms TTOrder.regular_model
#check TTOrder.dual_regular_model
#print axioms TTOrder.dual_regular_model
#check TTOrder.regularPlusAction_apply
#print axioms TTOrder.regularPlusAction_apply
#check TTOrder.regular_plus_model
#print axioms TTOrder.regular_plus_model
#check TTOrder.regular_plus_character_unique
#print axioms TTOrder.regular_plus_character_unique
#check TTOrder.dual_regular_annihilator
#print axioms TTOrder.dual_regular_annihilator
#check TTOrder.regular_not_dual
#print axioms TTOrder.regular_not_dual
#check TTOrder.faithful_classification
#print axioms TTOrder.faithful_classification
#check TTOrder.matrix_subalgebra_bound
#print axioms TTOrder.matrix_subalgebra_bound

-- TTOrder.Algebra.Extract
#check TTOrder.le_blockAlgebra
#print axioms TTOrder.le_blockAlgebra
#check TTOrder.blockAlgebra_le
#print axioms TTOrder.blockAlgebra_le
#check TTOrder.blockAlgebra_mono
#print axioms TTOrder.blockAlgebra_mono
#check TTOrder.commute_blockAlgebra
#print axioms TTOrder.commute_blockAlgebra
#check TTOrder.greedyGenerators_spec
#print axioms TTOrder.greedyGenerators_spec
#check TTOrder.few_generators
#print axioms TTOrder.few_generators
#check TTOrder.productStabilizer_le
#print axioms TTOrder.productStabilizer_le
#check TTOrder.productStabilizer_mul
#print axioms TTOrder.productStabilizer_mul
#check TTOrder.productSpan_nil
#print axioms TTOrder.productSpan_nil
#check TTOrder.productSpan_cons
#print axioms TTOrder.productSpan_cons
#check TTOrder.one_mem_productSpan
#print axioms TTOrder.one_mem_productSpan
#check TTOrder.le_productSpan
#print axioms TTOrder.le_productSpan
#check TTOrder.productSpan_le
#print axioms TTOrder.productSpan_le
#check TTOrder.productSpan_stable
#print axioms TTOrder.productSpan_stable
#check TTOrder.EnoughBlocks.two_le
#print axioms TTOrder.EnoughBlocks.two_le
#check TTOrder.productSpan_eq_of_minimal
#print axioms TTOrder.productSpan_eq_of_minimal
#check TTOrder.minimal_block_algebra
#print axioms TTOrder.minimal_block_algebra
#check TTOrder.blockAlgebra_eq_of_minimal
#print axioms TTOrder.blockAlgebra_eq_of_minimal
#check TTOrder.extract_retained
#print axioms TTOrder.extract_retained
#check TTOrder.retain_commuting
#print axioms TTOrder.retain_commuting
#check TTOrder.extract_177
#print axioms TTOrder.extract_177
#check TTOrder.productSpan_eq_span
#print axioms TTOrder.productSpan_eq_span
#check TTOrder.mem_generatorCandidates
#print axioms TTOrder.mem_generatorCandidates
#check TTOrder.generatorCandidates_card
#print axioms TTOrder.generatorCandidates_card
#check TTOrder.candidate_below
#print axioms TTOrder.candidate_below

-- TTOrder.Clock.Instance
#check TTOrder.Valid3P.three_le_B
#print axioms TTOrder.Valid3P.three_le_B
#check TTOrder.Packing.card_fiber
#print axioms TTOrder.Packing.card_fiber
#check TTOrder.fixedNo_valid
#print axioms TTOrder.fixedNo_valid
#check TTOrder.fixedNo_impossible
#print axioms TTOrder.fixedNo_impossible
#check TTOrder.Unary.readFields_fields
#print axioms TTOrder.Unary.readFields_fields
#check TTOrder.Unary.length_fields
#print axioms TTOrder.Unary.length_fields
#check TTOrder.Unary.length_encode
#print axioms TTOrder.Unary.length_encode
#check TTOrder.Unary.assemble_ofFn
#print axioms TTOrder.Unary.assemble_ofFn
#check TTOrder.Unary.parse_encode
#print axioms TTOrder.Unary.parse_encode
#check TTOrder.Unary.decode_iff
#print axioms TTOrder.Unary.decode_iff
#check TTOrder.Unary.total_encode
#print axioms TTOrder.Unary.total_encode
#check TTOrder.Unary.total_invalid
#print axioms TTOrder.Unary.total_invalid
#check TTOrder.valid_packing
#print axioms TTOrder.valid_packing

-- TTOrder.Clock.Paths
#check TTOrder.itemColor_reverse
#print axioms TTOrder.itemColor_reverse
#check TTOrder.itemColor_demand
#print axioms TTOrder.itemColor_demand
#check TTOrder.itemColor_eleven
#print axioms TTOrder.itemColor_eleven
#check TTOrder.clockSlot_bin
#print axioms TTOrder.clockSlot_bin
#check TTOrder.clockSlot_separator
#print axioms TTOrder.clockSlot_separator
#check TTOrder.clockSlot_zero
#print axioms TTOrder.clockSlot_zero
#check TTOrder.clockSteps_ge
#print axioms TTOrder.clockSteps_ge
#check TTOrder.clockSteps_succ
#print axioms TTOrder.clockSteps_succ
#check TTOrder.clockSlot_in_range
#print axioms TTOrder.clockSlot_in_range
#check TTOrder.card_ordinary
#print axioms TTOrder.card_ordinary
#check TTOrder.card_axis
#print axioms TTOrder.card_axis
#check TTOrder.consecutive_disjoint
#print axioms TTOrder.consecutive_disjoint
#check TTOrder.vertexTrack_at
#print axioms TTOrder.vertexTrack_at
#check TTOrder.vertexPos_at
#print axioms TTOrder.vertexPos_at
#check TTOrder.colors_matching
#print axioms TTOrder.colors_matching
#check TTOrder.item_word
#print axioms TTOrder.item_word
#check TTOrder.clock_bin_word
#print axioms TTOrder.clock_bin_word
#check TTOrder.card_separators
#print axioms TTOrder.card_separators
#check TTOrder.card_steps
#print axioms TTOrder.card_steps
#check TTOrder.card_edges
#print axioms TTOrder.card_edges

-- TTOrder.Clock.Guard
#check TTOrder.guardCode_rep
#print axioms TTOrder.guardCode_rep
#check TTOrder.guardRep_first
#print axioms TTOrder.guardRep_first
#check TTOrder.guardRep_flip
#print axioms TTOrder.guardRep_flip
#check TTOrder.guardRep_injective
#print axioms TTOrder.guardRep_injective
#check TTOrder.guardRep_code
#print axioms TTOrder.guardRep_code
#check TTOrder.guardCode_iff
#print axioms TTOrder.guardCode_iff
#check TTOrder.guardColor_label
#print axioms TTOrder.guardColor_label
#check TTOrder.guardBit_label
#print axioms TTOrder.guardBit_label
#check TTOrder.guardLabel_color_bit
#print axioms TTOrder.guardLabel_color_bit
#check TTOrder.partnerBit_twice
#print axioms TTOrder.partnerBit_twice
#check TTOrder.partnerBit_neutral
#print axioms TTOrder.partnerBit_neutral
#check TTOrder.Sector.unique
#print axioms TTOrder.Sector.unique
#check TTOrder.gadget_binary
#print axioms TTOrder.gadget_binary
#check TTOrder.guard_tensor
#print axioms TTOrder.guard_tensor
#check TTOrder.Guard.rank_indicator
#print axioms TTOrder.Guard.rank_indicator
#check TTOrder.guardRank
#print axioms TTOrder.guardRank
#check TTOrder.clockSlot_last
#print axioms TTOrder.clockSlot_last
#check TTOrder.matched_endpoint_iff
#print axioms TTOrder.matched_endpoint_iff

-- TTOrder.ClockBudget
#check TTOrder.sectorCost_le_five
#print axioms TTOrder.sectorCost_le_five

-- TTOrder.Clock.Separated
#check TTOrder.Separated.card_state
#print axioms TTOrder.Separated.card_state
#check TTOrder.Separated.Agree.symm
#print axioms TTOrder.Separated.Agree.symm
#check TTOrder.Separated.Agree.trans
#print axioms TTOrder.Separated.Agree.trans
#check TTOrder.Separated.Agree.label
#print axioms TTOrder.Separated.Agree.label
#check TTOrder.Separated.Agree.bit
#print axioms TTOrder.Separated.Agree.bit
#check TTOrder.Separated.Agree.trace_iff
#print axioms TTOrder.Separated.Agree.trace_iff
#check TTOrder.Separated.trace_unique
#print axioms TTOrder.Separated.trace_unique
#check TTOrder.Separated.paste
#print axioms TTOrder.Separated.paste
#check TTOrder.Separated.sector_iff_traces
#print axioms TTOrder.Separated.sector_iff_traces
#check TTOrder.Separated.encodeVertices_label
#print axioms TTOrder.Separated.encodeVertices_label
#check TTOrder.Separated.encodeVertices_edge
#print axioms TTOrder.Separated.encodeVertices_edge
#check TTOrder.Separated.realize_edges
#print axioms TTOrder.Separated.realize_edges
#check TTOrder.Separated.realize_state
#print axioms TTOrder.Separated.realize_state
#check TTOrder.Separated.agree_row
#print axioms TTOrder.Separated.agree_row
#check TTOrder.Separated.agree_col
#print axioms TTOrder.Separated.agree_col
#check TTOrder.Separated.trace_both
#print axioms TTOrder.Separated.trace_both
#check TTOrder.rank_separated
#print axioms TTOrder.rank_separated
#check TTOrder.rank_separated_le_five
#print axioms TTOrder.rank_separated_le_five

-- TTOrder.Clock.Central
#check TTOrder.ordinaryAt_mono
#print axioms TTOrder.ordinaryAt_mono
#check TTOrder.Oriented.separated
#print axioms TTOrder.Oriented.separated
#check TTOrder.Oriented.compl
#print axioms TTOrder.Oriented.compl
#check TTOrder.Oriented.eq_of_subset
#print axioms TTOrder.Oriented.eq_of_subset
#check TTOrder.Clock.reverse_prefix
#print axioms TTOrder.Clock.reverse_prefix
#check TTOrder.Clock.reverse_walk
#print axioms TTOrder.Clock.reverse_walk
#check TTOrder.Clock.guard_hit
#print axioms TTOrder.Clock.guard_hit
#check TTOrder.Clock.oriented_at
#print axioms TTOrder.Clock.oriented_at
#check TTOrder.central_orientation_of_split_bound
#print axioms TTOrder.central_orientation_of_split_bound
#check TTOrder.orient_start_of_split_bound
#print axioms TTOrder.orient_start_of_split_bound

-- TTOrder.Clock.Boundary
#check TTOrder.Clock.mix_self
#print axioms TTOrder.Clock.mix_self
#check TTOrder.Clock.decorate_label
#print axioms TTOrder.Clock.decorate_label
#check TTOrder.Clock.Good.sector
#print axioms TTOrder.Clock.Good.sector
#check TTOrder.Clock.boundary_iff
#print axioms TTOrder.Clock.boundary_iff
#check TTOrder.Clock.Numbered.bit_eq
#print axioms TTOrder.Clock.Numbered.bit_eq
#check TTOrder.Clock.Numbered.equal
#print axioms TTOrder.Clock.Numbered.equal
#check TTOrder.Clock.Numbered.constant
#print axioms TTOrder.Clock.Numbered.constant
#check TTOrder.Clock.Numbered.assign
#print axioms TTOrder.Clock.Numbered.assign
#check TTOrder.Clock.boundary_realize
#print axioms TTOrder.Clock.boundary_realize
#check TTOrder.Clock.boundary_rank
#print axioms TTOrder.Clock.boundary_rank
#check TTOrder.Clock.boundary_le_two
#print axioms TTOrder.Clock.boundary_le_two
#check TTOrder.Clock.mem_badRows
#print axioms TTOrder.Clock.mem_badRows
#check TTOrder.Clock.exists_safe
#print axioms TTOrder.Clock.exists_safe

-- TTOrder.Clock.Markers
#check TTOrder.Clock.numbered_incident
#print axioms TTOrder.Clock.numbered_incident
#check TTOrder.Clock.numbered_distinct
#print axioms TTOrder.Clock.numbered_distinct
#check TTOrder.Clock.excludes_unmatched
#print axioms TTOrder.Clock.excludes_unmatched
#check TTOrder.Clock.excludes_edge
#print axioms TTOrder.Clock.excludes_edge
#check TTOrder.Clock.alternating_ne
#print axioms TTOrder.Clock.alternating_ne
#check TTOrder.Clock.alternating_good
#print axioms TTOrder.Clock.alternating_good
#check TTOrder.Clock.neutral_witness
#print axioms TTOrder.Clock.neutral_witness
#check TTOrder.Clock.one_witness
#print axioms TTOrder.Clock.one_witness
#check TTOrder.Clock.markers
#print axioms TTOrder.Clock.markers

-- TTOrder.Clock.Split
#check TTOrder.Clock.few_or_compl
#print axioms TTOrder.Clock.few_or_compl
#check TTOrder.Clock.endpoint_partner
#print axioms TTOrder.Clock.endpoint_partner
#check TTOrder.Clock.label_of_ordinary
#print axioms TTOrder.Clock.label_of_ordinary
#check TTOrder.Clock.split_minor
#print axioms TTOrder.Clock.split_minor
#check TTOrder.Clock.split_unit_minor
#print axioms TTOrder.Clock.split_unit_minor
#check TTOrder.Clock.split_rank_few
#print axioms TTOrder.Clock.split_rank_few
#check TTOrder.SplitGuard.compl
#print axioms TTOrder.SplitGuard.compl
#check TTOrder.rank_split_guard_ge_six
#print axioms TTOrder.rank_split_guard_ge_six
#check TTOrder.central_orientation
#print axioms TTOrder.central_orientation
#check TTOrder.orient_start
#print axioms TTOrder.orient_start

-- TTOrder.Clock.Input.State
#check TTOrder.Input.vertexValue_edge
#print axioms TTOrder.Input.vertexValue_edge
#check TTOrder.Input.realizes
#print axioms TTOrder.Input.realizes
#check TTOrder.Input.left_agree
#print axioms TTOrder.Input.left_agree
#check TTOrder.Input.right_agree
#print axioms TTOrder.Input.right_agree
#check TTOrder.Input.check_iff_trace
#print axioms TTOrder.Input.check_iff_trace
#check TTOrder.Input.unique_next
#print axioms TTOrder.Input.unique_next
#check TTOrder.Input.accept_mix
#print axioms TTOrder.Input.accept_mix
#check TTOrder.Input.ordinary_step
#print axioms TTOrder.Input.ordinary_step

-- TTOrder.Clock.Encode.Cut
#check TTOrder.Encode.mem_node
#print axioms TTOrder.Encode.mem_node
#check TTOrder.Encode.separated
#print axioms TTOrder.Encode.separated
#check TTOrder.Encode.side
#print axioms TTOrder.Encode.side
#check TTOrder.Encode.crossing
#print axioms TTOrder.Encode.crossing
#check TTOrder.Encode.good_of_tracks
#print axioms TTOrder.Encode.good_of_tracks
#check TTOrder.Encode.closed_no_cross
#print axioms TTOrder.Encode.closed_no_cross
#check TTOrder.Encode.good_closed
#print axioms TTOrder.Encode.good_closed
#check TTOrder.Encode.good_opened
#print axioms TTOrder.Encode.good_opened

-- TTOrder.Clock.Encode.Path
#check TTOrder.Encode.good_small
#print axioms TTOrder.Encode.good_small
#check TTOrder.Encode.node_start
#print axioms TTOrder.Encode.node_start
#check TTOrder.Encode.node_finish
#print axioms TTOrder.Encode.node_finish

-- TTOrder.Clock.Input.Guards
#check TTOrder.Input.guards_eq
#print axioms TTOrder.Input.guards_eq
#check TTOrder.Input.guard_separated
#print axioms TTOrder.Input.guard_separated
#check TTOrder.Input.head_mix
#print axioms TTOrder.Input.head_mix
#check TTOrder.Input.sector_congr
#print axioms TTOrder.Input.sector_congr
#check TTOrder.Input.finish_check
#print axioms TTOrder.Input.finish_check
#check TTOrder.Input.terminal_iff
#print axioms TTOrder.Input.terminal_iff

-- TTOrder.Clock.Input.Size
#check TTOrder.Input.rank_eq_width
#print axioms TTOrder.Input.rank_eq_width
#check TTOrder.Input.width_pos
#print axioms TTOrder.Input.width_pos
#check TTOrder.Input.width_of_good
#print axioms TTOrder.Input.width_of_good
#check TTOrder.Input.closed_bound
#print axioms TTOrder.Input.closed_bound
#check TTOrder.Input.zero_range
#print axioms TTOrder.Input.zero_range
#check TTOrder.Input.collision
#print axioms TTOrder.Input.collision
#check TTOrder.Input.item_bound
#print axioms TTOrder.Input.item_bound

-- TTOrder.Clock.Encode.Item
#check TTOrder.Encode.ticks_step
#print axioms TTOrder.Encode.ticks_step
#check TTOrder.Encode.ticks_color
#print axioms TTOrder.Encode.ticks_color
#check TTOrder.Encode.position_lt
#print axioms TTOrder.Encode.position_lt
#check TTOrder.Encode.good_item
#print axioms TTOrder.Encode.good_item
#check TTOrder.Encode.opened_zero
#print axioms TTOrder.Encode.opened_zero
#check TTOrder.Encode.opened_full
#print axioms TTOrder.Encode.opened_full

-- TTOrder.Clock.Input.Order
#check TTOrder.Input.line
#print axioms TTOrder.Input.line
#check TTOrder.Input.item_line
#print axioms TTOrder.Input.item_line
#check TTOrder.Input.items_walk
#print axioms TTOrder.Input.items_walk
#check TTOrder.Input.clock_walk
#print axioms TTOrder.Input.clock_walk
#check TTOrder.Input.body_walk
#print axioms TTOrder.Input.body_walk
#check TTOrder.Input.body_eleven
#print axioms TTOrder.Input.body_eleven

-- TTOrder.Clock.Input
#check TTOrder.Input.between_guards
#print axioms TTOrder.Input.between_guards
#check TTOrder.Input.permutation
#print axioms TTOrder.Input.permutation
#check TTOrder.eval_inputTT
#print axioms TTOrder.eval_inputTT
#check TTOrder.inputTT_deterministic
#print axioms TTOrder.inputTT_deterministic
#check TTOrder.inputTT_bounded
#print axioms TTOrder.inputTT_bounded
#check TTOrder.inputOrder_fits
#print axioms TTOrder.inputOrder_fits
#check TTOrder.inputOrder_fourteen
#print axioms TTOrder.inputOrder_fourteen
#check TTOrder.inputOrder_rank_six
#print axioms TTOrder.inputOrder_rank_six
#check TTOrder.inputTT_bond_fourteen
#print axioms TTOrder.inputTT_bond_fourteen

-- TTOrder.Clock.Decode.Count
#check TTOrder.Decode.item_inj
#print axioms TTOrder.Decode.item_inj
#check TTOrder.Decode.clock_inj
#print axioms TTOrder.Decode.clock_inj
#check TTOrder.Decode.count_mono
#print axioms TTOrder.Decode.count_mono
#check TTOrder.Decode.count_insert
#print axioms TTOrder.Decode.count_insert
#check TTOrder.Decode.count_compl
#print axioms TTOrder.Decode.count_compl
#check TTOrder.Decode.count_le_ordinary
#print axioms TTOrder.Decode.count_le_ordinary
#check TTOrder.Decode.count_prefix
#print axioms TTOrder.Decode.count_prefix
#check TTOrder.Decode.Active.central
#print axioms TTOrder.Decode.Active.central
#check TTOrder.Decode.count_succ
#print axioms TTOrder.Decode.count_succ
#check TTOrder.Decode.exists_count
#print axioms TTOrder.Decode.exists_count
#check TTOrder.Decode.count_time_lt
#print axioms TTOrder.Decode.count_time_lt
#check TTOrder.Decode.Active.between
#print axioms TTOrder.Decode.Active.between

-- TTOrder.Clock.Decode.Paths
#check TTOrder.Decode.item_side
#print axioms TTOrder.Decode.item_side
#check TTOrder.Decode.clock_side
#print axioms TTOrder.Decode.clock_side
#check TTOrder.Decode.start_side
#print axioms TTOrder.Decode.start_side
#check TTOrder.Decode.stop_side
#print axioms TTOrder.Decode.stop_side
#check TTOrder.Decode.constant_between
#print axioms TTOrder.Decode.constant_between
#check TTOrder.Decode.clock_change
#print axioms TTOrder.Decode.clock_change
#check TTOrder.Decode.Active.change
#print axioms TTOrder.Decode.Active.change
#check TTOrder.Decode.Change.profile
#print axioms TTOrder.Decode.Change.profile
#check TTOrder.Decode.Change.clock_position
#print axioms TTOrder.Decode.Change.clock_position
#check TTOrder.Decode.Change.item_color
#print axioms TTOrder.Decode.Change.item_color

-- TTOrder.Clock.Decode.Crossings
#check TTOrder.Decode.Change.exists_hit
#print axioms TTOrder.Decode.Change.exists_hit
#check TTOrder.Decode.hit_card
#print axioms TTOrder.Decode.hit_card
#check TTOrder.Decode.hit_budget
#print axioms TTOrder.Decode.hit_budget
#check TTOrder.Decode.exhaust
#print axioms TTOrder.Decode.exhaust
#check TTOrder.Decode.Active.forced
#print axioms TTOrder.Decode.Active.forced
#check TTOrder.Decode.Forced.parity
#print axioms TTOrder.Decode.Forced.parity

-- TTOrder.Clock.Decode.Times
#check TTOrder.Decode.directed_of_fits
#print axioms TTOrder.Decode.directed_of_fits
#check TTOrder.Decode.Directed.forced
#print axioms TTOrder.Decode.Directed.forced
#check TTOrder.Decode.position_mono
#print axioms TTOrder.Decode.position_mono
#check TTOrder.Decode.bin_lt
#print axioms TTOrder.Decode.bin_lt
#check TTOrder.Decode.advance_same_bin
#print axioms TTOrder.Decode.advance_same_bin
#check TTOrder.Decode.Directed.same_bin
#print axioms TTOrder.Decode.Directed.same_bin
#check TTOrder.Decode.Directed.demand
#print axioms TTOrder.Decode.Directed.demand
#check TTOrder.Decode.Demand.active
#print axioms TTOrder.Decode.Demand.active
#check TTOrder.Decode.Directed.advances
#print axioms TTOrder.Decode.Directed.advances
#check TTOrder.Decode.Directed.has_run
#print axioms TTOrder.Decode.Directed.has_run
#check TTOrder.Decode.Run.before
#print axioms TTOrder.Decode.Run.before
#check TTOrder.Decode.Run.bounds
#print axioms TTOrder.Decode.Run.bounds

-- TTOrder.Clock.Decode
#check TTOrder.Decode.Run.used_card
#print axioms TTOrder.Decode.Run.used_card
#check TTOrder.Decode.Run.disjoint
#print axioms TTOrder.Decode.Run.disjoint
#check TTOrder.Decode.capacity
#print axioms TTOrder.Decode.capacity
#check TTOrder.Decode.packing_of_capacity
#print axioms TTOrder.Decode.packing_of_capacity
#check TTOrder.decode_good_order
#print axioms TTOrder.decode_good_order
#check TTOrder.no_width_four
#print axioms TTOrder.no_width_four

-- TTOrder.Clock.Encode.Bin
#check TTOrder.Encode.weight_le
#print axioms TTOrder.Encode.weight_le
#check TTOrder.Encode.within_next
#print axioms TTOrder.Encode.within_next
#check TTOrder.Encode.within_skip
#print axioms TTOrder.Encode.within_skip
#check TTOrder.Encode.weight_next
#print axioms TTOrder.Encode.weight_next
#check TTOrder.Encode.passed_next
#print axioms TTOrder.Encode.passed_next
#check TTOrder.Encode.weight_full
#print axioms TTOrder.Encode.weight_full
#check TTOrder.Encode.passed_full
#print axioms TTOrder.Encode.passed_full

-- TTOrder.Clock.Encode
#check TTOrder.Encode.finish_position
#print axioms TTOrder.Encode.finish_position
#check TTOrder.Encode.order_fits
#print axioms TTOrder.Encode.order_fits
#check TTOrder.order_of_packing
#print axioms TTOrder.order_of_packing

-- TTOrder.Clock.Equivalence
#check TTOrder.reduction_iff
#print axioms TTOrder.reduction_iff
#check TTOrder.uniform_order
#print axioms TTOrder.uniform_order
#check TTOrder.padded_reduction
#print axioms TTOrder.padded_reduction
#check TTOrder.padded_lower
#print axioms TTOrder.padded_lower
#check TTOrder.unary_reduction
#print axioms TTOrder.unary_reduction

-- TTOrder.Clock.Gap
#check TTOrder.gap_five_six
#print axioms TTOrder.gap_five_six
#check TTOrder.inputTT_pad_eval
#print axioms TTOrder.inputTT_pad_eval
#check TTOrder.inputTT_pad_gap
#print axioms TTOrder.inputTT_pad_gap
#check TTOrder.unary_train_reduction
#print axioms TTOrder.unary_train_reduction

-- TTOrder.Upper.Crossing.Array
#check TTOrder.Crossing.corner_le_band
#print axioms TTOrder.Crossing.corner_le_band
#check TTOrder.Crossing.corner_le_wing
#print axioms TTOrder.Crossing.corner_le_wing
#check TTOrder.Crossing.wing_le_front
#print axioms TTOrder.Crossing.wing_le_front
#check TTOrder.Crossing.band_le_front
#print axioms TTOrder.Crossing.band_le_front
#check TTOrder.Crossing.band_sub
#print axioms TTOrder.Crossing.band_sub
#check TTOrder.Crossing.band_eval
#print axioms TTOrder.Crossing.band_eval
#check TTOrder.Crossing.outside_le_wing
#print axioms TTOrder.Crossing.outside_le_wing
#check TTOrder.Crossing.inside_le_band
#print axioms TTOrder.Crossing.inside_le_band
#check TTOrder.Crossing.outside_turn
#print axioms TTOrder.Crossing.outside_turn
#check TTOrder.Crossing.inside_turn
#print axioms TTOrder.Crossing.inside_turn

-- TTOrder.Upper.Crossing.Bound
#check TTOrder.Crossing.spread
#print axioms TTOrder.Crossing.spread
#check TTOrder.Crossing.thin
#print axioms TTOrder.Crossing.thin
#check TTOrder.Crossing.crossing_bound
#print axioms TTOrder.Crossing.crossing_bound
#check TTOrder.Crossing.crossing_tight
#print axioms TTOrder.Crossing.crossing_tight

-- TTOrder.Upper.Crossing.Cuts
#check TTOrder.Crossing.select_out
#print axioms TTOrder.Crossing.select_out
#check TTOrder.Crossing.bundle_front
#print axioms TTOrder.Crossing.bundle_front
#check TTOrder.Crossing.turn_bundle
#print axioms TTOrder.Crossing.turn_bundle
#check TTOrder.Crossing.separate
#print axioms TTOrder.Crossing.separate
#check TTOrder.Crossing.coordinate
#print axioms TTOrder.Crossing.coordinate
#check TTOrder.Crossing.outside_cut
#print axioms TTOrder.Crossing.outside_cut
#check TTOrder.Crossing.inside_cut
#print axioms TTOrder.Crossing.inside_cut

-- TTOrder.Upper.Crossing
#check TTOrder.crossing_at_rank
#print axioms TTOrder.crossing_at_rank
#check TTOrder.high_crossing
#print axioms TTOrder.high_crossing
#check TTOrder.high_crossing_map
#print axioms TTOrder.high_crossing_map

-- TTOrder.Upper.High.Query
#check TTOrder.High.Query.run_bind
#print axioms TTOrder.High.Query.run_bind
#check TTOrder.High.Query.tests_bind
#print axioms TTOrder.High.Query.tests_bind
#check TTOrder.High.Query.run_map
#print axioms TTOrder.High.Query.run_map
#check TTOrder.High.Query.tests_map
#print axioms TTOrder.High.Query.tests_map
#check TTOrder.High.Query.tryList_some
#print axioms TTOrder.High.Query.tryList_some
#check TTOrder.High.Query.tryList_none
#print axioms TTOrder.High.Query.tryList_none
#check TTOrder.High.Query.tryList_tests
#print axioms TTOrder.High.Query.tryList_tests

-- TTOrder.Upper.High.Algorithm
#check TTOrder.High.mem_scan
#print axioms TTOrder.High.mem_scan

-- TTOrder.Upper.High.Sound
#check TTOrder.High.walk_nil
#print axioms TTOrder.High.walk_nil
#check TTOrder.High.walk_start
#print axioms TTOrder.High.walk_start
#check TTOrder.High.walk_finish
#print axioms TTOrder.High.walk_finish
#check TTOrder.High.walk_cons
#print axioms TTOrder.High.walk_cons
#check TTOrder.High.throughFour_sound
#print axioms TTOrder.High.throughFour_sound
#check TTOrder.High.segment_sound
#print axioms TTOrder.High.segment_sound
#check TTOrder.High.phases_sound
#print axioms TTOrder.High.phases_sound
#check TTOrder.High.search_sound
#print axioms TTOrder.High.search_sound

-- TTOrder.Upper.High.Push
#check TTOrder.walk_extend_by_union
#print axioms TTOrder.walk_extend_by_union
#check TTOrder.high_merge
#print axioms TTOrder.high_merge
#check TTOrder.push_step
#print axioms TTOrder.push_step

-- TTOrder.Upper.High.Complete
#check TTOrder.High.first_move
#print axioms TTOrder.High.first_move
#check TTOrder.High.scan_solution
#print axioms TTOrder.High.scan_solution
#check TTOrder.High.throughFour_complete
#print axioms TTOrder.High.throughFour_complete
#check TTOrder.High.segment_complete
#print axioms TTOrder.High.segment_complete
#check TTOrder.High.phases_complete
#print axioms TTOrder.High.phases_complete
#check TTOrder.High.search_complete
#print axioms TTOrder.High.search_complete

-- TTOrder.Upper.High.Count
#check TTOrder.High.scan_tests
#print axioms TTOrder.High.scan_tests
#check TTOrder.High.scan_length
#print axioms TTOrder.High.scan_length
#check TTOrder.High.throughFour_tests
#print axioms TTOrder.High.throughFour_tests
#check TTOrder.High.segment_tests
#print axioms TTOrder.High.segment_tests
#check TTOrder.High.phases_tests
#print axioms TTOrder.High.phases_tests
#check TTOrder.High.search_tests
#print axioms TTOrder.High.search_tests

-- TTOrder.Upper.High
#check TTOrder.solve_high_list
#print axioms TTOrder.solve_high_list
#check TTOrder.high_reconstruct
#print axioms TTOrder.high_reconstruct
#check TTOrder.solve_high
#print axioms TTOrder.solve_high

-- TTOrder.Upper.HighTensor
#check TTOrder.solve_high_tensor
#print axioms TTOrder.solve_high_tensor

-- TTOrder.Cost.Oracle.Scalar
#check TTOrder.Oracle.minor_iff
#print axioms TTOrder.Oracle.minor_iff
#check TTOrder.Oracle.specialize_det
#print axioms TTOrder.Oracle.specialize_det
#check TTOrder.Oracle.setScalar_self
#print axioms TTOrder.Oracle.setScalar_self
#check TTOrder.Oracle.affine_entry
#print axioms TTOrder.Oracle.affine_entry

-- TTOrder.Cost.Oracle.Grid
#check TTOrder.Oracle.specialize_minor
#print axioms TTOrder.Oracle.specialize_minor
#check TTOrder.Oracle.grid_threshold
#print axioms TTOrder.Oracle.grid_threshold
#check TTOrder.Oracle.contracted_map
#print axioms TTOrder.Oracle.contracted_map
#check TTOrder.partialRank_map_le
#print axioms TTOrder.partialRank_map_le
#check TTOrder.generic_threshold
#print axioms TTOrder.generic_threshold

-- TTOrder.Upper.Components.Lines
#check TTOrder.rank_one_minor
#print axioms TTOrder.rank_one_minor
#check TTOrder.common_line
#print axioms TTOrder.common_line

-- TTOrder.Upper.Components.Clique
#check TTOrder.partialRank_joint
#print axioms TTOrder.partialRank_joint
#check TTOrder.no_common_neighbor
#print axioms TTOrder.no_common_neighbor
#check TTOrder.SameComponent.symm
#print axioms TTOrder.SameComponent.symm
#check TTOrder.SameComponent.trans
#print axioms TTOrder.SameComponent.trans
#check TTOrder.sameComponent_equivalence
#print axioms TTOrder.sameComponent_equivalence

-- TTOrder.Upper.Components.Partition
#check TTOrder.mem_component
#print axioms TTOrder.mem_component
#check TTOrder.mem_components
#print axioms TTOrder.mem_components
#check TTOrder.component_mem
#print axioms TTOrder.component_mem
#check TTOrder.component_nonempty
#print axioms TTOrder.component_nonempty
#check TTOrder.components_cover
#print axioms TTOrder.components_cover
#check TTOrder.component_of_mem
#print axioms TTOrder.component_of_mem
#check TTOrder.components_disjoint
#print axioms TTOrder.components_disjoint
#check TTOrder.component_disjoint_union
#print axioms TTOrder.component_disjoint_union
#check TTOrder.component_partialRank
#print axioms TTOrder.component_partialRank
#check TTOrder.component_rank
#print axioms TTOrder.component_rank

-- TTOrder.Upper.Components.Factor
#check TTOrder.fullCut_eq
#print axioms TTOrder.fullCut_eq
#check TTOrder.fullCut_rank
#print axioms TTOrder.fullCut_rank
#check TTOrder.rank_one_exchange
#print axioms TTOrder.rank_one_exchange
#check TTOrder.ne_zero_of_entry
#print axioms TTOrder.ne_zero_of_entry
#check TTOrder.components_product
#print axioms TTOrder.components_product

-- TTOrder.Upper.Components.Rank
#check TTOrder.rank_kronecker
#print axioms TTOrder.rank_kronecker
#check TTOrder.axisFactor_rank
#print axioms TTOrder.axisFactor_rank
#check TTOrder.rank_one_split
#print axioms TTOrder.rank_one_split
#check TTOrder.components_cutRank
#print axioms TTOrder.components_cutRank
#check TTOrder.components_factor_rank
#print axioms TTOrder.components_factor_rank

-- TTOrder.Upper.Components.Paths
#check TTOrder.rank_one_inter
#print axioms TTOrder.rank_one_inter
#check TTOrder.rank_one_union
#print axioms TTOrder.rank_one_union
#check TTOrder.rank_one_prepend
#print axioms TTOrder.rank_one_prepend
#check TTOrder.axisFactor_walk_iff
#print axioms TTOrder.axisFactor_walk_iff
#check TTOrder.axisFactor_hasOrder_iff
#print axioms TTOrder.axisFactor_hasOrder_iff
#check TTOrder.component_walk
#print axioms TTOrder.component_walk
#check TTOrder.components_concat
#print axioms TTOrder.components_concat
#check TTOrder.hasOrder_iff_components
#print axioms TTOrder.hasOrder_iff_components
#check TTOrder.hasOrder_iff_factors
#print axioms TTOrder.hasOrder_iff_factors

-- TTOrder.Upper.Components
#check TTOrder.axisFactor_partialRank
#print axioms TTOrder.axisFactor_partialRank
#check TTOrder.factor_partialRank_ge_two
#print axioms TTOrder.factor_partialRank_ge_two

-- TTOrder.Cost.Oracle.Test
#check TTOrder.Oracle.testMatrix_le
#print axioms TTOrder.Oracle.testMatrix_le
#check TTOrder.Oracle.testMatrix_iff
#print axioms TTOrder.Oracle.testMatrix_iff

-- TTOrder.Cost.Oracle.Contract
#check TTOrder.Train.weighted_congr
#print axioms TTOrder.Train.weighted_congr
#check TTOrder.Train.weighted_delta
#print axioms TTOrder.Train.weighted_delta
#check TTOrder.Train.weighted_expand
#print axioms TTOrder.Train.weighted_expand
#check TTOrder.Oracle.scalar_expand
#print axioms TTOrder.Oracle.scalar_expand
#check TTOrder.Oracle.weighted_eval
#print axioms TTOrder.Oracle.weighted_eval

-- TTOrder.Cost.Oracle.Capped
#check TTOrder.capTest_map
#print axioms TTOrder.capTest_map
#check TTOrder.gain_over_grid
#print axioms TTOrder.gain_over_grid
#check TTOrder.gain_four_over_grid
#print axioms TTOrder.gain_four_over_grid

-- TTOrder.Upper.Transfer
#check TTOrder.fits_map
#print axioms TTOrder.fits_map
#check TTOrder.hasOrder_map
#print axioms TTOrder.hasOrder_map
#check TTOrder.components_map
#print axioms TTOrder.components_map
#check TTOrder.components_descend
#print axioms TTOrder.components_descend

-- TTOrder.Algebra.Product.Pivot
#check TTOrder.Product.splice_self
#print axioms TTOrder.Product.splice_self
#check TTOrder.Product.pivot_of_base
#print axioms TTOrder.Product.pivot_of_base
#check TTOrder.Product.pivot_of_partial
#print axioms TTOrder.Product.pivot_of_partial
#check TTOrder.Product.Pivot.unit_det
#print axioms TTOrder.Product.Pivot.unit_det
#check TTOrder.Product.Pivot.normalized
#print axioms TTOrder.Product.Pivot.normalized
#check TTOrder.Product.Pivot.factor_base
#print axioms TTOrder.Product.Pivot.factor_base
#check TTOrder.Product.Pivot.congr_A
#print axioms TTOrder.Product.Pivot.congr_A
#check TTOrder.Product.Pivot.congr_F
#print axioms TTOrder.Product.Pivot.congr_F
#check TTOrder.Product.Pivot.congr_factor
#print axioms TTOrder.Product.Pivot.congr_factor
#check TTOrder.Product.Pivot.split_eval
#print axioms TTOrder.Product.Pivot.split_eval
#check TTOrder.Product.Pivot.split_A
#print axioms TTOrder.Product.Pivot.split_A
#check TTOrder.Product.Pivot.split_F
#print axioms TTOrder.Product.Pivot.split_F
#check TTOrder.Product.Pivot.restore
#print axioms TTOrder.Product.Pivot.restore
#check TTOrder.Product.Pivot.U_pivot
#print axioms TTOrder.Product.Pivot.U_pivot
#check TTOrder.Product.Pivot.W_pivot
#print axioms TTOrder.Product.Pivot.W_pivot
#check TTOrder.Product.Pivot.rank_U
#print axioms TTOrder.Product.Pivot.rank_U
#check TTOrder.Product.Pivot.rank_W
#print axioms TTOrder.Product.Pivot.rank_W
#check TTOrder.Product.Pivot.separate
#print axioms TTOrder.Product.Pivot.separate

-- TTOrder.Algebra.Product.Factors
#check TTOrder.Product.Pivot.isolate
#print axioms TTOrder.Product.Pivot.isolate
#check TTOrder.Product.Pivot.extract
#print axioms TTOrder.Product.Pivot.extract
#check TTOrder.Product.Pivot.commute
#print axioms TTOrder.Product.Pivot.commute
#check TTOrder.Product.Pivot.factor_mem
#print axioms TTOrder.Product.Pivot.factor_mem
#check TTOrder.Product.Pivot.identity_mem
#print axioms TTOrder.Product.Pivot.identity_mem
#check TTOrder.Product.Pivot.commute_space
#print axioms TTOrder.Product.Pivot.commute_space
#check TTOrder.Product.Pivot.product
#print axioms TTOrder.Product.Pivot.product
#check TTOrder.Product.Pivot.representation
#print axioms TTOrder.Product.Pivot.representation

-- TTOrder.Algebra.Open.Observe
#check TTOrder.Product.observe_sub
#print axioms TTOrder.Product.observe_sub
#check TTOrder.Product.observe_coordinate
#print axioms TTOrder.Product.observe_coordinate
#check TTOrder.Product.observe_contract
#print axioms TTOrder.Product.observe_contract
#check TTOrder.Product.observe_poly
#print axioms TTOrder.Product.observe_poly
#check TTOrder.Product.simultaneous
#print axioms TTOrder.Product.simultaneous

-- TTOrder.Algebra.Open.Diagonal
#check TTOrder.shared_pivot_bound
#print axioms TTOrder.shared_pivot_bound
#check TTOrder.perturbed_diagonal_bound
#print axioms TTOrder.perturbed_diagonal_bound

-- TTOrder.Algebra.Open.Compression
#check TTOrder.Product.splice_rank
#print axioms TTOrder.Product.splice_rank
#check TTOrder.Product.Pivot.value_sub
#print axioms TTOrder.Product.Pivot.value_sub
#check TTOrder.Product.Pivot.value_family
#print axioms TTOrder.Product.Pivot.value_family
#check TTOrder.Product.Pivot.value_rank
#print axioms TTOrder.Product.Pivot.value_rank
#check TTOrder.Product.Pivot.background_rank
#print axioms TTOrder.Product.Pivot.background_rank

-- TTOrder.Algebra.Product.Coefficients
#check TTOrder.Product.Pivot.expand
#print axioms TTOrder.Product.Pivot.expand
#check TTOrder.Product.Pivot.coefficient_span
#print axioms TTOrder.Product.Pivot.coefficient_span

-- TTOrder.Algebra.Product.Dimension
#check TTOrder.Product.cut_of_full
#print axioms TTOrder.Product.cut_of_full
#check TTOrder.Product.Pivot.tensor_patch
#print axioms TTOrder.Product.Pivot.tensor_patch
#check TTOrder.Product.Pivot.block_rank
#print axioms TTOrder.Product.Pivot.block_rank

-- TTOrder.Algebra.Product.Lift
#check TTOrder.Product.Pivot.entry_splice
#print axioms TTOrder.Product.Pivot.entry_splice
#check TTOrder.Product.Pivot.cut_le_opening
#print axioms TTOrder.Product.Pivot.cut_le_opening
#check TTOrder.Product.Pivot.sampled_rank
#print axioms TTOrder.Product.Pivot.sampled_rank
#check TTOrder.Product.Pivot.opening_le_cut
#print axioms TTOrder.Product.Pivot.opening_le_cut
#check TTOrder.Product.Pivot.opening_rank
#print axioms TTOrder.Product.Pivot.opening_rank

-- TTOrder.Algebra.Product.Split
#check TTOrder.Product.Pivot.residual_coordinates
#print axioms TTOrder.Product.Pivot.residual_coordinates
#check TTOrder.Product.Pivot.residual
#print axioms TTOrder.Product.Pivot.residual

-- TTOrder.Algebra.Open.Budget
#check TTOrder.Product.Pivot.off_diagonal
#print axioms TTOrder.Product.Pivot.off_diagonal
#check TTOrder.Product.Pivot.same_block
#print axioms TTOrder.Product.Pivot.same_block
#check TTOrder.Product.Pivot.open_budget
#print axioms TTOrder.Product.Pivot.open_budget

-- TTOrder.Algebra.Open.Count
#check TTOrder.mem_openBlocks
#print axioms TTOrder.mem_openBlocks
#check TTOrder.open_count
#print axioms TTOrder.open_count

-- TTOrder.Algebra.Product.Blocks
#check TTOrder.Product.mem_part
#print axioms TTOrder.Product.mem_part
#check TTOrder.Product.mem_blocks
#print axioms TTOrder.Product.mem_blocks
#check TTOrder.Product.block_nonempty
#print axioms TTOrder.Product.block_nonempty
#check TTOrder.Product.block_requires
#print axioms TTOrder.Product.block_requires
#check TTOrder.Product.block_eq
#print axioms TTOrder.Product.block_eq
#check TTOrder.Product.blocks_disjoint
#print axioms TTOrder.Product.blocks_disjoint
#check TTOrder.Product.core_subset
#print axioms TTOrder.Product.core_subset
#check TTOrder.Product.core_disjoint
#print axioms TTOrder.Product.core_disjoint
#check TTOrder.Product.blocks_cover
#print axioms TTOrder.Product.blocks_cover
#check TTOrder.Product.block_subset
#print axioms TTOrder.Product.block_subset
#check TTOrder.Product.closed_block
#print axioms TTOrder.Product.closed_block
#check TTOrder.Product.cube_follows
#print axioms TTOrder.Product.cube_follows

-- TTOrder.Algebra.Product.Cube
#check TTOrder.Product.Witness.follows_iff_rank
#print axioms TTOrder.Product.Witness.follows_iff_rank
#check TTOrder.Product.Witness.follows
#print axioms TTOrder.Product.Witness.follows
#check TTOrder.Product.Witness.cube
#print axioms TTOrder.Product.Witness.cube
#check TTOrder.Product.Witness.bottom
#print axioms TTOrder.Product.Witness.bottom
#check TTOrder.Product.Witness.partial_eq
#print axioms TTOrder.Product.Witness.partial_eq
#check TTOrder.Product.Witness.pivot
#print axioms TTOrder.Product.Witness.pivot
#check TTOrder.Product.Witness.tight
#print axioms TTOrder.Product.Witness.tight
#check TTOrder.Product.Witness.strict
#print axioms TTOrder.Product.Witness.strict
#check TTOrder.Product.Witness.dimension
#print axioms TTOrder.Product.Witness.dimension
#check TTOrder.Product.Witness.representation
#print axioms TTOrder.Product.Witness.representation

-- TTOrder.Algebra.Open
#check TTOrder.open_bound
#print axioms TTOrder.open_bound
#check TTOrder.open_le_six
#print axioms TTOrder.open_le_six

-- TTOrder.Algebra.Product
#check TTOrder.product_residual
#print axioms TTOrder.product_residual
#check TTOrder.product_extract
#print axioms TTOrder.product_extract

-- TTOrder.Upper.Sides.Boundary
#check TTOrder.linked_two
#print axioms TTOrder.linked_two
#check TTOrder.LinkedAt.inter_le
#print axioms TTOrder.LinkedAt.inter_le
#check TTOrder.LinkedAt.union_le
#print axioms TTOrder.LinkedAt.union_le
#check TTOrder.RankBoundary.rest'
#print axioms TTOrder.RankBoundary.rest'
#check TTOrder.RankBoundary.reverse
#print axioms TTOrder.RankBoundary.reverse
#check TTOrder.RankBoundary.disjoint
#print axioms TTOrder.RankBoundary.disjoint
#check TTOrder.RankBoundary.outside
#print axioms TTOrder.RankBoundary.outside
#check TTOrder.RankBoundary.clamp
#print axioms TTOrder.RankBoundary.clamp

-- TTOrder.Upper.Sides.Strong
#check TTOrder.RankBoundary.orient
#print axioms TTOrder.RankBoundary.orient
#check TTOrder.strong_side
#print axioms TTOrder.strong_side

-- TTOrder.Upper.Sides.Reuse
#check TTOrder.RankBoundary.crossing_exterior
#print axioms TTOrder.RankBoundary.crossing_exterior
#check TTOrder.RankBoundary.align
#print axioms TTOrder.RankBoundary.align
#check TTOrder.RankBoundary.align_le
#print axioms TTOrder.RankBoundary.align_le
#check TTOrder.RankBoundary.align_rank
#print axioms TTOrder.RankBoundary.align_rank
#check TTOrder.RankBoundary.diff
#print axioms TTOrder.RankBoundary.diff
#check TTOrder.RankBoundary.move
#print axioms TTOrder.RankBoundary.move
#check TTOrder.RankBoundary.transport
#print axioms TTOrder.RankBoundary.transport
#check TTOrder.aligned_boundary
#print axioms TTOrder.aligned_boundary

-- TTOrder.Upper.Sides.Laminar
#check TTOrder.laminar_bound
#print axioms TTOrder.laminar_bound
#check TTOrder.StrongSide.flip
#print axioms TTOrder.StrongSide.flip
#check TTOrder.StrongSide.nested
#print axioms TTOrder.StrongSide.nested
#check TTOrder.strong_count
#print axioms TTOrder.strong_count

-- TTOrder.Upper.Count.Code
#check TTOrder.Count.names_onto
#print axioms TTOrder.Count.names_onto
#check TTOrder.Count.representatives
#print axioms TTOrder.Count.representatives
#check TTOrder.Count.encode
#print axioms TTOrder.Count.encode
#check TTOrder.Count.cuts_bound
#print axioms TTOrder.Count.cuts_bound

-- TTOrder.Upper.Count.Branch
#check TTOrder.smallWitness_exists
#print axioms TTOrder.smallWitness_exists
#check TTOrder.branching_bound
#print axioms TTOrder.branching_bound

-- TTOrder.Algebra.Module.Family
#check TTOrder.productSpan_coordinates
#print axioms TTOrder.productSpan_coordinates
#check TTOrder.UniformFamily.frozen_span
#print axioms TTOrder.UniformFamily.frozen_span
#check TTOrder.Product.Pivot.frozen_span
#print axioms TTOrder.Product.Pivot.frozen_span

-- TTOrder.Algebra.Module.Columns
#check TTOrder.Frozen.column_apply
#print axioms TTOrder.Frozen.column_apply
#check TTOrder.Frozen.column_mem
#print axioms TTOrder.Frozen.column_mem
#check TTOrder.Frozen.state_span
#print axioms TTOrder.Frozen.state_span
#check TTOrder.Frozen.translate_mem
#print axioms TTOrder.Frozen.translate_mem
#check TTOrder.Frozen.action_apply
#print axioms TTOrder.Frozen.action_apply
#check TTOrder.Frozen.action_faithful
#print axioms TTOrder.Frozen.action_faithful
#check TTOrder.Frozen.read_injective
#print axioms TTOrder.Frozen.read_injective
#check TTOrder.Frozen.inputs_span
#print axioms TTOrder.Frozen.inputs_span
#check TTOrder.Frozen.matrix_apply
#print axioms TTOrder.Frozen.matrix_apply
#check TTOrder.Frozen.rank_eq
#print axioms TTOrder.Frozen.rank_eq

-- TTOrder.Algebra.Module.Context
#check TTOrder.Product.Pivot.context_separates
#print axioms TTOrder.Product.Pivot.context_separates
#check TTOrder.Product.Pivot.context_faithful
#print axioms TTOrder.Product.Pivot.context_faithful
#check TTOrder.Product.Pivot.eligible_base
#print axioms TTOrder.Product.Pivot.eligible_base
#check TTOrder.Product.Pivot.eligible_residual
#print axioms TTOrder.Product.Pivot.eligible_residual

-- TTOrder.Algebra.Module.Groups
#check TTOrder.Product.Group.subset
#print axioms TTOrder.Product.Group.subset
#check TTOrder.Product.Group.outside
#print axioms TTOrder.Product.Group.outside
#check TTOrder.Product.Group.isolate
#print axioms TTOrder.Product.Group.isolate
#check TTOrder.Product.Group.span_points
#print axioms TTOrder.Product.Group.span_points

-- TTOrder.Algebra.Module.Placement
#check TTOrder.Product.Placement.split
#print axioms TTOrder.Product.Placement.split
#check TTOrder.Product.Placement.background_base
#print axioms TTOrder.Product.Placement.background_base
#check TTOrder.Product.Placement.test_entry
#print axioms TTOrder.Product.Placement.test_entry

-- TTOrder.Algebra.Module.Specialized
#check TTOrder.Product.Placement.base_entry
#print axioms TTOrder.Product.Placement.base_entry
#check TTOrder.Product.Placement.retained_disjoint
#print axioms TTOrder.Product.Placement.retained_disjoint
#check TTOrder.Product.Placement.specialized_rank
#print axioms TTOrder.Product.Placement.specialized_rank

-- TTOrder.Algebra.Module.Lift
#check TTOrder.Frozen.blocks_rank
#print axioms TTOrder.Frozen.blocks_rank
#check TTOrder.Frozen.coordinates_faithful
#print axioms TTOrder.Frozen.coordinates_faithful
#check TTOrder.Frozen.factorization
#print axioms TTOrder.Frozen.factorization
#check TTOrder.Frozen.open_lift_eq
#print axioms TTOrder.Frozen.open_lift_eq

-- TTOrder.Algebra.Module.Residual
#check TTOrder.Frozen.residual_cost
#print axioms TTOrder.Frozen.residual_cost
#check TTOrder.Frozen.restored_cost
#print axioms TTOrder.Frozen.restored_cost
#check TTOrder.Frozen.additional_rank
#print axioms TTOrder.Frozen.additional_rank

-- TTOrder.Algebra.Module.Actual
#check TTOrder.Product.Placement.dimension
#print axioms TTOrder.Product.Placement.dimension
#check TTOrder.Product.Placement.additional_rank
#print axioms TTOrder.Product.Placement.additional_rank

-- TTOrder.Algebra.Module.Absorb
#check TTOrder.Frozen.absorb_span
#print axioms TTOrder.Frozen.absorb_span
#check TTOrder.Frozen.absorb_left
#print axioms TTOrder.Frozen.absorb_left
#check TTOrder.Frozen.matrix_swap
#print axioms TTOrder.Frozen.matrix_swap
#check TTOrder.Frozen.absorb_right
#print axioms TTOrder.Frozen.absorb_right
#check TTOrder.eligible_absorb
#print axioms TTOrder.eligible_absorb

-- TTOrder.Algebra.Module.Restore
#check TTOrder.Product.Placement.restored_rank
#print axioms TTOrder.Product.Placement.restored_rank
#check TTOrder.Product.Placement.open_rank
#print axioms TTOrder.Product.Placement.open_rank
#check TTOrder.Product.Placement.absorb_left_rank
#print axioms TTOrder.Product.Placement.absorb_left_rank
#check TTOrder.Product.Placement.absorb_right_rank
#print axioms TTOrder.Product.Placement.absorb_right_rank

-- TTOrder.Algebra.Module
#check TTOrder.Product.Witness.frozen_budget
#print axioms TTOrder.Product.Witness.frozen_budget

-- TTOrder.Algebra.Example.Algebra
#check TTOrder.SwitchExample.basis_zero
#print axioms TTOrder.SwitchExample.basis_zero
#check TTOrder.SwitchExample.basis_one
#print axioms TTOrder.SwitchExample.basis_one
#check TTOrder.SwitchExample.basis_two
#print axioms TTOrder.SwitchExample.basis_two
#check TTOrder.SwitchExample.dimension
#print axioms TTOrder.SwitchExample.dimension
#check TTOrder.SwitchExample.square_zero
#print axioms TTOrder.SwitchExample.square_zero
#check TTOrder.SwitchExample.dual_eq
#print axioms TTOrder.SwitchExample.dual_eq

-- TTOrder.Algebra.Example.Polynomial
#check TTOrder.SwitchExample.polynomial
#print axioms TTOrder.SwitchExample.polynomial
#check TTOrder.SwitchExample.entry
#print axioms TTOrder.SwitchExample.entry
#check TTOrder.SwitchExample.mixed_swap
#print axioms TTOrder.SwitchExample.mixed_swap
#check TTOrder.SwitchExample.mixed_unit
#print axioms TTOrder.SwitchExample.mixed_unit
#check TTOrder.SwitchExample.mixed_nonunit
#print axioms TTOrder.SwitchExample.mixed_nonunit

-- TTOrder.Algebra.Example.Rank
#check TTOrder.SwitchExample.regular_apply
#print axioms TTOrder.SwitchExample.regular_apply
#check TTOrder.SwitchExample.rank_x
#print axioms TTOrder.SwitchExample.rank_x
#check TTOrder.SwitchExample.rank_y
#print axioms TTOrder.SwitchExample.rank_y
#check TTOrder.SwitchExample.rank_w
#print axioms TTOrder.SwitchExample.rank_w
#check TTOrder.SwitchExample.rank_t
#print axioms TTOrder.SwitchExample.rank_t
#check TTOrder.SwitchExample.rank_xy
#print axioms TTOrder.SwitchExample.rank_xy
#check TTOrder.SwitchExample.rank_wt
#print axioms TTOrder.SwitchExample.rank_wt
#check TTOrder.SwitchExample.rank_xyw
#print axioms TTOrder.SwitchExample.rank_xyw
#check TTOrder.SwitchExample.rank_ywt
#print axioms TTOrder.SwitchExample.rank_ywt
#check TTOrder.SwitchExample.rank_empty
#print axioms TTOrder.SwitchExample.rank_empty
#check TTOrder.SwitchExample.rank_all
#print axioms TTOrder.SwitchExample.rank_all

-- TTOrder.Algebra.Example.Movement
#check TTOrder.SwitchExample.mix_flip
#print axioms TTOrder.SwitchExample.mix_flip
#check TTOrder.SwitchExample.flip_flip
#print axioms TTOrder.SwitchExample.flip_flip
#check TTOrder.SwitchExample.dual_rank
#print axioms TTOrder.SwitchExample.dual_rank
#check TTOrder.SwitchExample.early_rank
#print axioms TTOrder.SwitchExample.early_rank
#check TTOrder.SwitchExample.late_rank
#print axioms TTOrder.SwitchExample.late_rank

-- TTOrder.Algebra.Example.Tensor
#check TTOrder.SwitchExample.bits_put
#print axioms TTOrder.SwitchExample.bits_put
#check TTOrder.SwitchExample.index_surjective
#print axioms TTOrder.SwitchExample.index_surjective
#check TTOrder.SwitchExample.pair_surjective
#print axioms TTOrder.SwitchExample.pair_surjective
#check TTOrder.SwitchExample.bits_patch
#print axioms TTOrder.SwitchExample.bits_patch
#check TTOrder.SwitchExample.fixed_rank
#print axioms TTOrder.SwitchExample.fixed_rank
#check TTOrder.SwitchExample.switching_rank
#print axioms TTOrder.SwitchExample.switching_rank

-- TTOrder.Algebra.Example.Profiles
#check TTOrder.SwitchExample.profile_mem
#print axioms TTOrder.SwitchExample.profile_mem
#check TTOrder.SwitchExample.regular_profile
#print axioms TTOrder.SwitchExample.regular_profile
#check TTOrder.SwitchExample.dual_profile
#print axioms TTOrder.SwitchExample.dual_profile
#check TTOrder.SwitchExample.switch_profile
#print axioms TTOrder.SwitchExample.switch_profile
#check TTOrder.SwitchExample.switch_walk
#print axioms TTOrder.SwitchExample.switch_walk

-- TTOrder.Algebra.Example
#check TTOrder.SwitchExample.first_rank
#print axioms TTOrder.SwitchExample.first_rank
#check TTOrder.SwitchExample.no_fixed
#print axioms TTOrder.SwitchExample.no_fixed
#check TTOrder.SwitchExample.switch_fits
#print axioms TTOrder.SwitchExample.switch_fits
#check TTOrder.switch_example
#print axioms TTOrder.switch_example

-- TTOrder.Algebra.Switch
#check TTOrder.no_backward_span
#print axioms TTOrder.no_backward_span
#check TTOrder.Frozen.fixMiddle_mem
#print axioms TTOrder.Frozen.fixMiddle_mem
#check TTOrder.Frozen.backwards_action
#print axioms TTOrder.Frozen.backwards_action
#check TTOrder.Frozen.backwards_span
#print axioms TTOrder.Frozen.backwards_span
#check TTOrder.one_switch
#print axioms TTOrder.one_switch
#check TTOrder.regular_persists
#print axioms TTOrder.regular_persists
#check TTOrder.Frozen.matching_switch
#print axioms TTOrder.Frozen.matching_switch
#check TTOrder.Product.Placement.nested_switch
#print axioms TTOrder.Product.Placement.nested_switch
#check TTOrder.Product.Placement.nested_regular
#print axioms TTOrder.Product.Placement.nested_regular

-- TTOrder.Cost.Oracle.Sparse.Determinant
#check TTOrder.Oracle.Sparse.used_subset
#print axioms TTOrder.Oracle.Sparse.used_subset
#check TTOrder.Oracle.Sparse.group_det
#print axioms TTOrder.Oracle.Sparse.group_det
#check TTOrder.Oracle.Sparse.small_support
#print axioms TTOrder.Oracle.Sparse.small_support
#check TTOrder.Oracle.sparse_det
#print axioms TTOrder.Oracle.sparse_det

-- TTOrder.Cost.Oracle.Sparse
#check TTOrder.Oracle.Sparse.prune_univ
#print axioms TTOrder.Oracle.Sparse.prune_univ
#check TTOrder.Oracle.Sparse.prune_retained
#print axioms TTOrder.Oracle.Sparse.prune_retained
#check TTOrder.Oracle.Sparse.prune_sum
#print axioms TTOrder.Oracle.Sparse.prune_sum
#check TTOrder.Oracle.Sparse.prune_axis
#print axioms TTOrder.Oracle.Sparse.prune_axis
#check TTOrder.Oracle.sparse_minor
#print axioms TTOrder.Oracle.sparse_minor
#check TTOrder.Oracle.sparse_grid_threshold
#print axioms TTOrder.Oracle.sparse_grid_threshold

-- TTOrder.Cost.Oracle.Lift
#check TTOrder.Oracle.lift_width
#print axioms TTOrder.Oracle.lift_width
#check TTOrder.Oracle.bundle_nil
#print axioms TTOrder.Oracle.bundle_nil
#check TTOrder.Oracle.bundle_cons
#print axioms TTOrder.Oracle.bundle_cons
#check TTOrder.Oracle.bundle_det
#print axioms TTOrder.Oracle.bundle_det
#check TTOrder.Oracle.bundle_test
#print axioms TTOrder.Oracle.bundle_test

-- TTOrder.Cost.Oracle.Reduce
#check TTOrder.Oracle.reduce_exists
#print axioms TTOrder.Oracle.reduce_exists
#check TTOrder.Oracle.reduce_subset
#print axioms TTOrder.Oracle.reduce_subset
#check TTOrder.Oracle.reduce_size
#print axioms TTOrder.Oracle.reduce_size
#check TTOrder.Oracle.reduce_vanish
#print axioms TTOrder.Oracle.reduce_vanish

-- TTOrder.Cost.Oracle.Sweep
#check TTOrder.Oracle.mem_expand
#print axioms TTOrder.Oracle.mem_expand
#check TTOrder.Oracle.sweep_card
#print axioms TTOrder.Oracle.sweep_card
#check TTOrder.Oracle.candidates_card
#print axioms TTOrder.Oracle.candidates_card
#check TTOrder.Oracle.bundle_agree
#print axioms TTOrder.Oracle.bundle_agree
#check TTOrder.Oracle.sweep_sound
#print axioms TTOrder.Oracle.sweep_sound
#check TTOrder.Oracle.sweep_vanish
#print axioms TTOrder.Oracle.sweep_vanish
#check TTOrder.Oracle.sweep_nonzero
#print axioms TTOrder.Oracle.sweep_nonzero

-- TTOrder.Upper.Restricted
#check TTOrder.factorOn_ne_zero
#print axioms TTOrder.factorOn_ne_zero
#check TTOrder.Restricted.mem_image
#print axioms TTOrder.Restricted.mem_image
#check TTOrder.Restricted.image_subset
#print axioms TTOrder.Restricted.image_subset
#check TTOrder.Restricted.image_univ
#print axioms TTOrder.Restricted.image_univ
#check TTOrder.Restricted.rank
#print axioms TTOrder.Restricted.rank
#check TTOrder.factorOn_rank
#print axioms TTOrder.factorOn_rank
#check TTOrder.factorOn_single
#print axioms TTOrder.factorOn_single
#check TTOrder.factorOn_walk_iff
#print axioms TTOrder.factorOn_walk_iff
#check TTOrder.factorOn_hasOrder_iff
#print axioms TTOrder.factorOn_hasOrder_iff
#check TTOrder.hasOrder_iff_factorOn
#print axioms TTOrder.hasOrder_iff_factorOn
#check TTOrder.factorOn_project
#print axioms TTOrder.factorOn_project
#check TTOrder.factorOn_concat
#print axioms TTOrder.factorOn_concat

-- TTOrder.Cost.Oracle.Menu
#check TTOrder.Oracle.sparseRead_support_le
#print axioms TTOrder.Oracle.sparseRead_support_le
#check TTOrder.Oracle.sparseRead_onto
#print axioms TTOrder.Oracle.sparseRead_onto
#check TTOrder.Oracle.menu_card
#print axioms TTOrder.Oracle.menu_card

-- TTOrder.Cost.Oracle.Threshold
#check TTOrder.Oracle.table_mem
#print axioms TTOrder.Oracle.table_mem
#check TTOrder.Oracle.table_of_mem
#print axioms TTOrder.Oracle.table_of_mem
#check TTOrder.Oracle.table_det
#print axioms TTOrder.Oracle.table_det
#check TTOrder.Oracle.row_witness
#print axioms TTOrder.Oracle.row_witness
#check TTOrder.Oracle.sweep_threshold
#print axioms TTOrder.Oracle.sweep_threshold

-- TTOrder.Cost.Oracle.Work
#check TTOrder.Oracle.trials_bound
#print axioms TTOrder.Oracle.trials_bound
#check TTOrder.Oracle.row_pivot
#print axioms TTOrder.Oracle.row_pivot
#check TTOrder.Oracle.compressed_threshold
#print axioms TTOrder.Oracle.compressed_threshold

-- TTOrder.Upper.Window.Cuts
#check TTOrder.Window.mem_completed
#print axioms TTOrder.Window.mem_completed
#check TTOrder.Window.mem_untouched
#print axioms TTOrder.Window.mem_untouched
#check TTOrder.Window.touched_iff
#print axioms TTOrder.Window.touched_iff
#check TTOrder.Window.cover
#print axioms TTOrder.Window.cover
#check TTOrder.Window.cover_card
#print axioms TTOrder.Window.cover_card
#check TTOrder.Window.completion
#print axioms TTOrder.Window.completion
#check TTOrder.Window.untouched_step
#print axioms TTOrder.Window.untouched_step
#check TTOrder.Window.of_walk
#print axioms TTOrder.Window.of_walk

-- TTOrder.Upper.Window.Candidates
#check TTOrder.Window.left_subset
#print axioms TTOrder.Window.left_subset
#check TTOrder.Window.right_subset
#print axioms TTOrder.Window.right_subset
#check TTOrder.Window.left_frozen
#print axioms TTOrder.Window.left_frozen
#check TTOrder.Window.right_frozen
#print axioms TTOrder.Window.right_frozen
#check TTOrder.Window.disjoint
#print axioms TTOrder.Window.disjoint
#check TTOrder.Window.mem_candidates
#print axioms TTOrder.Window.mem_candidates
#check TTOrder.Window.before
#print axioms TTOrder.Window.before
#check TTOrder.Window.after
#print axioms TTOrder.Window.after
#check TTOrder.Window.outside_groups
#print axioms TTOrder.Window.outside_groups
#check TTOrder.Window.candidate_count
#print axioms TTOrder.Window.candidate_count
#check TTOrder.Window.interior
#print axioms TTOrder.Window.interior
#check TTOrder.Window.open_between
#print axioms TTOrder.Window.open_between
#check TTOrder.Window.step
#print axioms TTOrder.Window.step
#check TTOrder.Window.induced
#print axioms TTOrder.Window.induced
#check TTOrder.Window.induced_cut
#print axioms TTOrder.Window.induced_cut
#check TTOrder.Window.exists_open
#print axioms TTOrder.Window.exists_open

-- TTOrder.Upper.Window.Tensor
#check TTOrder.Window.erase_rank
#print axioms TTOrder.Window.erase_rank
#check TTOrder.Window.project_block
#print axioms TTOrder.Window.project_block
#check TTOrder.Window.block_size
#print axioms TTOrder.Window.block_size
#check TTOrder.Window.open_subset
#print axioms TTOrder.Window.open_subset
#check TTOrder.Window.of_tensor
#print axioms TTOrder.Window.of_tensor
#check TTOrder.Window.local_bound
#print axioms TTOrder.Window.local_bound
#check TTOrder.Window.local_count
#print axioms TTOrder.Window.local_count
#check TTOrder.Window.reject
#print axioms TTOrder.Window.reject
#check TTOrder.Window.after_deletion
#print axioms TTOrder.Window.after_deletion

-- TTOrder.Upper.Window.Test
#check TTOrder.Window.value_base
#print axioms TTOrder.Window.value_base
#check TTOrder.Window.value_residual
#print axioms TTOrder.Window.value_residual
#check TTOrder.Window.value_eq
#print axioms TTOrder.Window.value_eq
#check TTOrder.Window.test_bound
#print axioms TTOrder.Window.test_bound

-- TTOrder.Upper.Window.Context
#check TTOrder.Window.context_separates
#print axioms TTOrder.Window.context_separates
#check TTOrder.Window.axes_disjoint
#print axioms TTOrder.Window.axes_disjoint
#check TTOrder.Window.placement_axes
#print axioms TTOrder.Window.placement_axes
#check TTOrder.Window.placement_context
#print axioms TTOrder.Window.placement_context
#check TTOrder.Window.context_bound
#print axioms TTOrder.Window.context_bound

-- TTOrder.Upper.Window.Stable
#check TTOrder.Window.constant_candidate
#print axioms TTOrder.Window.constant_candidate

-- TTOrder.Upper.Window.Persistence
#check TTOrder.Window.persists
#print axioms TTOrder.Window.persists
#check TTOrder.Window.three_candidate
#print axioms TTOrder.Window.three_candidate

-- TTOrder.Upper.Window.Whole
#check TTOrder.Window.split_whole
#print axioms TTOrder.Window.split_whole
#check TTOrder.Window.rank_whole
#print axioms TTOrder.Window.rank_whole

-- TTOrder.Upper.Window
#check TTOrder.Window.context_congr
#print axioms TTOrder.Window.context_congr
#check TTOrder.Window.restore_one
#print axioms TTOrder.Window.restore_one

-- TTOrder.Upper.Count.Intervals
#check TTOrder.innerWitness_exists
#print axioms TTOrder.innerWitness_exists
#check TTOrder.InnerWitness.small
#print axioms TTOrder.InnerWitness.small
#check TTOrder.inner_branching_bound
#print axioms TTOrder.inner_branching_bound
#check TTOrder.total_branching_bound
#print axioms TTOrder.total_branching_bound

-- TTOrder.Upper.Repair.Path
#check TTOrder.Repair.left_path
#print axioms TTOrder.Repair.left_path
#check TTOrder.Repair.right_path
#print axioms TTOrder.Repair.right_path
#check TTOrder.Repair.restore
#print axioms TTOrder.Repair.restore

-- TTOrder.Upper.Repair.Move
#check TTOrder.Product.Group.empty_axes
#print axioms TTOrder.Product.Group.empty_axes
#check TTOrder.Product.Group.move_left
#print axioms TTOrder.Product.Group.move_left
#check TTOrder.Product.Group.move_right
#print axioms TTOrder.Product.Group.move_right
#check TTOrder.Product.Group.restore_gap
#print axioms TTOrder.Product.Group.restore_gap

-- TTOrder.Upper.Repair.Gap
#check TTOrder.Repair.Gap.left_away
#print axioms TTOrder.Repair.Gap.left_away
#check TTOrder.Repair.Gap.right_away
#print axioms TTOrder.Repair.Gap.right_away
#check TTOrder.Repair.Gap.move
#print axioms TTOrder.Repair.Gap.move
#check TTOrder.Repair.Gap.next
#print axioms TTOrder.Repair.Gap.next
#check TTOrder.Repair.Gap.insert_path
#print axioms TTOrder.Repair.Gap.insert_path

-- TTOrder.Upper.Repair.Bridge
#check TTOrder.Repair.bridge
#print axioms TTOrder.Repair.bridge

-- TTOrder.Upper.Selection.Ranks
#check TTOrder.Selection.equiv_rank
#print axioms TTOrder.Selection.equiv_rank
#check TTOrder.Selection.sum_rank
#print axioms TTOrder.Selection.sum_rank
#check TTOrder.Selection.prod_rank
#print axioms TTOrder.Selection.prod_rank
#check TTOrder.Selection.line_rank
#print axioms TTOrder.Selection.line_rank

-- TTOrder.Upper.Selection.Kind
#check TTOrder.Selection.classify
#print axioms TTOrder.Selection.classify
#check TTOrder.Selection.unique_two
#print axioms TTOrder.Selection.unique_two
#check TTOrder.Selection.realized_rank
#print axioms TTOrder.Selection.realized_rank
#check TTOrder.Selection.frozen_rank
#print axioms TTOrder.Selection.frozen_rank

-- TTOrder.Upper.Selection.Characters
#check TTOrder.Selection.character_coordinates
#print axioms TTOrder.Selection.character_coordinates
#check TTOrder.Selection.split_rank
#print axioms TTOrder.Selection.split_rank
#check TTOrder.Selection.char_pos
#print axioms TTOrder.Selection.char_pos
#check TTOrder.Selection.character_ranks
#print axioms TTOrder.Selection.character_ranks
#check TTOrder.Selection.two_tests
#print axioms TTOrder.Selection.two_tests
#check TTOrder.Selection.same_character
#print axioms TTOrder.Selection.same_character
#check TTOrder.Selection.residual_rank
#print axioms TTOrder.Selection.residual_rank

-- TTOrder.Upper.Selection.Block
#check TTOrder.Selection.block_val
#print axioms TTOrder.Selection.block_val
#check TTOrder.Selection.block_base
#print axioms TTOrder.Selection.block_base
#check TTOrder.Selection.block_inter
#print axioms TTOrder.Selection.block_inter
#check TTOrder.Selection.block_flip
#print axioms TTOrder.Selection.block_flip

-- TTOrder.Upper.Selection.Orders
#check TTOrder.Selection.end_rank
#print axioms TTOrder.Selection.end_rank
#check TTOrder.Selection.test_inter
#print axioms TTOrder.Selection.test_inter
#check TTOrder.Selection.of_interior
#print axioms TTOrder.Selection.of_interior
#check TTOrder.Selection.plus_regular
#print axioms TTOrder.Selection.plus_regular
#check TTOrder.Selection.reverse_regular
#print axioms TTOrder.Selection.reverse_regular

-- TTOrder.Upper.Selection.Context
#check TTOrder.Selection.block_eq_group
#print axioms TTOrder.Selection.block_eq_group
#check TTOrder.Selection.placement_rank
#print axioms TTOrder.Selection.placement_rank
#check TTOrder.Selection.context_eq
#print axioms TTOrder.Selection.context_eq
#check TTOrder.Selection.block_eq_value
#print axioms TTOrder.Selection.block_eq_value
#check TTOrder.Selection.test_frozen
#print axioms TTOrder.Selection.test_frozen

-- TTOrder.Upper.Repair.Insert
#check TTOrder.Repair.transfer_type
#print axioms TTOrder.Repair.transfer_type
#check TTOrder.Repair.insert_block
#print axioms TTOrder.Repair.insert_block
#check TTOrder.Repair.restore_order
#print axioms TTOrder.Repair.restore_order

-- TTOrder.Upper.Selection.Dominance
#check TTOrder.Selection.dominated_mem
#print axioms TTOrder.Selection.dominated_mem
#check TTOrder.Selection.maximal
#print axioms TTOrder.Selection.maximal
#check TTOrder.Selection.half
#print axioms TTOrder.Selection.half
#check TTOrder.Selection.all_of_comparable
#print axioms TTOrder.Selection.all_of_comparable
#check TTOrder.Selection.regular_of_viable
#print axioms TTOrder.Selection.regular_of_viable
#check TTOrder.Selection.distinguishing
#print axioms TTOrder.Selection.distinguishing
#check TTOrder.Selection.width_two
#print axioms TTOrder.Selection.width_two
#check TTOrder.Selection.comparable_three
#print axioms TTOrder.Selection.comparable_three
#check TTOrder.Selection.max_score
#print axioms TTOrder.Selection.max_score
#check TTOrder.Selection.choose_star
#print axioms TTOrder.Selection.choose_star

-- TTOrder.Upper.Repair.Trials
#check TTOrder.Repair.full_covers
#print axioms TTOrder.Repair.full_covers
#check TTOrder.Repair.full_exists
#print axioms TTOrder.Repair.full_exists
#check TTOrder.Repair.cover_types
#print axioms TTOrder.Repair.cover_types
#check TTOrder.Repair.stored_exists
#print axioms TTOrder.Repair.stored_exists
#check TTOrder.Repair.trials_bound
#print axioms TTOrder.Repair.trials_bound
#check TTOrder.Repair.mem_trials
#print axioms TTOrder.Repair.mem_trials

-- TTOrder.Upper.Repair.Success
#check TTOrder.Repair.success
#print axioms TTOrder.Repair.success

-- TTOrder.Upper.Selection.Pass
#check TTOrder.Selection.induced_order
#print axioms TTOrder.Selection.induced_order
#check TTOrder.Selection.opening
#print axioms TTOrder.Selection.opening
#check TTOrder.Selection.fixed_split
#print axioms TTOrder.Selection.fixed_split
#check TTOrder.Selection.adjacent
#print axioms TTOrder.Selection.adjacent

-- TTOrder.Upper.Selection.Stable
#check TTOrder.Selection.two_candidate
#print axioms TTOrder.Selection.two_candidate
#check TTOrder.Selection.label_three
#print axioms TTOrder.Selection.label_three
#check TTOrder.Selection.three_candidate
#print axioms TTOrder.Selection.three_candidate

-- TTOrder.Upper.Selection
#check TTOrder.Selection.usable
#print axioms TTOrder.Selection.usable

-- TTOrder.Upper.Repair.Length
#check TTOrder.Walk.length
#print axioms TTOrder.Walk.length
#check TTOrder.Walk.length_bound
#print axioms TTOrder.Walk.length_bound
#check TTOrder.Repair.shorten
#print axioms TTOrder.Repair.shorten
#check TTOrder.Repair.short_exists
#print axioms TTOrder.Repair.short_exists
#check TTOrder.Repair.trials_length
#print axioms TTOrder.Repair.trials_length

-- TTOrder.Upper.Repair
#check TTOrder.repair_at
#print axioms TTOrder.repair_at
#check TTOrder.delete_repair
#print axioms TTOrder.delete_repair
#check TTOrder.large_family_step
#print axioms TTOrder.large_family_step

-- TTOrder.Upper.Strong.Boundary
#check TTOrder.Selection.selected_rank_le
#print axioms TTOrder.Selection.selected_rank_le
#check TTOrder.Selection.selected_union_rank_le
#print axioms TTOrder.Selection.selected_union_rank_le
#check TTOrder.Selection.selected_union_rank
#print axioms TTOrder.Selection.selected_union_rank
#check TTOrder.Selection.selected_boundary
#print axioms TTOrder.Selection.selected_boundary
#check TTOrder.Selection.selected_interior
#print axioms TTOrder.Selection.selected_interior

-- TTOrder.Upper.Strong.Test
#check TTOrder.Selection.regular_context
#print axioms TTOrder.Selection.regular_context
#check TTOrder.Selection.regular_cut
#print axioms TTOrder.Selection.regular_cut

-- TTOrder.Upper.Strong
#check TTOrder.Selection.RegularInterval.walk
#print axioms TTOrder.Selection.RegularInterval.walk
#check TTOrder.Selection.RegularInterval.internal
#print axioms TTOrder.Selection.RegularInterval.internal
#check TTOrder.Selection.RegularInterval.viable
#print axioms TTOrder.Selection.RegularInterval.viable
#check TTOrder.Selection.RegularInterval.reuse
#print axioms TTOrder.Selection.RegularInterval.reuse
#check TTOrder.Selection.RegularInterval.cached
#print axioms TTOrder.Selection.RegularInterval.cached
#check TTOrder.Selection.regular_interval_at
#print axioms TTOrder.Selection.regular_interval_at
#check TTOrder.Selection.regular_interval
#print axioms TTOrder.Selection.regular_interval
#check TTOrder.Selection.regular_smaller
#print axioms TTOrder.Selection.regular_smaller

-- TTOrder.Upper.Auxiliary.Coordinates
#check TTOrder.Auxiliary.axis_injective
#print axioms TTOrder.Auxiliary.axis_injective
#check TTOrder.Auxiliary.labels_pack
#print axioms TTOrder.Auxiliary.labels_pack
#check TTOrder.Auxiliary.mem_cut
#print axioms TTOrder.Auxiliary.mem_cut
#check TTOrder.Auxiliary.left_mem
#print axioms TTOrder.Auxiliary.left_mem
#check TTOrder.Auxiliary.right_notMem
#print axioms TTOrder.Auxiliary.right_notMem
#check TTOrder.Auxiliary.start_subset
#print axioms TTOrder.Auxiliary.start_subset
#check TTOrder.Auxiliary.diff
#print axioms TTOrder.Auxiliary.diff
#check TTOrder.Auxiliary.diff_card
#print axioms TTOrder.Auxiliary.diff_card
#check TTOrder.Auxiliary.tensor_rank
#print axioms TTOrder.Auxiliary.tensor_rank

-- TTOrder.Upper.Auxiliary.Endpoints
#check TTOrder.Auxiliary.endpoints
#print axioms TTOrder.Auxiliary.endpoints
#check TTOrder.Auxiliary.partial_eq
#print axioms TTOrder.Auxiliary.partial_eq

-- TTOrder.Upper.Auxiliary.Models
#check TTOrder.Auxiliary.Three.matrix_one
#print axioms TTOrder.Auxiliary.Three.matrix_one
#check TTOrder.Auxiliary.Three.legal
#print axioms TTOrder.Auxiliary.Three.legal
#check TTOrder.Auxiliary.Three.matrix_rank
#print axioms TTOrder.Auxiliary.Three.matrix_rank

-- TTOrder.Upper.Auxiliary.Realize
#check TTOrder.Auxiliary.value_selected
#print axioms TTOrder.Auxiliary.value_selected
#check TTOrder.Auxiliary.value_one
#print axioms TTOrder.Auxiliary.value_one
#check TTOrder.Auxiliary.block_mix
#print axioms TTOrder.Auxiliary.block_mix
#check TTOrder.Auxiliary.value_mix
#print axioms TTOrder.Auxiliary.value_mix
#check TTOrder.Auxiliary.cut_test
#print axioms TTOrder.Auxiliary.cut_test
#check TTOrder.Auxiliary.selected_endpoints
#print axioms TTOrder.Auxiliary.selected_endpoints
#check TTOrder.Auxiliary.target_rank
#print axioms TTOrder.Auxiliary.target_rank

-- TTOrder.Upper.Auxiliary.Path
#check TTOrder.Auxiliary.map_decode
#print axioms TTOrder.Auxiliary.map_decode
#check TTOrder.Auxiliary.walk_iff
#print axioms TTOrder.Auxiliary.walk_iff
#check TTOrder.Auxiliary.solve
#print axioms TTOrder.Auxiliary.solve

-- TTOrder.Upper.Auxiliary
#check TTOrder.Auxiliary.solve_three
#print axioms TTOrder.Auxiliary.solve_three
#check TTOrder.Auxiliary.reconstruct
#print axioms TTOrder.Auxiliary.reconstruct
#check TTOrder.Auxiliary.solve_regular
#print axioms TTOrder.Auxiliary.solve_regular
#check TTOrder.Auxiliary.solve_plus
#print axioms TTOrder.Auxiliary.solve_plus
#check TTOrder.Auxiliary.solve_dual
#print axioms TTOrder.Auxiliary.solve_dual

-- TTOrder.Upper.Search.Last
#check TTOrder.Search.append_last
#print axioms TTOrder.Search.append_last
#check TTOrder.Search.last_move
#print axioms TTOrder.Search.last_move
#check TTOrder.Search.single
#print axioms TTOrder.Search.single

-- TTOrder.Upper.Search.Node
#check TTOrder.Search.stop_valid
#print axioms TTOrder.Search.stop_valid
#check TTOrder.Search.step_valid
#print axioms TTOrder.Search.step_valid
#check TTOrder.Search.branch_valid
#print axioms TTOrder.Search.branch_valid

-- TTOrder.Upper.Search.Tensor
#check TTOrder.Search.local_rule
#print axioms TTOrder.Search.local_rule
#check TTOrder.Search.key_bound
#print axioms TTOrder.Search.key_bound

-- TTOrder.Upper.Search.Lookup
#check TTOrder.Search.candidate_mem
#print axioms TTOrder.Search.candidate_mem
#check TTOrder.Search.candidate_complete
#print axioms TTOrder.Search.candidate_complete
#check TTOrder.Search.lookup_correct
#print axioms TTOrder.Search.lookup_correct
#check TTOrder.Search.candidates_bound
#print axioms TTOrder.Search.candidates_bound

-- TTOrder.Upper.Search.Closure
#check TTOrder.Search.reached_root
#print axioms TTOrder.Search.reached_root
#check TTOrder.Search.reached_child
#print axioms TTOrder.Search.reached_child
#check TTOrder.Search.reached_mono
#print axioms TTOrder.Search.reached_mono
#check TTOrder.Search.Schedule.inside
#print axioms TTOrder.Search.Schedule.inside
#check TTOrder.Search.Schedule.valid
#print axioms TTOrder.Search.Schedule.valid
#check TTOrder.Search.Schedule.new_size
#print axioms TTOrder.Search.Schedule.new_size
#check TTOrder.Search.Schedule.closed
#print axioms TTOrder.Search.Schedule.closed

-- TTOrder.Upper.Search.Size
#check TTOrder.Search.Schedule.one_layer
#print axioms TTOrder.Search.Schedule.one_layer
#check TTOrder.Search.Schedule.iter_bound
#print axioms TTOrder.Search.Schedule.iter_bound
#check TTOrder.Search.Schedule.nodes
#print axioms TTOrder.Search.Schedule.nodes
#check TTOrder.Search.tensor_schedule
#print axioms TTOrder.Search.tensor_schedule

-- TTOrder.Upper.Search.Table
#check TTOrder.Search.Schedule.entry
#print axioms TTOrder.Search.Schedule.entry
#check TTOrder.Search.Schedule.result
#print axioms TTOrder.Search.Schedule.result
#check TTOrder.Search.Schedule.tested
#print axioms TTOrder.Search.Schedule.tested
#check TTOrder.Search.Schedule.visits
#print axioms TTOrder.Search.Schedule.visits

-- TTOrder.Upper.Search
#check TTOrder.BoundedTable.entries
#print axioms TTOrder.BoundedTable.entries
#check TTOrder.solve_interval
#print axioms TTOrder.solve_interval
#check TTOrder.solve_interior
#print axioms TTOrder.solve_interior
#check TTOrder.solve_root
#print axioms TTOrder.solve_root
#check TTOrder.assemble_correct
#print axioms TTOrder.assemble_correct
#check TTOrder.solve_four
#print axioms TTOrder.solve_four

-- TTOrder.Upper.Search.Memo
#check TTOrder.Search.Saved.read
#print axioms TTOrder.Search.Saved.read
#check TTOrder.Search.ready_exists
#print axioms TTOrder.Search.ready_exists
#check TTOrder.Search.total_entries
#print axioms TTOrder.Search.total_entries

-- TTOrder.Upper.Search.Orders
#check TTOrder.Search.request_regular
#print axioms TTOrder.Search.request_regular
#check TTOrder.Search.request_correct
#print axioms TTOrder.Search.request_correct
#check TTOrder.Search.lists_short
#print axioms TTOrder.Search.lists_short

-- TTOrder.Upper.Search.Choose
#check TTOrder.Search.detected
#print axioms TTOrder.Search.detected
#check TTOrder.Search.observed_mono
#print axioms TTOrder.Search.observed_mono
#check TTOrder.Search.below_eq
#print axioms TTOrder.Search.below_eq
#check TTOrder.Search.delete_with
#print axioms TTOrder.Search.delete_with
#check TTOrder.Search.delete_largest
#print axioms TTOrder.Search.delete_largest

-- TTOrder.Upper.Search.Rule
#check TTOrder.Search.rule_exists
#print axioms TTOrder.Search.rule_exists
#check TTOrder.Search.Rule.sound
#print axioms TTOrder.Search.Rule.sound

-- TTOrder.Upper.Search.Stage
#check TTOrder.Search.program_exists
#print axioms TTOrder.Search.program_exists
#check TTOrder.Search.Program.bounded
#print axioms TTOrder.Search.Program.bounded
#check TTOrder.Search.stages_exist
#print axioms TTOrder.Search.stages_exist
#check TTOrder.Search.Stage.ready
#print axioms TTOrder.Search.Stage.ready
#check TTOrder.Search.root_exists
#print axioms TTOrder.Search.root_exists
#check TTOrder.Search.Built.sound
#print axioms TTOrder.Search.Built.sound

-- TTOrder.Upper.Search.Total
#check TTOrder.Search.mem_keys
#print axioms TTOrder.Search.mem_keys
#check TTOrder.Search.key_card_lt
#print axioms TTOrder.Search.key_card_lt
#check TTOrder.Search.keys_bound
#print axioms TTOrder.Search.keys_bound
#check TTOrder.Search.Built.saved
#print axioms TTOrder.Search.Built.saved
#check TTOrder.Search.Built.totals
#print axioms TTOrder.Search.Built.totals
#check TTOrder.Search.certified_exists
#print axioms TTOrder.Search.certified_exists

-- TTOrder.Upper.Small
#check TTOrder.table_exists
#print axioms TTOrder.table_exists
#check TTOrder.TableOutput.correct
#print axioms TTOrder.TableOutput.correct
#check TTOrder.solve_small_over
#print axioms TTOrder.solve_small_over
#check TTOrder.solve_small
#print axioms TTOrder.solve_small

-- TTOrder.Cost.Deterministic
#check TTOrder.Train.Pad.partial_old
#print axioms TTOrder.Train.Pad.partial_old
#check TTOrder.Train.Pad.partial_row
#print axioms TTOrder.Train.Pad.partial_row
#check TTOrder.Train.Pad.deterministic_suffix
#print axioms TTOrder.Train.Pad.deterministic_suffix
#check TTOrder.Train.Deterministic.pad
#print axioms TTOrder.Train.Deterministic.pad
#check TTOrder.Train.Deterministic.run_binary
#print axioms TTOrder.Train.Deterministic.run_binary

-- TTOrder.Clock.Uniform
#check TTOrder.Input.Deterministic.general
#print axioms TTOrder.Input.Deterministic.general
#check TTOrder.deterministic_input
#print axioms TTOrder.deterministic_input
#check TTOrder.packing_order_uniform
#print axioms TTOrder.packing_order_uniform
#check TTOrder.uniform_gap
#print axioms TTOrder.uniform_gap

-- TTOrder.Cost.Encoding.Bits
#check TTOrder.Encoding.count_append
#print axioms TTOrder.Encoding.count_append
#check TTOrder.Encoding.read_frame
#print axioms TTOrder.Encoding.read_frame
#check TTOrder.Encoding.count_spec
#print axioms TTOrder.Encoding.count_spec
#check TTOrder.Encoding.read_frame_iff
#print axioms TTOrder.Encoding.read_frame_iff
#check TTOrder.Encoding.value_bits
#print axioms TTOrder.Encoding.value_bits
#check TTOrder.Encoding.natCode_length
#print axioms TTOrder.Encoding.natCode_length
#check TTOrder.Encoding.natCode_pos
#print axioms TTOrder.Encoding.natCode_pos
#check TTOrder.Encoding.read_nat
#print axioms TTOrder.Encoding.read_nat
#check TTOrder.Encoding.read_nat_iff
#print axioms TTOrder.Encoding.read_nat_iff

-- TTOrder.Cost.Encoding.Train
#check TTOrder.Encoding.entries_length
#print axioms TTOrder.Encoding.entries_length
#check TTOrder.Encoding.entry_at
#print axioms TTOrder.Encoding.entry_at
#check TTOrder.Encoding.entry_mem
#print axioms TTOrder.Encoding.entry_mem
#check TTOrder.Encoding.rights_length
#print axioms TTOrder.Encoding.rights_length
#check TTOrder.Encoding.rights_get
#print axioms TTOrder.Encoding.rights_get
#check TTOrder.Encoding.final_bond
#print axioms TTOrder.Encoding.final_bond
#check TTOrder.Encoding.rights_last
#print axioms TTOrder.Encoding.rights_last
#check TTOrder.Encoding.bond_le_width
#print axioms TTOrder.Encoding.bond_le_width

-- TTOrder.Cost.Encoding.Bounds
#check TTOrder.Encoding.word_count
#print axioms TTOrder.Encoding.word_count
#check TTOrder.Encoding.word_bound
#print axioms TTOrder.Encoding.word_bound
#check TTOrder.Encoding.slot_count
#print axioms TTOrder.Encoding.slot_count
#check TTOrder.Encoding.shape
#print axioms TTOrder.Encoding.shape
#check TTOrder.Encoding.entries_le_bits
#print axioms TTOrder.Encoding.entries_le_bits
#check TTOrder.Encoding.coefficient_bits
#print axioms TTOrder.Encoding.coefficient_bits
#check TTOrder.Encoding.header_pos
#print axioms TTOrder.Encoding.header_pos
#check TTOrder.Encoding.width_le_bits
#print axioms TTOrder.Encoding.width_le_bits
#check TTOrder.Encoding.train_bounds
#print axioms TTOrder.Encoding.train_bounds
#check TTOrder.Encoding.input_bounds
#print axioms TTOrder.Encoding.input_bounds

-- TTOrder.Cost.Encoding.Reader
#check TTOrder.Encoding.injective_of_read
#print axioms TTOrder.Encoding.injective_of_read
#check TTOrder.Encoding.Code.framed_has_reader
#print axioms TTOrder.Encoding.Code.framed_has_reader
#check TTOrder.Encoding.Reader.collect_append
#print axioms TTOrder.Encoding.Reader.collect_append
#check TTOrder.Encoding.Reader.many_append
#print axioms TTOrder.Encoding.Reader.many_append
#check TTOrder.Encoding.Reader.many_length
#print axioms TTOrder.Encoding.Reader.many_length

-- TTOrder.Cost.Encoding.Cores
#check TTOrder.Encoding.recover_entries
#print axioms TTOrder.Encoding.recover_entries
#check TTOrder.Encoding.read_core
#print axioms TTOrder.Encoding.read_core
#check TTOrder.Encoding.reject_short_core
#print axioms TTOrder.Encoding.reject_short_core
#check TTOrder.Encoding.read_tail
#print axioms TTOrder.Encoding.read_tail

-- TTOrder.Cost.Encoding.Scalars
#check TTOrder.Encoding.signed_abs
#print axioms TTOrder.Encoding.signed_abs
#check TTOrder.Encoding.read_rat
#print axioms TTOrder.Encoding.read_rat
#check TTOrder.Encoding.rational_length
#print axioms TTOrder.Encoding.rational_length
#check TTOrder.Encoding.fixed_injective
#print axioms TTOrder.Encoding.fixed_injective
#check TTOrder.Encoding.fixed_length
#print axioms TTOrder.Encoding.fixed_length
#check TTOrder.Encoding.read_fixed
#print axioms TTOrder.Encoding.read_fixed

-- TTOrder.Cost.Encoding.Header
#check TTOrder.Encoding.shape_rights
#print axioms TTOrder.Encoding.shape_rights
#check TTOrder.Encoding.read_dimensions
#print axioms TTOrder.Encoding.read_dimensions
#check TTOrder.Encoding.read_header
#print axioms TTOrder.Encoding.read_header
#check TTOrder.Encoding.reject_short_header
#print axioms TTOrder.Encoding.reject_short_header
#check TTOrder.Encoding.read_order
#print axioms TTOrder.Encoding.read_order
#check TTOrder.Encoding.encode_prefix
#print axioms TTOrder.Encoding.encode_prefix
#check TTOrder.Encoding.encode_injective
#print axioms TTOrder.Encoding.encode_injective

-- TTOrder.Cost.Encoding.Input
#check TTOrder.Encoding.Input.size_bounds
#print axioms TTOrder.Encoding.Input.size_bounds
#check TTOrder.Encoding.Input.dimensions_map
#print axioms TTOrder.Encoding.Input.dimensions_map
#check TTOrder.Encoding.Input.read_body
#print axioms TTOrder.Encoding.Input.read_body
#check TTOrder.Encoding.Input.parse_write
#print axioms TTOrder.Encoding.Input.parse_write
#check TTOrder.Encoding.Input.decode_write
#print axioms TTOrder.Encoding.Input.decode_write
#check TTOrder.Encoding.Input.decode_iff
#print axioms TTOrder.Encoding.Input.decode_iff
#check TTOrder.Encoding.Input.write_injective
#print axioms TTOrder.Encoding.Input.write_injective
#check TTOrder.Encoding.Input.reject_iff
#print axioms TTOrder.Encoding.Input.reject_iff
#check TTOrder.Encoding.Input.read_bounds
#print axioms TTOrder.Encoding.Input.read_bounds
#check TTOrder.Encoding.Input.reject_suffix
#print axioms TTOrder.Encoding.Input.reject_suffix
#check TTOrder.Encoding.Input.rational_bounds
#print axioms TTOrder.Encoding.Input.rational_bounds

-- TTOrder.Cost.Encoding.Order
#check TTOrder.Encoding.rename_data
#print axioms TTOrder.Encoding.rename_data
#check TTOrder.Encoding.rename_encode
#print axioms TTOrder.Encoding.rename_encode
#check TTOrder.Encoding.rename_run
#print axioms TTOrder.Encoding.rename_run
#check TTOrder.Encoding.decode_order
#print axioms TTOrder.Encoding.decode_order

-- TTOrder.Upper.Search.Global
#check TTOrder.Search.table_mono
#print axioms TTOrder.Search.table_mono
#check TTOrder.Search.row_mono
#print axioms TTOrder.Search.row_mono
#check TTOrder.Search.table_add
#print axioms TTOrder.Search.table_add
#check TTOrder.Search.row_add
#print axioms TTOrder.Search.row_add
#check TTOrder.Search.sum_rows_le
#print axioms TTOrder.Search.sum_rows_le
#check TTOrder.Search.component_rows
#print axioms TTOrder.Search.component_rows
#check TTOrder.Search.forest_rows
#print axioms TTOrder.Search.forest_rows

-- TTOrder.Cost.Encoding.Answer
#check TTOrder.TableOutput.within
#print axioms TTOrder.TableOutput.within
#check TTOrder.search_tables
#print axioms TTOrder.search_tables
#check TTOrder.Encoding.Input.on_bits
#print axioms TTOrder.Encoding.Input.on_bits

-- TTOrder.Paper
#check TTOrder.Within.tableOutput
#print axioms TTOrder.Within.tableOutput
#check TTOrder.zero_order
#print axioms TTOrder.zero_order
#check TTOrder.Within.answer
#print axioms TTOrder.Within.answer
#check TTOrder.search_through_four
#print axioms TTOrder.search_through_four
#check TTOrder.uniform_rank_gap
#print axioms TTOrder.uniform_rank_gap

-- TTOrder.Cost.ClockBits.Size
#check TTOrder.Encoding.natCode_length_le
#print axioms TTOrder.Encoding.natCode_length_le
#check TTOrder.Encoding.flatMap_length_le
#print axioms TTOrder.Encoding.flatMap_length_le
#check TTOrder.Encoding.header_length_le
#print axioms TTOrder.Encoding.header_length_le
#check TTOrder.Encoding.slot_count_le
#print axioms TTOrder.Encoding.slot_count_le
#check TTOrder.Encoding.encode_length_le
#print axioms TTOrder.Encoding.encode_length_le
#check TTOrder.Encoding.coefficients_binary
#print axioms TTOrder.Encoding.coefficients_binary
#check TTOrder.Encoding.deterministic_length_le
#print axioms TTOrder.Encoding.deterministic_length_le

-- TTOrder.Cost.ClockBits.Reindex
#check TTOrder.Encoding.cutRank_reindex
#print axioms TTOrder.Encoding.cutRank_reindex
#check TTOrder.Encoding.fits_reindex
#print axioms TTOrder.Encoding.fits_reindex
#check TTOrder.Encoding.hasOrder_reindex
#print axioms TTOrder.Encoding.hasOrder_reindex
#check TTOrder.Encoding.accepts_iff_of_decode
#print axioms TTOrder.Encoding.accepts_iff_of_decode
#check TTOrder.Encoding.accepts_encode
#print axioms TTOrder.Encoding.accepts_encode

-- TTOrder.Cost.ClockBits.Decoded
#check TTOrder.Encoding.rename_deterministic
#print axioms TTOrder.Encoding.rename_deterministic
#check TTOrder.Encoding.decode_deterministic
#print axioms TTOrder.Encoding.decode_deterministic
#check TTOrder.Encoding.optimum_reindex
#print axioms TTOrder.Encoding.optimum_reindex

-- TTOrder.Cost.ClockBits
#check TTOrder.ClockBits.axis_count
#print axioms TTOrder.ClockBits.axis_count
#check TTOrder.ClockBits.axis_count_valid
#print axioms TTOrder.ClockBits.axis_count_valid
#check TTOrder.ClockBits.axis_count_total
#print axioms TTOrder.ClockBits.axis_count_total
#check TTOrder.ClockBits.budget_rational
#print axioms TTOrder.ClockBits.budget_rational
#check TTOrder.ClockBits.budget_finite
#print axioms TTOrder.ClockBits.budget_finite
#check TTOrder.ClockBits.write_size
#print axioms TTOrder.ClockBits.write_size
#check TTOrder.ClockBits.write_valid
#print axioms TTOrder.ClockBits.write_valid
#check TTOrder.ClockBits.write_bound
#print axioms TTOrder.ClockBits.write_bound
#check TTOrder.ClockBits.write_invalid
#print axioms TTOrder.ClockBits.write_invalid
#check TTOrder.ClockBits.decode_write
#print axioms TTOrder.ClockBits.decode_write
#check TTOrder.ClockBits.accepts_iff
#print axioms TTOrder.ClockBits.accepts_iff
#check TTOrder.ClockBits.unary_bits
#print axioms TTOrder.ClockBits.unary_bits
#check TTOrder.ClockBits.uniform_decoded_gap
#print axioms TTOrder.ClockBits.uniform_decoded_gap

-- TTOrder.Cost.Path.Run
#check TTOrder.Path.run_append
#print axioms TTOrder.Path.run_append
#check TTOrder.Path.run_nil
#print axioms TTOrder.Path.run_nil
#check TTOrder.Path.run_cons
#print axioms TTOrder.Path.run_cons
#check TTOrder.Path.run_none
#print axioms TTOrder.Path.run_none

-- TTOrder.Cost.Path.Register
#check TTOrder.Path.recovered
#print axioms TTOrder.Path.recovered
#check TTOrder.Path.item_eval
#print axioms TTOrder.Path.item_eval
#check TTOrder.Path.clock_eval
#print axioms TTOrder.Path.clock_eval
#check TTOrder.Path.live_label
#print axioms TTOrder.Path.live_label
#check TTOrder.Path.live_end
#print axioms TTOrder.Path.live_end

-- TTOrder.Cost.Path.Sectors
#check TTOrder.Path.last_slot
#print axioms TTOrder.Path.last_slot
#check TTOrder.Path.matched_iff
#print axioms TTOrder.Path.matched_iff
#check TTOrder.Path.value_step
#print axioms TTOrder.Path.value_step
#check TTOrder.Path.last_value
#print axioms TTOrder.Path.last_value
#check TTOrder.Path.along_of_sector
#print axioms TTOrder.Path.along_of_sector
#check TTOrder.Path.along_step
#print axioms TTOrder.Path.along_step
#check TTOrder.Path.sector_iff
#print axioms TTOrder.Path.sector_iff

-- TTOrder.Cost.Path.Scan
#check TTOrder.Path.scan
#print axioms TTOrder.Path.scan

-- TTOrder.Cost.Path.Ends
#check TTOrder.Path.left_axes
#print axioms TTOrder.Path.left_axes
#check TTOrder.Path.right_axes
#print axioms TTOrder.Path.right_axes
#check TTOrder.Path.left_tokens
#print axioms TTOrder.Path.left_tokens
#check TTOrder.Path.right_tokens
#print axioms TTOrder.Path.right_tokens
#check TTOrder.Path.run_left
#print axioms TTOrder.Path.run_left
#check TTOrder.Path.run_right
#print axioms TTOrder.Path.run_right

-- TTOrder.Cost.Auxiliary.Batch
#check TTOrder.Auxiliary.Batch.length
#print axioms TTOrder.Auxiliary.Batch.length
#check TTOrder.Auxiliary.Batch.ordered
#print axioms TTOrder.Auxiliary.Batch.ordered
#check TTOrder.Auxiliary.Batch.full
#print axioms TTOrder.Auxiliary.Batch.full
#check TTOrder.Auxiliary.Batch.tail_run
#print axioms TTOrder.Auxiliary.Batch.tail_run
#check TTOrder.Auxiliary.Batch.close_run
#print axioms TTOrder.Auxiliary.Batch.close_run
#check TTOrder.Auxiliary.Batch.build_eval
#print axioms TTOrder.Auxiliary.Batch.build_eval
#check TTOrder.Auxiliary.Batch.dims
#print axioms TTOrder.Auxiliary.Batch.dims
#check TTOrder.Auxiliary.Batch.tail_bonds
#print axioms TTOrder.Auxiliary.Batch.tail_bonds
#check TTOrder.Auxiliary.Batch.close_bond
#print axioms TTOrder.Auxiliary.Batch.close_bond
#check TTOrder.Auxiliary.Batch.bounded
#print axioms TTOrder.Auxiliary.Batch.bounded
#check TTOrder.Auxiliary.Batch.tail_slots
#print axioms TTOrder.Auxiliary.Batch.tail_slots
#check TTOrder.Auxiliary.Batch.slots
#print axioms TTOrder.Auxiliary.Batch.slots

-- TTOrder.Cost.Auxiliary.Coordinates
#check TTOrder.Auxiliary.Compressed.cov_weights
#print axioms TTOrder.Auxiliary.Compressed.cov_weights
#check TTOrder.Auxiliary.Compressed.anchor_injective
#print axioms TTOrder.Auxiliary.Compressed.anchor_injective
#check TTOrder.Auxiliary.Compressed.extension
#print axioms TTOrder.Auxiliary.Compressed.extension
#check TTOrder.Auxiliary.Compressed.expand
#print axioms TTOrder.Auxiliary.Compressed.expand
#check TTOrder.Auxiliary.Compressed.eval
#print axioms TTOrder.Auxiliary.Compressed.eval

-- TTOrder.Cost.Auxiliary.Entries
#check TTOrder.Auxiliary.Batch.Source.grow
#print axioms TTOrder.Auxiliary.Batch.Source.grow
#check TTOrder.Auxiliary.Batch.from_entries
#print axioms TTOrder.Auxiliary.Batch.from_entries
#check TTOrder.Auxiliary.Batch.dot_source
#print axioms TTOrder.Auxiliary.Batch.dot_source
#check TTOrder.Auxiliary.Batch.tail_source
#print axioms TTOrder.Auxiliary.Batch.tail_source
#check TTOrder.Auxiliary.Batch.first
#print axioms TTOrder.Auxiliary.Batch.first
#check TTOrder.Auxiliary.Batch.sources
#print axioms TTOrder.Auxiliary.Batch.sources
#check TTOrder.Auxiliary.Batch.Source.num
#print axioms TTOrder.Auxiliary.Batch.Source.num
#check TTOrder.Auxiliary.Batch.assembly
#print axioms TTOrder.Auxiliary.Batch.assembly

-- TTOrder.Cost.Auxiliary.Sweep
#check TTOrder.Oracle.Cut.card
#print axioms TTOrder.Oracle.Cut.card
#check TTOrder.Oracle.Cut.cost
#print axioms TTOrder.Oracle.Cut.cost
#check TTOrder.Oracle.Cut.accepts_iff
#print axioms TTOrder.Oracle.Cut.accepts_iff
#check TTOrder.Oracle.Cut.scan_eq
#print axioms TTOrder.Oracle.Cut.scan_eq
#check TTOrder.Oracle.Cut.scan_cost
#print axioms TTOrder.Oracle.Cut.scan_cost
#check TTOrder.Oracle.Cut.play_eq
#print axioms TTOrder.Oracle.Cut.play_eq
#check TTOrder.Oracle.Cut.play_cost
#print axioms TTOrder.Oracle.Cut.play_cost

-- TTOrder.Cost.Auxiliary
#check TTOrder.Auxiliary.Compressed.channels_pos
#print axioms TTOrder.Auxiliary.Compressed.channels_pos
#check TTOrder.Auxiliary.Compressed.width
#print axioms TTOrder.Auxiliary.Compressed.width
#check TTOrder.Auxiliary.Compressed.slots
#print axioms TTOrder.Auxiliary.Compressed.slots
#check TTOrder.Auxiliary.Compressed.weight_value
#print axioms TTOrder.Auxiliary.Compressed.weight_value
#check TTOrder.Auxiliary.Compressed.assembly
#print axioms TTOrder.Auxiliary.Compressed.assembly
#check TTOrder.Auxiliary.Compressed.test_eq
#print axioms TTOrder.Auxiliary.Compressed.test_eq
#check TTOrder.Auxiliary.Compressed.trial_cost
#print axioms TTOrder.Auxiliary.Compressed.trial_cost
#check TTOrder.Auxiliary.Compressed.solve
#print axioms TTOrder.Auxiliary.Compressed.solve

-- TTOrder.Cost.Path.Traverse
#check TTOrder.Path.run_item
#print axioms TTOrder.Path.run_item
#check TTOrder.Path.run_items
#print axioms TTOrder.Path.run_items
#check TTOrder.Path.run_clock
#print axioms TTOrder.Path.run_clock
#check TTOrder.Path.all_axes
#print axioms TTOrder.Path.all_axes
#check TTOrder.Path.final_label
#print axioms TTOrder.Path.final_label
#check TTOrder.Path.all_iff
#print axioms TTOrder.Path.all_iff

-- TTOrder.Cost.Height.Output
#check TTOrder.Height.dim_total
#print axioms TTOrder.Height.dim_total
#check TTOrder.Height.dim_le_slots
#print axioms TTOrder.Height.dim_le_slots
#check TTOrder.Height.output_slots
#print axioms TTOrder.Height.output_slots
#check TTOrder.Height.bond_words
#print axioms TTOrder.Height.bond_words
#check TTOrder.Height.encode_output
#print axioms TTOrder.Height.encode_output
#check TTOrder.Height.order_perm
#print axioms TTOrder.Height.order_perm
#check TTOrder.Height.order_ne_nil
#print axioms TTOrder.Height.order_ne_nil
#check TTOrder.Height.short_of_sizes
#print axioms TTOrder.Height.short_of_sizes
#check TTOrder.Height.finite_output
#print axioms TTOrder.Height.finite_output

-- TTOrder.Cost.Height.Arithmetic
#check TTOrder.Height.Cleared.zero
#print axioms TTOrder.Height.Cleared.zero
#check TTOrder.Height.Cleared.one
#print axioms TTOrder.Height.Cleared.one
#check TTOrder.Height.Cleared.mono
#print axioms TTOrder.Height.Cleared.mono
#check TTOrder.Height.Cleared.mul
#print axioms TTOrder.Height.Cleared.mul
#check TTOrder.Height.Cleared.sum
#print axioms TTOrder.Height.Cleared.sum
#check TTOrder.Height.Cleared.prod
#print axioms TTOrder.Height.Cleared.prod
#check TTOrder.Height.Cleared.sign
#print axioms TTOrder.Height.Cleared.sign
#check TTOrder.Height.Cleared.det
#print axioms TTOrder.Height.Cleared.det
#check TTOrder.Height.Cleared.reduced
#print axioms TTOrder.Height.Cleared.reduced
#check TTOrder.Height.bits_succ_le
#print axioms TTOrder.Height.bits_succ_le
#check TTOrder.Height.Cleared.word
#print axioms TTOrder.Height.Cleared.word

-- TTOrder.Cost.Height.Layer
#check TTOrder.Height.denom_append
#print axioms TTOrder.Height.denom_append
#check TTOrder.Height.payload_append
#print axioms TTOrder.Height.payload_append
#check TTOrder.Height.size_entry
#print axioms TTOrder.Height.size_entry
#check TTOrder.Height.denom_pos
#print axioms TTOrder.Height.denom_pos
#check TTOrder.Height.denom_bound
#print axioms TTOrder.Height.denom_bound
#check TTOrder.Height.cleared_unit
#print axioms TTOrder.Height.cleared_unit
#check TTOrder.Height.entry_cleared
#print axioms TTOrder.Height.entry_cleared
#check TTOrder.Height.core_cleared
#print axioms TTOrder.Height.core_cleared
#check TTOrder.Height.layer_count
#print axioms TTOrder.Height.layer_count
#check TTOrder.Height.weighted
#print axioms TTOrder.Height.weighted
#check TTOrder.Height.run
#print axioms TTOrder.Height.run

-- TTOrder.Cost.Height.Sweep
#check TTOrder.Height.grid_card
#print axioms TTOrder.Height.grid_card
#check TTOrder.Height.on_grid
#print axioms TTOrder.Height.on_grid
#check TTOrder.Height.sparse_probe
#print axioms TTOrder.Height.sparse_probe
#check TTOrder.Height.menu_entry
#print axioms TTOrder.Height.menu_entry
#check TTOrder.Height.bundle_entry
#print axioms TTOrder.Height.bundle_entry
#check TTOrder.Height.kept
#print axioms TTOrder.Height.kept
#check TTOrder.Height.candidate_sound
#print axioms TTOrder.Height.candidate_sound
#check TTOrder.Height.candidate_entry
#print axioms TTOrder.Height.candidate_entry
#check TTOrder.Height.candidate_det
#print axioms TTOrder.Height.candidate_det
#check TTOrder.Height.readout_size
#print axioms TTOrder.Height.readout_size

-- TTOrder.Cost.Height.Input
#check TTOrder.Height.Suffix.bounds
#print axioms TTOrder.Height.Suffix.bounds
#check TTOrder.Height.input_bounds
#print axioms TTOrder.Height.input_bounds
#check TTOrder.Height.input_tensor
#print axioms TTOrder.Height.input_tensor
#check TTOrder.Height.rowBits_mono
#print axioms TTOrder.Height.rowBits_mono
#check TTOrder.Height.suffix_minor
#print axioms TTOrder.Height.suffix_minor
#check TTOrder.Height.threshold
#print axioms TTOrder.Height.threshold

-- TTOrder.Cost.Height.Cramer
#check TTOrder.Height.ratio_word
#print axioms TTOrder.Height.ratio_word
#check TTOrder.Height.solution_word
#print axioms TTOrder.Height.solution_word
#check TTOrder.Height.independent_word
#print axioms TTOrder.Height.independent_word
#check TTOrder.Height.filled
#print axioms TTOrder.Height.filled
#check TTOrder.Height.expansion_word
#print axioms TTOrder.Height.expansion_word

-- TTOrder.Cost.Height.Reconstruct
#check TTOrder.Height.listed
#print axioms TTOrder.Height.listed
#check TTOrder.Height.zeros_bound
#print axioms TTOrder.Height.zeros_bound
#check TTOrder.Height.short_train
#print axioms TTOrder.Height.short_train

-- TTOrder.Cost.Height
#check TTOrder.Height.Short.fits
#print axioms TTOrder.Height.Short.fits
#check TTOrder.Height.rational_output
#print axioms TTOrder.Height.rational_output
#check TTOrder.Height.finite_output_iff
#print axioms TTOrder.Height.finite_output_iff

-- TTOrder.Cost.Path.Emit.Train
#check TTOrder.Path.Emit.row
#print axioms TTOrder.Path.Emit.row
#check TTOrder.Path.Emit.tail_deterministic
#print axioms TTOrder.Path.Emit.tail_deterministic
#check TTOrder.Path.Emit.tail_bond
#print axioms TTOrder.Path.Emit.tail_bond
#check TTOrder.Path.Emit.step
#print axioms TTOrder.Path.Emit.step
#check TTOrder.Path.Emit.tail_eval
#print axioms TTOrder.Path.Emit.tail_eval
#check TTOrder.Path.emit_eval
#print axioms TTOrder.Path.emit_eval
#check TTOrder.Path.emit_deterministic
#print axioms TTOrder.Path.emit_deterministic
#check TTOrder.Path.emit_bond
#print axioms TTOrder.Path.emit_bond
#check TTOrder.Path.emit_bounded
#print axioms TTOrder.Path.emit_bounded
#check TTOrder.Path.emit_padded
#print axioms TTOrder.Path.emit_padded

-- TTOrder.Cost.Path.Emit
#check TTOrder.Path.Emit.right_tail
#print axioms TTOrder.Path.Emit.right_tail
#check TTOrder.Path.Emit.rights
#print axioms TTOrder.Path.Emit.rights
#check TTOrder.Path.Emit.header
#print axioms TTOrder.Path.Emit.header
#check TTOrder.Path.Emit.body_coefficients
#print axioms TTOrder.Path.Emit.body_coefficients
#check TTOrder.Path.Emit.first_coefficients
#print axioms TTOrder.Path.Emit.first_coefficients
#check TTOrder.Path.Emit.last_coefficients
#print axioms TTOrder.Path.Emit.last_coefficients
#check TTOrder.Path.encode_tail
#print axioms TTOrder.Path.encode_tail
#check TTOrder.Path.encode_emit
#print axioms TTOrder.Path.encode_emit

-- TTOrder.Cost.Path.Concrete
#check TTOrder.Path.all_inside
#print axioms TTOrder.Path.all_inside
#check TTOrder.Path.concrete_axes
#print axioms TTOrder.Path.concrete_axes
#check TTOrder.Path.inside_length
#print axioms TTOrder.Path.inside_length
#check TTOrder.Path.concrete_eval
#print axioms TTOrder.Path.concrete_eval
#check TTOrder.Path.concrete_padded
#print axioms TTOrder.Path.concrete_padded
#check TTOrder.Path.concrete_pad_eval
#print axioms TTOrder.Path.concrete_pad_eval
#check TTOrder.Path.concrete_accepts
#print axioms TTOrder.Path.concrete_accepts
#check TTOrder.Path.encode_concrete
#print axioms TTOrder.Path.encode_concrete
#check TTOrder.Path.concrete_gap
#print axioms TTOrder.Path.concrete_gap
#check TTOrder.Path.concrete_size
#print axioms TTOrder.Path.concrete_size
#check TTOrder.Path.concrete_unary
#print axioms TTOrder.Path.concrete_unary

-- TTOrder.Cost.Elimination.Scan
#check TTOrder.Elimination.choose_none
#print axioms TTOrder.Elimination.choose_none
#check TTOrder.Elimination.choose_some
#print axioms TTOrder.Elimination.choose_some
#check TTOrder.Elimination.clear_zero
#print axioms TTOrder.Elimination.clear_zero
#check TTOrder.Elimination.scan_length
#print axioms TTOrder.Elimination.scan_length
#check TTOrder.Elimination.scan_subset
#print axioms TTOrder.Elimination.scan_subset
#check TTOrder.Elimination.scan_vanish
#print axioms TTOrder.Elimination.scan_vanish
#check TTOrder.Elimination.selection
#print axioms TTOrder.Elimination.selection

-- TTOrder.Cost.Elimination.Invariant
#check TTOrder.Elimination.initial
#print axioms TTOrder.Elimination.initial
#check TTOrder.Elimination.Stage.update
#print axioms TTOrder.Elimination.Stage.update
#check TTOrder.Elimination.During.stage
#print axioms TTOrder.Elimination.During.stage

-- TTOrder.Cost.Elimination.Projection
#check TTOrder.Elimination.aug_col
#print axioms TTOrder.Elimination.aug_col
#check TTOrder.Elimination.aug_last
#print axioms TTOrder.Elimination.aug_last
#check TTOrder.Elimination.projection_mem
#print axioms TTOrder.Elimination.projection_mem
#check TTOrder.Elimination.residual_eq
#print axioms TTOrder.Elimination.residual_eq
#check TTOrder.Elimination.residual_coordinate
#print axioms TTOrder.Elimination.residual_coordinate

-- TTOrder.Cost.Elimination.Word
#check TTOrder.Elimination.augmented_entries
#print axioms TTOrder.Elimination.augmented_entries
#check TTOrder.Elimination.probe_entries
#print axioms TTOrder.Elimination.probe_entries
#check TTOrder.Elimination.work_word
#print axioms TTOrder.Elimination.work_word
#check TTOrder.Elimination.during_word
#print axioms TTOrder.Elimination.during_word

-- TTOrder.Cost.Elimination.Cells
#check TTOrder.Elimination.sized
#print axioms TTOrder.Elimination.sized
#check TTOrder.Elimination.div_size
#print axioms TTOrder.Elimination.div_size
#check TTOrder.Elimination.mul_size
#print axioms TTOrder.Elimination.mul_size
#check TTOrder.Elimination.update_sizes
#print axioms TTOrder.Elimination.update_sizes

-- TTOrder.Cost.Elimination.Compress
#check TTOrder.Elimination.compress_spec
#print axioms TTOrder.Elimination.compress_spec
#check TTOrder.Elimination.old_reduce
#print axioms TTOrder.Elimination.old_reduce
#check TTOrder.Elimination.expand_zero
#print axioms TTOrder.Elimination.expand_zero
#check TTOrder.Elimination.sweepRows_equiv
#print axioms TTOrder.Elimination.sweepRows_equiv
#check TTOrder.Elimination.decision
#print axioms TTOrder.Elimination.decision
#check TTOrder.Elimination.sweepRows_card
#print axioms TTOrder.Elimination.sweepRows_card
#check TTOrder.Elimination.cost_mono
#print axioms TTOrder.Elimination.cost_mono
#check TTOrder.Elimination.expand_card
#print axioms TTOrder.Elimination.expand_card
#check TTOrder.Elimination.sweepRows_cost
#print axioms TTOrder.Elimination.sweepRows_cost

-- TTOrder.Cost.Elimination.Candidates
#check TTOrder.Elimination.survive
#print axioms TTOrder.Elimination.survive
#check TTOrder.Elimination.trial_sound
#print axioms TTOrder.Elimination.trial_sound
#check TTOrder.Elimination.trial_bounds
#print axioms TTOrder.Elimination.trial_bounds
#check TTOrder.Elimination.workBits_mono
#print axioms TTOrder.Elimination.workBits_mono
#check TTOrder.Elimination.cell_bound
#print axioms TTOrder.Elimination.cell_bound
#check TTOrder.Elimination.arithmetic_bound
#print axioms TTOrder.Elimination.arithmetic_bound

-- TTOrder.Cost.Elimination
#check TTOrder.Elimination.on_bits
#print axioms TTOrder.Elimination.on_bits
#check TTOrder.Elimination.rational_test
#print axioms TTOrder.Elimination.rational_test

-- TTOrder.Cost.Fixed.Basic
#check TTOrder.Fixed.axes_tag
#print axioms TTOrder.Fixed.axes_tag
#check TTOrder.Fixed.tag_data
#print axioms TTOrder.Fixed.tag_data

-- TTOrder.Cost.Fixed.Rank
#check TTOrder.Fixed.values_minor
#print axioms TTOrder.Fixed.values_minor
#check TTOrder.Fixed.minor_values
#print axioms TTOrder.Fixed.minor_values
#check TTOrder.Fixed.cutRank_iff
#print axioms TTOrder.Fixed.cutRank_iff
#check TTOrder.Fixed.cutRank_le_iff
#print axioms TTOrder.Fixed.cutRank_le_iff
#check TTOrder.Fixed.fits_iff
#print axioms TTOrder.Fixed.fits_iff
#check TTOrder.Fixed.fits_all_iff
#print axioms TTOrder.Fixed.fits_all_iff

-- TTOrder.Cost.Fixed.Walk
#check TTOrder.Fixed.board_card
#print axioms TTOrder.Fixed.board_card
#check TTOrder.Fixed.states_card
#print axioms TTOrder.Fixed.states_card
#check TTOrder.Fixed.mem_step
#print axioms TTOrder.Fixed.mem_step
#check TTOrder.Fixed.run_same
#print axioms TTOrder.Fixed.run_same
#check TTOrder.Fixed.branch
#print axioms TTOrder.Fixed.branch
#check TTOrder.Fixed.unbranch
#print axioms TTOrder.Fixed.unbranch
#check TTOrder.Fixed.states_iff
#print axioms TTOrder.Fixed.states_iff

-- TTOrder.Cost.Fixed.Test
#check TTOrder.Fixed.finalCheck_iff
#print axioms TTOrder.Fixed.finalCheck_iff
#check TTOrder.Fixed.test_tape
#print axioms TTOrder.Fixed.test_tape
#check TTOrder.Fixed.test_iff
#print axioms TTOrder.Fixed.test_iff
#check TTOrder.Fixed.test_false_iff
#print axioms TTOrder.Fixed.test_false_iff
#check TTOrder.Fixed.fits_test
#print axioms TTOrder.Fixed.fits_test

-- TTOrder.Cost.Fixed.Codec.Words
#check TTOrder.Fixed.Codec.getD_map
#print axioms TTOrder.Fixed.Codec.getD_map
#check TTOrder.Fixed.Codec.flat_range
#print axioms TTOrder.Fixed.Codec.flat_range
#check TTOrder.Fixed.Codec.header
#print axioms TTOrder.Fixed.Codec.header
#check TTOrder.Fixed.pack_split
#print axioms TTOrder.Fixed.pack_split

-- TTOrder.Cost.Fixed.Codec.Train
#check TTOrder.Fixed.Codec.row
#print axioms TTOrder.Fixed.Codec.row
#check TTOrder.Fixed.Codec.tail_deterministic
#print axioms TTOrder.Fixed.Codec.tail_deterministic
#check TTOrder.Fixed.Codec.deterministic
#print axioms TTOrder.Fixed.Codec.deterministic
#check TTOrder.Fixed.Codec.tail_bond
#print axioms TTOrder.Fixed.Codec.tail_bond
#check TTOrder.Fixed.Codec.bond
#print axioms TTOrder.Fixed.Codec.bond
#check TTOrder.Fixed.Codec.step
#print axioms TTOrder.Fixed.Codec.step
#check TTOrder.Fixed.Codec.run_none
#print axioms TTOrder.Fixed.Codec.run_none
#check TTOrder.Fixed.Codec.tail_eval
#print axioms TTOrder.Fixed.Codec.tail_eval
#check TTOrder.Fixed.Codec.eval
#print axioms TTOrder.Fixed.Codec.eval
#check TTOrder.Fixed.Codec.tail_bytes
#print axioms TTOrder.Fixed.Codec.tail_bytes
#check TTOrder.Fixed.Codec.encode
#print axioms TTOrder.Fixed.Codec.encode

-- TTOrder.Cost.Fixed.Codec.Decode
#check TTOrder.Fixed.Codec.from_tape
#print axioms TTOrder.Fixed.Codec.from_tape
#check TTOrder.Fixed.Codec.from_list
#print axioms TTOrder.Fixed.Codec.from_list
#check TTOrder.Fixed.decode_pack
#print axioms TTOrder.Fixed.decode_pack
#check TTOrder.Fixed.accepts_pack
#print axioms TTOrder.Fixed.accepts_pack

-- TTOrder.Cost.Fixed.Codec.Reverse
#check TTOrder.Fixed.Codec.layer_of_rows
#print axioms TTOrder.Fixed.Codec.layer_of_rows
#check TTOrder.Fixed.Codec.tail_words
#print axioms TTOrder.Fixed.Codec.tail_words
#check TTOrder.Fixed.Codec.from_train
#print axioms TTOrder.Fixed.Codec.from_train
#check TTOrder.Fixed.pack_write
#print axioms TTOrder.Fixed.pack_write

-- TTOrder.Cost.Fixed.Codec
#check TTOrder.Fixed.pack_image
#print axioms TTOrder.Fixed.pack_image

-- TTOrder.Cost.Fixed.Legal
#check TTOrder.Fixed.valid_iff
#print axioms TTOrder.Fixed.valid_iff
#check TTOrder.Fixed.valid_decode
#print axioms TTOrder.Fixed.valid_decode
#check TTOrder.Fixed.valid_encode
#print axioms TTOrder.Fixed.valid_encode
#check TTOrder.Fixed.range_pos
#print axioms TTOrder.Fixed.range_pos
#check TTOrder.Fixed.mark_flags
#print axioms TTOrder.Fixed.mark_flags
#check TTOrder.Fixed.check_prefixes
#print axioms TTOrder.Fixed.check_prefixes
#check TTOrder.Fixed.eligible_iff
#print axioms TTOrder.Fixed.eligible_iff
#check TTOrder.Fixed.eligible_exists
#print axioms TTOrder.Fixed.eligible_exists

-- TTOrder.Cost.Local.Action
#check TTOrder.Local.point_nil
#print axioms TTOrder.Local.point_nil
#check TTOrder.Local.point_cons
#print axioms TTOrder.Local.point_cons
#check TTOrder.Local.point_update
#print axioms TTOrder.Local.point_update
#check TTOrder.Local.point_readout
#print axioms TTOrder.Local.point_readout
#check TTOrder.Local.select
#print axioms TTOrder.Local.select

-- TTOrder.Cost.Local.Chain
#check TTOrder.Local.sound
#print axioms TTOrder.Local.sound
#check TTOrder.Local.certified_sound
#print axioms TTOrder.Local.certified_sound
#check TTOrder.Local.chain_exists
#print axioms TTOrder.Local.chain_exists
#check TTOrder.Local.certified_iff
#print axioms TTOrder.Local.certified_iff

-- TTOrder.Cost.Local.Size
#check TTOrder.Local.point_size
#print axioms TTOrder.Local.point_size
#check TTOrder.Local.short_rational
#print axioms TTOrder.Local.short_rational
#check TTOrder.Local.throughout_rational
#print axioms TTOrder.Local.throughout_rational
#check TTOrder.Local.throughout_trivial
#print axioms TTOrder.Local.throughout_trivial
#check TTOrder.Local.rational_on_bits
#print axioms TTOrder.Local.rational_on_bits
#check TTOrder.Local.on_bits
#print axioms TTOrder.Local.on_bits

-- TTOrder.Cost.Flat.Basic
#check TTOrder.Flat.length
#print axioms TTOrder.Flat.length
#check TTOrder.Flat.dims
#print axioms TTOrder.Flat.dims
#check TTOrder.Flat.bonds
#print axioms TTOrder.Flat.bonds
#check TTOrder.Flat.values
#print axioms TTOrder.Flat.values
#check TTOrder.Flat.write_data
#print axioms TTOrder.Flat.write_data
#check TTOrder.Flat.link
#print axioms TTOrder.Flat.link
#check TTOrder.Flat.shaped
#print axioms TTOrder.Flat.shaped
#check TTOrder.Flat.legal_data
#print axioms TTOrder.Flat.legal_data

-- TTOrder.Cost.Flat.Decode
#check TTOrder.Flat.exists_core
#print axioms TTOrder.Flat.exists_core
#check TTOrder.Flat.restore
#print axioms TTOrder.Flat.restore
#check TTOrder.Flat.from_legal
#print axioms TTOrder.Flat.from_legal
#check TTOrder.Flat.decode_iff
#print axioms TTOrder.Flat.decode_iff

-- TTOrder.Cost.Local.Tuple
#check TTOrder.Local.key_injective
#print axioms TTOrder.Local.key_injective
#check TTOrder.Local.digit
#print axioms TTOrder.Local.digit
#check TTOrder.Local.mem_tuples
#print axioms TTOrder.Local.mem_tuples
#check TTOrder.Local.nodup_tuples
#print axioms TTOrder.Local.nodup_tuples
#check TTOrder.Local.all_tuples
#print axioms TTOrder.Local.all_tuples
#check TTOrder.Local.sum_tuples
#print axioms TTOrder.Local.sum_tuples
#check TTOrder.Local.all_range
#print axioms TTOrder.Local.all_range
#check TTOrder.Local.sum_range
#print axioms TTOrder.Local.sum_range

-- TTOrder.Cost.Local.Equations
#check TTOrder.Local.core_value
#print axioms TTOrder.Local.core_value
#check TTOrder.Local.product_value
#print axioms TTOrder.Local.product_value
#check TTOrder.Local.rhs_value
#print axioms TTOrder.Local.rhs_value
#check TTOrder.Local.all_perms
#print axioms TTOrder.Local.all_perms
#check TTOrder.Local.key_one
#print axioms TTOrder.Local.key_one
#check TTOrder.Local.signed_eq
#print axioms TTOrder.Local.signed_eq
#check TTOrder.Local.initial_iff
#print axioms TTOrder.Local.initial_iff
#check TTOrder.Local.terminal_iff
#print axioms TTOrder.Local.terminal_iff
#check TTOrder.Local.transition_iff
#print axioms TTOrder.Local.transition_iff

-- TTOrder.Cost.Local.Sound
#check TTOrder.Local.pass_cons
#print axioms TTOrder.Local.pass_cons
#check TTOrder.Local.pass_sound
#print axioms TTOrder.Local.pass_sound
#check TTOrder.Local.sweep_iff
#print axioms TTOrder.Local.sweep_iff
#check TTOrder.Local.sweep_sound
#print axioms TTOrder.Local.sweep_sound
#check TTOrder.Local.check_sound
#print axioms TTOrder.Local.check_sound

-- TTOrder.Cost.Local.Write
#check TTOrder.Local.fetch_table
#print axioms TTOrder.Local.fetch_table
#check TTOrder.Local.table_length
#print axioms TTOrder.Local.table_length
#check TTOrder.Local.mem_table
#print axioms TTOrder.Local.mem_table
#check TTOrder.Local.row_inj
#print axioms TTOrder.Local.row_inj
#check TTOrder.Local.mix_inj
#print axioms TTOrder.Local.mix_inj
#check TTOrder.Local.read_store
#print axioms TTOrder.Local.read_store
#check TTOrder.Local.key_digits
#print axioms TTOrder.Local.key_digits
#check TTOrder.Local.store_limits
#print axioms TTOrder.Local.store_limits
#check TTOrder.Local.mix_limits
#print axioms TTOrder.Local.mix_limits

-- TTOrder.Cost.Local.Produce
#check TTOrder.Local.chain_bound
#print axioms TTOrder.Local.chain_bound
#check TTOrder.Local.write_link
#print axioms TTOrder.Local.write_link
#check TTOrder.Local.produce
#print axioms TTOrder.Local.produce
#check TTOrder.Local.produce_cut
#print axioms TTOrder.Local.produce_cut

-- TTOrder.Cost.Local.Complete
#check TTOrder.Local.full
#print axioms TTOrder.Local.full
#check TTOrder.Local.rational_full
#print axioms TTOrder.Local.rational_full
#check TTOrder.Local.field_full
#print axioms TTOrder.Local.field_full

-- TTOrder.Cost.SweepWork.Arithmetic
#check TTOrder.SweepWork.Term.eval_sum
#print axioms TTOrder.SweepWork.Term.eval_sum
#check TTOrder.SweepWork.Term.eval_prod
#print axioms TTOrder.SweepWork.Term.eval_prod
#check TTOrder.SweepWork.Term.sum_ops
#print axioms TTOrder.SweepWork.Term.sum_ops
#check TTOrder.SweepWork.Term.prod_ops
#print axioms TTOrder.SweepWork.Term.prod_ops
#check TTOrder.SweepWork.Term.sum_safe
#print axioms TTOrder.SweepWork.Term.sum_safe
#check TTOrder.SweepWork.Term.prod_safe
#print axioms TTOrder.SweepWork.Term.prod_safe

-- TTOrder.Cost.SweepWork.Enumeration
#check TTOrder.SweepWork.enum_size
#print axioms TTOrder.SweepWork.enum_size
#check TTOrder.SweepWork.enum_sum
#print axioms TTOrder.SweepWork.enum_sum
#check TTOrder.SweepWork.enum_prod
#print axioms TTOrder.SweepWork.enum_prod
#check TTOrder.SweepWork.values_sparse
#print axioms TTOrder.SweepWork.values_sparse
#check TTOrder.SweepWork.labels_onto
#print axioms TTOrder.SweepWork.labels_onto
#check TTOrder.SweepWork.probes_spec
#print axioms TTOrder.SweepWork.probes_spec
#check TTOrder.SweepWork.probes_size
#print axioms TTOrder.SweepWork.probes_size
#check TTOrder.SweepWork.probe_ops
#print axioms TTOrder.SweepWork.probe_ops

-- TTOrder.Cost.SweepWork.Dense
#check TTOrder.SweepWork.capture_spec
#print axioms TTOrder.SweepWork.capture_spec
#check TTOrder.SweepWork.residual_ops
#print axioms TTOrder.SweepWork.residual_ops
#check TTOrder.SweepWork.refresh_eq
#print axioms TTOrder.SweepWork.refresh_eq
#check TTOrder.SweepWork.pass_eq
#print axioms TTOrder.SweepWork.pass_eq
#check TTOrder.SweepWork.pivots_eq
#print axioms TTOrder.SweepWork.pivots_eq
#check TTOrder.SweepWork.pivots_spec
#print axioms TTOrder.SweepWork.pivots_spec

-- TTOrder.Cost.SweepWork.Action
#check TTOrder.SweepWork.factor_eval
#print axioms TTOrder.SweepWork.factor_eval
#check TTOrder.SweepWork.entry_eval
#print axioms TTOrder.SweepWork.entry_eval
#check TTOrder.SweepWork.terminal_eval
#print axioms TTOrder.SweepWork.terminal_eval
#check TTOrder.SweepWork.terminal_ops
#print axioms TTOrder.SweepWork.terminal_ops
#check TTOrder.SweepWork.entry_ops
#print axioms TTOrder.SweepWork.entry_ops
#check TTOrder.SweepWork.cellOps_mono
#print axioms TTOrder.SweepWork.cellOps_mono
#check TTOrder.SweepWork.jobs_size
#print axioms TTOrder.SweepWork.jobs_size
#check TTOrder.SweepWork.candidates_mem
#print axioms TTOrder.SweepWork.candidates_mem

-- TTOrder.Cost.SweepWork.Run
#check TTOrder.SweepWork.retained
#print axioms TTOrder.SweepWork.retained
#check TTOrder.SweepWork.sound
#print axioms TTOrder.SweepWork.sound
#check TTOrder.SweepWork.vanish
#print axioms TTOrder.SweepWork.vanish
#check TTOrder.SweepWork.run_size
#print axioms TTOrder.SweepWork.run_size
#check TTOrder.SweepWork.decision
#print axioms TTOrder.SweepWork.decision
#check TTOrder.SweepWork.extract
#print axioms TTOrder.SweepWork.extract

-- TTOrder.Cost.SweepWork.Cost
#check TTOrder.SweepWork.expansion_ops
#print axioms TTOrder.SweepWork.expansion_ops
#check TTOrder.SweepWork.final_ops
#print axioms TTOrder.SweepWork.final_ops
#check TTOrder.SweepWork.run_cost_of
#print axioms TTOrder.SweepWork.run_cost_of
#check TTOrder.SweepWork.run_cost
#print axioms TTOrder.SweepWork.run_cost
#check TTOrder.SweepWork.test_cost
#print axioms TTOrder.SweepWork.test_cost
#check TTOrder.SweepWork.on_bits
#print axioms TTOrder.SweepWork.on_bits

-- TTOrder.Cost.SweepWork.Bounds
#check TTOrder.SweepWork.Sized.unit
#print axioms TTOrder.SweepWork.Sized.unit
#check TTOrder.SweepWork.Sized.mul
#print axioms TTOrder.SweepWork.Sized.mul
#check TTOrder.SweepWork.Sized.sum
#print axioms TTOrder.SweepWork.Sized.sum
#check TTOrder.SweepWork.Sized.prod
#print axioms TTOrder.SweepWork.Sized.prod
#check TTOrder.SweepWork.Sized.fits
#print axioms TTOrder.SweepWork.Sized.fits
#check TTOrder.SweepWork.Fits.cell
#print axioms TTOrder.SweepWork.Fits.cell
#check TTOrder.SweepWork.points_grid
#print axioms TTOrder.SweepWork.points_grid
#check TTOrder.SweepWork.probe_value
#print axioms TTOrder.SweepWork.probe_value
#check TTOrder.SweepWork.probe_safe
#print axioms TTOrder.SweepWork.probe_safe

-- TTOrder.Cost.SweepWork.Safe
#check TTOrder.SweepWork.factor_safe
#print axioms TTOrder.SweepWork.factor_safe
#check TTOrder.SweepWork.product_safe
#print axioms TTOrder.SweepWork.product_safe
#check TTOrder.SweepWork.entry_safe
#print axioms TTOrder.SweepWork.entry_safe
#check TTOrder.SweepWork.signed_safe
#print axioms TTOrder.SweepWork.signed_safe
#check TTOrder.SweepWork.terminal_safe
#print axioms TTOrder.SweepWork.terminal_safe

-- TTOrder.Cost.SweepWork.Trace
#check TTOrder.SweepWork.pivot_safe
#print axioms TTOrder.SweepWork.pivot_safe
#check TTOrder.SweepWork.drop_layer
#print axioms TTOrder.SweepWork.drop_layer
#check TTOrder.SweepWork.rows_good
#print axioms TTOrder.SweepWork.rows_good
#check TTOrder.SweepWork.all_safe
#print axioms TTOrder.SweepWork.all_safe

-- TTOrder.Cost.SweepWork.Cut
#check TTOrder.SweepWork.cut_decision
#print axioms TTOrder.SweepWork.cut_decision
#check TTOrder.SweepWork.cut_cost
#print axioms TTOrder.SweepWork.cut_cost
#check TTOrder.SweepWork.capped_eq
#print axioms TTOrder.SweepWork.capped_eq
#check TTOrder.SweepWork.capped_cost
#print axioms TTOrder.SweepWork.capped_cost
#check TTOrder.SweepWork.play_eq
#print axioms TTOrder.SweepWork.play_eq
#check TTOrder.SweepWork.play_cost
#print axioms TTOrder.SweepWork.play_cost

-- TTOrder.Cost.SweepWork.Auxiliary
#check TTOrder.SweepWork.auxiliary
#print axioms TTOrder.SweepWork.auxiliary

-- TTOrder.Cost.SweepWork
#check TTOrder.SweepWork.cut_probes
#print axioms TTOrder.SweepWork.cut_probes
#check TTOrder.SweepWork.cut_run
#print axioms TTOrder.SweepWork.cut_run
#check TTOrder.SweepWork.cut_trials
#print axioms TTOrder.SweepWork.cut_trials
#check TTOrder.SweepWork.cut_safe
#print axioms TTOrder.SweepWork.cut_safe
#check TTOrder.SweepWork.rational
#print axioms TTOrder.SweepWork.rational

-- TTOrder.Cost.Program.Row
#check TTOrder.Program.gather_cost
#print axioms TTOrder.Program.gather_cost
#check TTOrder.Program.gather_eq
#print axioms TTOrder.Program.gather_eq
#check TTOrder.Program.cuts_card
#print axioms TTOrder.Program.cuts_card
#check TTOrder.Program.lookup_of_cuts
#print axioms TTOrder.Program.lookup_of_cuts
#check TTOrder.Program.entry_eq
#print axioms TTOrder.Program.entry_eq
#check TTOrder.Program.entry_cost
#print axioms TTOrder.Program.entry_cost

-- TTOrder.Cost.Program.Table
#check TTOrder.Program.fill_eq
#print axioms TTOrder.Program.fill_eq
#check TTOrder.Program.fill_cost
#print axioms TTOrder.Program.fill_cost
#check TTOrder.Program.stages_eq
#print axioms TTOrder.Program.stages_eq
#check TTOrder.Program.evaluate_eq
#print axioms TTOrder.Program.evaluate_eq
#check TTOrder.Program.stages_cost
#print axioms TTOrder.Program.stages_cost
#check TTOrder.Program.evaluate_cost
#print axioms TTOrder.Program.evaluate_cost

-- TTOrder.Cost.Program.Forest
#check TTOrder.Program.perRow_mono
#print axioms TTOrder.Program.perRow_mono
#check TTOrder.Program.calls_bound
#print axioms TTOrder.Program.calls_bound
#check TTOrder.Program.all_calls
#print axioms TTOrder.Program.all_calls
#check TTOrder.Program.relay_eq
#print axioms TTOrder.Program.relay_eq
#check TTOrder.Program.component_eq
#print axioms TTOrder.Program.component_eq

-- TTOrder.Cost.Program.Evaluation
#check TTOrder.Program.serve_eq
#print axioms TTOrder.Program.serve_eq
#check TTOrder.Program.work_le
#print axioms TTOrder.Program.work_le
#check TTOrder.Program.total
#print axioms TTOrder.Program.total

-- TTOrder.Cost.Point
#check TTOrder.Point.cell_ops
#print axioms TTOrder.Point.cell_ops
#check TTOrder.Point.vec_eq
#print axioms TTOrder.Point.vec_eq
#check TTOrder.Point.eval_eq
#print axioms TTOrder.Point.eval_eq
#check TTOrder.Point.vec_cost
#print axioms TTOrder.Point.vec_cost
#check TTOrder.Point.eval_cost
#print axioms TTOrder.Point.eval_cost

-- TTOrder.Cost.Point.Size
#check TTOrder.Point.small_of_sized
#print axioms TTOrder.Point.small_of_sized
#check TTOrder.Point.safe_cell
#print axioms TTOrder.Point.safe_cell
#check TTOrder.Point.safe
#print axioms TTOrder.Point.safe
#check TTOrder.Point.on_bits
#print axioms TTOrder.Point.on_bits

-- TTOrder.Cost.Recover.Select
#check TTOrder.Recover.store_mem
#print axioms TTOrder.Recover.store_mem
#check TTOrder.Recover.read_delta
#print axioms TTOrder.Recover.read_delta
#check TTOrder.Recover.rows_of_table
#print axioms TTOrder.Recover.rows_of_table
#check TTOrder.Recover.cols_of_table
#print axioms TTOrder.Recover.cols_of_table
#check TTOrder.Recover.matrix_compl
#print axioms TTOrder.Recover.matrix_compl
#check TTOrder.Recover.selected
#print axioms TTOrder.Recover.selected

-- TTOrder.Cost.Recover.Search
#check TTOrder.Recover.search_spec
#print axioms TTOrder.Recover.search_spec
#check TTOrder.Recover.search_cost
#print axioms TTOrder.Recover.search_cost

-- TTOrder.Cost.Recover.Coordinates
#check TTOrder.Recover.det_eval
#print axioms TTOrder.Recover.det_eval
#check TTOrder.Recover.det_ops
#print axioms TTOrder.Recover.det_ops
#check TTOrder.Recover.quotient_ops
#print axioms TTOrder.Recover.quotient_ops
#check TTOrder.Recover.quotient_eq
#print axioms TTOrder.Recover.quotient_eq
#check TTOrder.Recover.Frame.independent
#print axioms TTOrder.Recover.Frame.independent
#check TTOrder.Recover.Frame.span
#print axioms TTOrder.Recover.Frame.span
#check TTOrder.Recover.expansion
#print axioms TTOrder.Recover.expansion

-- TTOrder.Cost.Recover.Core
#check TTOrder.Recover.cache_eq
#print axioms TTOrder.Recover.cache_eq
#check TTOrder.Recover.square_eq
#print axioms TTOrder.Recover.square_eq
#check TTOrder.Recover.point_bound
#print axioms TTOrder.Recover.point_bound
#check TTOrder.Recover.point_charge
#print axioms TTOrder.Recover.point_charge
#check TTOrder.Recover.entryFn_eq
#print axioms TTOrder.Recover.entryFn_eq
#check TTOrder.Recover.layer_eq
#print axioms TTOrder.Recover.layer_eq
#check TTOrder.Recover.last_eq
#print axioms TTOrder.Recover.last_eq
#check TTOrder.Recover.layerOps_mono
#print axioms TTOrder.Recover.layerOps_mono

-- TTOrder.Cost.Recover.Build
#check TTOrder.Recover.listed
#print axioms TTOrder.Recover.listed
#check TTOrder.Recover.build_spec
#print axioms TTOrder.Recover.build_spec

-- TTOrder.Cost.Recover.Correct
#check TTOrder.Recover.zeros
#print axioms TTOrder.Recover.zeros
#check TTOrder.Recover.correct
#print axioms TTOrder.Recover.correct
#check TTOrder.Recover.recovers
#print axioms TTOrder.Recover.recovers

-- TTOrder.Cost.Recover.Cost
#check TTOrder.Recover.build_cost
#print axioms TTOrder.Recover.build_cost
#check TTOrder.Recover.recover_cost
#print axioms TTOrder.Recover.recover_cost
#check TTOrder.Recover.recovers_cost
#print axioms TTOrder.Recover.recovers_cost

-- TTOrder.Cost.Recover.Height
#check TTOrder.Recover.short
#print axioms TTOrder.Recover.short
#check TTOrder.Recover.safe_product
#print axioms TTOrder.Recover.safe_product
#check TTOrder.Recover.safe_series
#print axioms TTOrder.Recover.safe_series
#check TTOrder.Recover.det_safe
#print axioms TTOrder.Recover.det_safe
#check TTOrder.Recover.quotient_safe
#print axioms TTOrder.Recover.quotient_safe

-- TTOrder.Cost.Recover.Output
#check TTOrder.Recover.sweeps_mono
#print axioms TTOrder.Recover.sweeps_mono
#check TTOrder.Recover.cap_mono
#print axioms TTOrder.Recover.cap_mono
#check TTOrder.Recover.total_mono
#print axioms TTOrder.Recover.total_mono
#check TTOrder.Recover.on_bits
#print axioms TTOrder.Recover.on_bits
#check TTOrder.Recover.finite
#print axioms TTOrder.Recover.finite

-- TTOrder.Cost.Recover.Schedule
#check TTOrder.Recover.label_tests
#print axioms TTOrder.Recover.label_tests
#check TTOrder.Recover.samples_eq
#print axioms TTOrder.Recover.samples_eq
#check TTOrder.Recover.layer_charge
#print axioms TTOrder.Recover.layer_charge
#check TTOrder.Recover.last_charge
#print axioms TTOrder.Recover.last_charge

-- TTOrder.Cost.Recover
#check TTOrder.Recover.safe
#print axioms TTOrder.Recover.safe
#check TTOrder.Recover.rational
#print axioms TTOrder.Recover.rational

-- TTOrder.Cost.RawBasis.Select
#check TTOrder.RawBasis.dimension
#print axioms TTOrder.RawBasis.dimension
#check TTOrder.RawBasis.space_mono
#print axioms TTOrder.RawBasis.space_mono
#check TTOrder.RawBasis.mem_space
#print axioms TTOrder.RawBasis.mem_space
#check TTOrder.RawBasis.selected
#print axioms TTOrder.RawBasis.selected
#check TTOrder.RawBasis.first_spec
#print axioms TTOrder.RawBasis.first_spec
#check TTOrder.RawBasis.count
#print axioms TTOrder.RawBasis.count
#check TTOrder.RawBasis.spans
#print axioms TTOrder.RawBasis.spans

-- TTOrder.Cost.RawBasis.Move
#check TTOrder.RawBasis.keys_mem
#print axioms TTOrder.RawBasis.keys_mem
#check TTOrder.RawBasis.keys_size
#print axioms TTOrder.RawBasis.keys_size
#check TTOrder.RawBasis.locate_spec
#print axioms TTOrder.RawBasis.locate_spec
#check TTOrder.RawBasis.tabulate
#print axioms TTOrder.RawBasis.tabulate
#check TTOrder.RawBasis.push_eq
#print axioms TTOrder.RawBasis.push_eq

-- TTOrder.Cost.RawBasis.Correct
#check TTOrder.RawBasis.linear
#print axioms TTOrder.RawBasis.linear
#check TTOrder.RawBasis.extend_eq
#print axioms TTOrder.RawBasis.extend_eq
#check TTOrder.RawBasis.generates_step
#print axioms TTOrder.RawBasis.generates_step
#check TTOrder.RawBasis.generates
#print axioms TTOrder.RawBasis.generates

-- TTOrder.Cost.RawBasis.Passes
#check TTOrder.RawBasis.score
#print axioms TTOrder.RawBasis.score
#check TTOrder.RawBasis.track_length
#print axioms TTOrder.RawBasis.track_length
#check TTOrder.RawBasis.track_at
#print axioms TTOrder.RawBasis.track_at
#check TTOrder.RawBasis.tiles_eq
#print axioms TTOrder.RawBasis.tiles_eq
#check TTOrder.RawBasis.side_map
#print axioms TTOrder.RawBasis.side_map
#check TTOrder.RawBasis.passes_iff
#print axioms TTOrder.RawBasis.passes_iff

-- TTOrder.Cost.RawBasis.Order
#check TTOrder.RawBasis.width_one
#print axioms TTOrder.RawBasis.width_one
#check TTOrder.RawBasis.order_iff
#print axioms TTOrder.RawBasis.order_iff
#check TTOrder.RawBasis.supplied
#print axioms TTOrder.RawBasis.supplied

-- TTOrder.Cost.FlatPoint
#check TTOrder.FlatPoint.component
#print axioms TTOrder.FlatPoint.component
#check TTOrder.FlatPoint.act_vector
#print axioms TTOrder.FlatPoint.act_vector
#check TTOrder.FlatPoint.sweep_data
#print axioms TTOrder.FlatPoint.sweep_data
#check TTOrder.FlatPoint.value_data
#print axioms TTOrder.FlatPoint.value_data
#check TTOrder.FlatPoint.stable_of_length
#print axioms TTOrder.FlatPoint.stable_of_length
#check TTOrder.FlatPoint.suffix_word
#print axioms TTOrder.FlatPoint.suffix_word
#check TTOrder.FlatPoint.stable_rational
#print axioms TTOrder.FlatPoint.stable_rational

-- TTOrder.Cost.Trace.Basic
#check TTOrder.Labelled.subset
#print axioms TTOrder.Labelled.subset
#check TTOrder.Labelled.rows_retain
#print axioms TTOrder.Labelled.rows_retain
#check TTOrder.Labelled.rows_candidates
#print axioms TTOrder.Labelled.rows_candidates
#check TTOrder.Labelled.rows_update
#print axioms TTOrder.Labelled.rows_update

-- TTOrder.Cost.Trace.Sound
#check TTOrder.Labelled.lift
#print axioms TTOrder.Labelled.lift
#check TTOrder.Labelled.stable
#print axioms TTOrder.Labelled.stable
#check TTOrder.Labelled.tracks
#print axioms TTOrder.Labelled.tracks

-- TTOrder.Cost.Trace.Minor
#check TTOrder.Labelled.witness_eq
#print axioms TTOrder.Labelled.witness_eq

-- TTOrder.Cost.FlatSolve
#check TTOrder.FlatSolve.solve_eq
#print axioms TTOrder.FlatSolve.solve_eq
#check TTOrder.FlatSolve.solve_outside
#print axioms TTOrder.FlatSolve.solve_outside

-- TTOrder.Cost.FlatBuild.Stream
#check TTOrder.FlatBuild.eq_stream
#print axioms TTOrder.FlatBuild.eq_stream
#check TTOrder.FlatBuild.run_eq
#print axioms TTOrder.FlatBuild.run_eq

-- TTOrder.Cost.FlatBuild.Lookup
#check TTOrder.FlatBuild.forwards
#print axioms TTOrder.FlatBuild.forwards
#check TTOrder.FlatBuild.materialize
#print axioms TTOrder.FlatBuild.materialize
#check TTOrder.FlatBuild.xval
#print axioms TTOrder.FlatBuild.xval
#check TTOrder.FlatBuild.rightval
#print axioms TTOrder.FlatBuild.rightval
#check TTOrder.FlatBuild.make_eq
#print axioms TTOrder.FlatBuild.make_eq

-- TTOrder.Cost.FlatBuild.Layer
#check TTOrder.FlatBuild.side_cons
#print axioms TTOrder.FlatBuild.side_cons
#check TTOrder.FlatBuild.sample
#print axioms TTOrder.FlatBuild.sample
#check TTOrder.FlatBuild.component_layer
#print axioms TTOrder.FlatBuild.component_layer
#check TTOrder.FlatBuild.component_last
#print axioms TTOrder.FlatBuild.component_last

-- TTOrder.Cost.FlatBuild.Assemble
#check TTOrder.FlatBuild.dim_read
#print axioms TTOrder.FlatBuild.dim_read
#check TTOrder.FlatBuild.side_next
#print axioms TTOrder.FlatBuild.side_next
#check TTOrder.FlatBuild.empty_stream
#print axioms TTOrder.FlatBuild.empty_stream
#check TTOrder.FlatBuild.assemble
#print axioms TTOrder.FlatBuild.assemble

-- TTOrder.Cost.FlatBuild
#check TTOrder.FlatBuild.realizes
#print axioms TTOrder.FlatBuild.realizes
#check TTOrder.FlatBuild.writes
#print axioms TTOrder.FlatBuild.writes

-- TTOrder.Cost.Six
#check TTOrder.Six.lift_data
#print axioms TTOrder.Six.lift_data
#check TTOrder.Six.run
#print axioms TTOrder.Six.run
#check TTOrder.Six.eval
#print axioms TTOrder.Six.eval
#check TTOrder.Six.bonds
#print axioms TTOrder.Six.bonds
#check TTOrder.Six.order
#print axioms TTOrder.Six.order
#check TTOrder.Six.finite_grid
#print axioms TTOrder.Six.finite_grid
#check TTOrder.Six.rational_grid
#print axioms TTOrder.Six.rational_grid

-- TTOrder.Cost.Characters
#check TTOrder.Characters.bound
#print axioms TTOrder.Characters.bound
#check TTOrder.Characters.mem_chars
#print axioms TTOrder.Characters.mem_chars
#check TTOrder.Characters.length_chars
#print axioms TTOrder.Characters.length_chars
#check TTOrder.Characters.nodup_chars
#print axioms TTOrder.Characters.nodup_chars

-- TTOrder.Cost.Characters.Chart
#check TTOrder.Characters.coord_apply
#print axioms TTOrder.Characters.coord_apply
#check TTOrder.Characters.resolve
#print axioms TTOrder.Characters.resolve
#check TTOrder.Characters.value_eq
#print axioms TTOrder.Characters.value_eq
#check TTOrder.Characters.isRoot
#print axioms TTOrder.Characters.isRoot
#check TTOrder.Characters.of_root
#print axioms TTOrder.Characters.of_root
#check TTOrder.Characters.exists_site
#print axioms TTOrder.Characters.exists_site

-- TTOrder.Cost.Characters.Roots
#check TTOrder.Characters.Exact.length
#print axioms TTOrder.Characters.Exact.length
#check TTOrder.Characters.finite_exact
#print axioms TTOrder.Characters.finite_exact
#check TTOrder.Characters.rational_exact
#print axioms TTOrder.Characters.rational_exact

-- TTOrder.Cost.Characters.Records
#check TTOrder.Characters.roots_perm
#print axioms TTOrder.Characters.roots_perm
#check TTOrder.Characters.sites_iff
#print axioms TTOrder.Characters.sites_iff
#check TTOrder.Characters.records_perm
#print axioms TTOrder.Characters.records_perm
#check TTOrder.Characters.records_length
#print axioms TTOrder.Characters.records_length

-- TTOrder.Cost.Partial.Menu
#check TTOrder.Partial.choice_iff
#print axioms TTOrder.Partial.choice_iff
#check TTOrder.Partial.spec_shared
#print axioms TTOrder.Partial.spec_shared
#check TTOrder.Partial.merge_onto
#print axioms TTOrder.Partial.merge_onto
#check TTOrder.Partial.chosen
#print axioms TTOrder.Partial.chosen

-- TTOrder.Cost.Partial.Action
#check TTOrder.Partial.factor_eq
#print axioms TTOrder.Partial.factor_eq
#check TTOrder.Partial.product_eq
#print axioms TTOrder.Partial.product_eq
#check TTOrder.Partial.push_eq
#print axioms TTOrder.Partial.push_eq

-- TTOrder.Cost.Partial.Sound
#check TTOrder.Partial.advance
#print axioms TTOrder.Partial.advance
#check TTOrder.Partial.captures
#print axioms TTOrder.Partial.captures

-- TTOrder.Cost.Partial.Check
#check TTOrder.Partial.path_length
#print axioms TTOrder.Partial.path_length
#check TTOrder.Partial.path_at
#print axioms TTOrder.Partial.path_at
#check TTOrder.Partial.layers_eq
#print axioms TTOrder.Partial.layers_eq
#check TTOrder.Partial.trivial_size
#print axioms TTOrder.Partial.trivial_size
#check TTOrder.Partial.rational_size
#print axioms TTOrder.Partial.rational_size
#check TTOrder.Partial.check_iff
#print axioms TTOrder.Partial.check_iff

-- TTOrder.Cost.FlatPad.Entry
#check TTOrder.FlatPad.old
#print axioms TTOrder.FlatPad.old
#check TTOrder.FlatPad.fresh
#print axioms TTOrder.FlatPad.fresh
#check TTOrder.FlatPad.first_eq
#print axioms TTOrder.FlatPad.first_eq
#check TTOrder.FlatPad.later_eq
#print axioms TTOrder.FlatPad.later_eq

-- TTOrder.Cost.FlatPad
#check TTOrder.FlatPad.run_cons
#print axioms TTOrder.FlatPad.run_cons
#check TTOrder.FlatPad.suffix_eq
#print axioms TTOrder.FlatPad.suffix_eq
#check TTOrder.FlatPad.run_eq
#print axioms TTOrder.FlatPad.run_eq
#check TTOrder.FlatPad.write_eq
#print axioms TTOrder.FlatPad.write_eq
#check TTOrder.FlatPad.eval_eq
#print axioms TTOrder.FlatPad.eval_eq
#check TTOrder.FlatPad.fits
#print axioms TTOrder.FlatPad.fits
#check TTOrder.FlatPad.hasOrder
#print axioms TTOrder.FlatPad.hasOrder

-- TTOrder.Cost.Prepare.Query
#check TTOrder.Prepare.ask_tests
#print axioms TTOrder.Prepare.ask_tests
#check TTOrder.Prepare.side_code
#print axioms TTOrder.Prepare.side_code
#check TTOrder.Prepare.ask_run
#print axioms TTOrder.Prepare.ask_run
#check TTOrder.Prepare.cut_run
#print axioms TTOrder.Prepare.cut_run
#check TTOrder.Prepare.capped_eq
#print axioms TTOrder.Prepare.capped_eq
#check TTOrder.Prepare.capped_cost
#print axioms TTOrder.Prepare.capped_cost
#check TTOrder.Prepare.answer_eq
#print axioms TTOrder.Prepare.answer_eq
#check TTOrder.Prepare.play_eq
#print axioms TTOrder.Prepare.play_eq
#check TTOrder.Prepare.play_cost
#print axioms TTOrder.Prepare.play_cost

-- TTOrder.Cost.Prepare.Last
#check TTOrder.Prepare.tryLast_tests
#print axioms TTOrder.Prepare.tryLast_tests
#check TTOrder.Prepare.tryLast_run
#print axioms TTOrder.Prepare.tryLast_run
#check TTOrder.Prepare.single_tests
#print axioms TTOrder.Prepare.single_tests
#check TTOrder.Prepare.single_some
#print axioms TTOrder.Prepare.single_some
#check TTOrder.Prepare.single_none
#print axioms TTOrder.Prepare.single_none
#check TTOrder.Prepare.gate_tests
#print axioms TTOrder.Prepare.gate_tests
#check TTOrder.Prepare.gate_some
#print axioms TTOrder.Prepare.gate_some
#check TTOrder.Prepare.gate_none
#print axioms TTOrder.Prepare.gate_none

-- TTOrder.Cost.Prepare.Grow
#check TTOrder.Prepare.length_extensions
#print axioms TTOrder.Prepare.length_extensions
#check TTOrder.Prepare.extension_ok
#print axioms TTOrder.Prepare.extension_ok
#check TTOrder.Prepare.extend_tests
#print axioms TTOrder.Prepare.extend_tests
#check TTOrder.Prepare.grow_tests
#print axioms TTOrder.Prepare.grow_tests
#check TTOrder.Prepare.extend_some
#print axioms TTOrder.Prepare.extend_some
#check TTOrder.Prepare.extend_none
#print axioms TTOrder.Prepare.extend_none
#check TTOrder.Prepare.grow_spec
#print axioms TTOrder.Prepare.grow_spec

-- TTOrder.Cost.Prepare.Reach
#check TTOrder.Prepare.settled
#print axioms TTOrder.Prepare.settled
#check TTOrder.Prepare.starts
#print axioms TTOrder.Prepare.starts
#check TTOrder.Prepare.visit_path
#print axioms TTOrder.Prepare.visit_path
#check TTOrder.Prepare.reach_iff
#print axioms TTOrder.Prepare.reach_iff
#check TTOrder.Prepare.visit_cost
#print axioms TTOrder.Prepare.visit_cost
#check TTOrder.Prepare.closure_cost
#print axioms TTOrder.Prepare.closure_cost

-- TTOrder.Cost.Prepare.Blocks
#check TTOrder.Prepare.request_count
#print axioms TTOrder.Prepare.request_count
#check TTOrder.Prepare.blocks_tests
#print axioms TTOrder.Prepare.blocks_tests
#check TTOrder.Prepare.answer_at
#print axioms TTOrder.Prepare.answer_at
#check TTOrder.Prepare.edge_iff
#print axioms TTOrder.Prepare.edge_iff
#check TTOrder.Prepare.seed_iff
#print axioms TTOrder.Prepare.seed_iff
#check TTOrder.Prepare.blocks_run
#print axioms TTOrder.Prepare.blocks_run

-- TTOrder.Cost.Prepare.Minimum
#check TTOrder.Prepare.least_cost
#print axioms TTOrder.Prepare.least_cost
#check TTOrder.Prepare.least_cases
#print axioms TTOrder.Prepare.least_cases
#check TTOrder.Prepare.raw_mem
#print axioms TTOrder.Prepare.raw_mem
#check TTOrder.Prepare.least_spec
#print axioms TTOrder.Prepare.least_spec

-- TTOrder.Cost.Prepare.Survey
#check TTOrder.Prepare.askAll_eq
#print axioms TTOrder.Prepare.askAll_eq
#check TTOrder.Prepare.askAll_cost
#print axioms TTOrder.Prepare.askAll_cost
#check TTOrder.Prepare.survey_cost
#print axioms TTOrder.Prepare.survey_cost
#check TTOrder.Prepare.triples_mem
#print axioms TTOrder.Prepare.triples_mem
#check TTOrder.Prepare.survey_eq
#print axioms TTOrder.Prepare.survey_eq
#check TTOrder.Prepare.clean_iff
#print axioms TTOrder.Prepare.clean_iff
#check TTOrder.Prepare.detects
#print axioms TTOrder.Prepare.detects
#check TTOrder.Prepare.recover_side
#print axioms TTOrder.Prepare.recover_side

-- TTOrder.Cost.Prepare.Boundary
#check TTOrder.Prepare.boundary_cost
#print axioms TTOrder.Prepare.boundary_cost
#check TTOrder.Prepare.boundary_some
#print axioms TTOrder.Prepare.boundary_some
#check TTOrder.Prepare.boundary_success
#print axioms TTOrder.Prepare.boundary_success
#check TTOrder.Prepare.check_cost
#print axioms TTOrder.Prepare.check_cost
#check TTOrder.Prepare.check_some
#print axioms TTOrder.Prepare.check_some
#check TTOrder.Prepare.check_success
#print axioms TTOrder.Prepare.check_success

-- TTOrder.Cost.Prepare.Catalogue
#check TTOrder.Prepare.catalogue_cost
#print axioms TTOrder.Prepare.catalogue_cost
#check TTOrder.Prepare.Book.Valid.mem
#print axioms TTOrder.Prepare.Book.Valid.mem
#check TTOrder.Prepare.Book.Valid.size
#print axioms TTOrder.Prepare.Book.Valid.size
#check TTOrder.Prepare.candidate_of_strong
#print axioms TTOrder.Prepare.candidate_of_strong
#check TTOrder.Prepare.catalogue_spec
#print axioms TTOrder.Prepare.catalogue_spec

-- TTOrder.Cost.Prepare.Row
#check TTOrder.Prepare.row_tests
#print axioms TTOrder.Prepare.row_tests
#check TTOrder.Prepare.Ready.outer_eq
#print axioms TTOrder.Prepare.Ready.outer_eq
#check TTOrder.Prepare.Ready.pivot_size
#print axioms TTOrder.Prepare.Ready.pivot_size
#check TTOrder.Prepare.row_spec
#print axioms TTOrder.Prepare.row_spec
#check TTOrder.Prepare.row_ops
#print axioms TTOrder.Prepare.row_ops

-- TTOrder.Cost.Prepare.Pivot
#check TTOrder.Prepare.Data.Valid.map
#print axioms TTOrder.Prepare.Data.Valid.map
#check TTOrder.Prepare.decode_table
#print axioms TTOrder.Prepare.decode_table
#check TTOrder.Prepare.pivot_some
#print axioms TTOrder.Prepare.pivot_some
#check TTOrder.Prepare.pivot_ready
#print axioms TTOrder.Prepare.pivot_ready
#check TTOrder.Prepare.pivot_cost
#print axioms TTOrder.Prepare.pivot_cost

-- TTOrder.Cost.Prepare.Candidates
#check TTOrder.Prepare.slots_length
#print axioms TTOrder.Prepare.slots_length
#check TTOrder.Prepare.mem_slots
#print axioms TTOrder.Prepare.mem_slots
#check TTOrder.Prepare.enumerate_length
#print axioms TTOrder.Prepare.enumerate_length
#check TTOrder.Prepare.enumerate_blocks
#print axioms TTOrder.Prepare.enumerate_blocks

-- TTOrder.Cost.Prepare.Inspect
#check TTOrder.Prepare.Inspect.options_length
#print axioms TTOrder.Prepare.Inspect.options_length
#check TTOrder.Prepare.Inspect.Exact.selected
#print axioms TTOrder.Prepare.Inspect.Exact.selected
#check TTOrder.Prepare.Inspect.Exact.option
#print axioms TTOrder.Prepare.Inspect.Exact.option
#check TTOrder.Prepare.Inspect.Exact.best_mem
#print axioms TTOrder.Prepare.Inspect.Exact.best_mem

-- TTOrder.Cost.Prepare.Uniform
#check TTOrder.Prepare.Inspect.Exact.pool_spec
#print axioms TTOrder.Prepare.Inspect.Exact.pool_spec
#check TTOrder.Prepare.Inspect.Exact.uniform
#print axioms TTOrder.Prepare.Inspect.Exact.uniform

-- TTOrder.Cost.Prepare.Ratings
#check TTOrder.Prepare.winner_spec
#print axioms TTOrder.Prepare.winner_spec
#check TTOrder.Prepare.zipped
#print axioms TTOrder.Prepare.zipped
#check TTOrder.Prepare.dominates_iff
#print axioms TTOrder.Prepare.dominates_iff
#check TTOrder.Prepare.lower_eq
#print axioms TTOrder.Prepare.lower_eq
#check TTOrder.Prepare.splice_eq
#print axioms TTOrder.Prepare.splice_eq
#check TTOrder.Prepare.pick_rule
#print axioms TTOrder.Prepare.pick_rule

-- TTOrder.Cost.Prepare.Read
#check TTOrder.Prepare.labels_size
#print axioms TTOrder.Prepare.labels_size
#check TTOrder.Prepare.labels_full
#print axioms TTOrder.Prepare.labels_full
#check TTOrder.Prepare.aux_spec
#print axioms TTOrder.Prepare.aux_spec
#check TTOrder.Prepare.read_spec
#print axioms TTOrder.Prepare.read_spec

-- TTOrder.Cost.Prepare.Batch
#check TTOrder.Prepare.snapshot_spec
#print axioms TTOrder.Prepare.snapshot_spec
#check TTOrder.Prepare.dispatch_spec
#print axioms TTOrder.Prepare.dispatch_spec

-- TTOrder.Cost.Prepare.Front
#check TTOrder.Prepare.children_rule
#print axioms TTOrder.Prepare.children_rule
#check TTOrder.Prepare.fresh_eq
#print axioms TTOrder.Prepare.fresh_eq
#check TTOrder.Prepare.fetch_eq
#print axioms TTOrder.Prepare.fetch_eq
#check TTOrder.Prepare.fetch_tests
#print axioms TTOrder.Prepare.fetch_tests
#check TTOrder.Prepare.Accurate.next_eq
#print axioms TTOrder.Prepare.Accurate.next_eq
#check TTOrder.Prepare.front_spec
#print axioms TTOrder.Prepare.front_spec

-- TTOrder.Cost.Prepare.Sparse
#check TTOrder.Prepare.Accurate.reached_eq
#print axioms TTOrder.Prepare.Accurate.reached_eq
#check TTOrder.Prepare.fill_agree
#print axioms TTOrder.Prepare.fill_agree
#check TTOrder.Prepare.Accurate.stages_eq
#print axioms TTOrder.Prepare.Accurate.stages_eq
#check TTOrder.Prepare.Accurate.evaluate_eq
#print axioms TTOrder.Prepare.Accurate.evaluate_eq
#check TTOrder.Prepare.relay_run
#print axioms TTOrder.Prepare.relay_run
#check TTOrder.Prepare.relay_tests
#print axioms TTOrder.Prepare.relay_tests
#check TTOrder.Prepare.solve_spec
#print axioms TTOrder.Prepare.solve_spec

-- TTOrder.Cost.Prepare.Plan
#check TTOrder.Prepare.Handles.local_rule
#print axioms TTOrder.Prepare.Handles.local_rule
#check TTOrder.Prepare.Handles.program
#print axioms TTOrder.Prepare.Handles.program
#check TTOrder.Prepare.Handles.solve
#print axioms TTOrder.Prepare.Handles.solve
#check TTOrder.Prepare.Handles.root
#print axioms TTOrder.Prepare.Handles.root

-- TTOrder.Cost.Prepare.Loaded
#check TTOrder.Prepare.Loaded.mono
#print axioms TTOrder.Prepare.Loaded.mono
#check TTOrder.Prepare.Loaded.lookup
#print axioms TTOrder.Prepare.Loaded.lookup
#check TTOrder.Prepare.execute_spec
#print axioms TTOrder.Prepare.execute_spec

-- TTOrder.Cost.Prepare.Handle
#check TTOrder.Prepare.process_spec
#print axioms TTOrder.Prepare.process_spec
#check TTOrder.Prepare.handles_handler
#print axioms TTOrder.Prepare.handles_handler

-- TTOrder.Cost.Prepare.Rank
#check TTOrder.Prepare.mem_residual
#print axioms TTOrder.Prepare.mem_residual
#check TTOrder.Prepare.zero_column
#print axioms TTOrder.Prepare.zero_column
#check TTOrder.Prepare.clear_rank
#print axioms TTOrder.Prepare.clear_rank
#check TTOrder.Prepare.scan_rank
#print axioms TTOrder.Prepare.scan_rank
#check TTOrder.Prepare.select_rank
#print axioms TTOrder.Prepare.select_rank

-- TTOrder.Cost.Prepare.Matrix
#check TTOrder.Prepare.flatten_injective
#print axioms TTOrder.Prepare.flatten_injective
#check TTOrder.Prepare.commute_span
#print axioms TTOrder.Prepare.commute_span
#check TTOrder.Prepare.central_iff
#print axioms TTOrder.Prepare.central_iff
#check TTOrder.Prepare.dimension_eq
#print axioms TTOrder.Prepare.dimension_eq
#check TTOrder.Prepare.contains_iff
#print axioms TTOrder.Prepare.contains_iff

-- TTOrder.Cost.Prepare.Shrink
#check TTOrder.Prepare.shrink_spec
#print axioms TTOrder.Prepare.shrink_spec
#check TTOrder.Prepare.prune_spec
#print axioms TTOrder.Prepare.prune_spec

-- TTOrder.Cost.Prepare.Powers
#check TTOrder.Prepare.powers_size
#print axioms TTOrder.Prepare.powers_size
#check TTOrder.Prepare.powers_step
#print axioms TTOrder.Prepare.powers_step
#check TTOrder.Prepare.powers_one
#print axioms TTOrder.Prepare.powers_one
#check TTOrder.Prepare.powers_le
#print axioms TTOrder.Prepare.powers_le
#check TTOrder.Prepare.powers_stable
#print axioms TTOrder.Prepare.powers_stable
#check TTOrder.Prepare.powers_progress
#print axioms TTOrder.Prepare.powers_progress
#check TTOrder.Prepare.generate_eq
#print axioms TTOrder.Prepare.generate_eq
#check TTOrder.Prepare.generate_size
#print axioms TTOrder.Prepare.generate_size

-- TTOrder.Cost.Prepare.Represent
#check TTOrder.Prepare.generator_size
#print axioms TTOrder.Prepare.generator_size
#check TTOrder.Prepare.reps_eq
#print axioms TTOrder.Prepare.reps_eq
#check TTOrder.Prepare.inspect_exact
#print axioms TTOrder.Prepare.inspect_exact

-- TTOrder.Cost.Prepare.Channels
#check TTOrder.Prepare.columns_full
#print axioms TTOrder.Prepare.columns_full
#check TTOrder.Prepare.columns_size
#print axioms TTOrder.Prepare.columns_size
#check TTOrder.Prepare.materialize_eq
#print axioms TTOrder.Prepare.materialize_eq
#check TTOrder.Prepare.carry_cons
#print axioms TTOrder.Prepare.carry_cons
#check TTOrder.Prepare.carry_congr
#print axioms TTOrder.Prepare.carry_congr
#check TTOrder.Prepare.mem_batch
#print axioms TTOrder.Prepare.mem_batch

-- TTOrder.Cost.Prepare.Carry
#check TTOrder.Prepare.shrink_batch
#print axioms TTOrder.Prepare.shrink_batch
#check TTOrder.Prepare.collect_span
#print axioms TTOrder.Prepare.collect_span
#check TTOrder.Prepare.collect_sound
#print axioms TTOrder.Prepare.collect_sound
#check TTOrder.Prepare.collect_size
#print axioms TTOrder.Prepare.collect_size
#check TTOrder.Prepare.collect_cost
#print axioms TTOrder.Prepare.collect_cost

-- TTOrder.Cost.Prepare.Minor
#check TTOrder.Prepare.fixed_eq
#print axioms TTOrder.Prepare.fixed_eq
#check TTOrder.Prepare.normalized_eq
#print axioms TTOrder.Prepare.normalized_eq
#check TTOrder.Prepare.weights
#print axioms TTOrder.Prepare.weights
#check TTOrder.Prepare.carry_eq
#print axioms TTOrder.Prepare.carry_eq
#check TTOrder.Prepare.minor_eq
#print axioms TTOrder.Prepare.minor_eq

-- TTOrder.Cost.Prepare.Classifier
#check TTOrder.Prepare.coefficients_size
#print axioms TTOrder.Prepare.coefficients_size
#check TTOrder.Prepare.scale_eq
#print axioms TTOrder.Prepare.scale_eq
#check TTOrder.Prepare.coefficient_space
#print axioms TTOrder.Prepare.coefficient_space
#check TTOrder.Prepare.measures_classify
#print axioms TTOrder.Prepare.measures_classify

-- TTOrder.Cost.Prepare.ColumnCost
#check TTOrder.Prepare.fixed_cost
#print axioms TTOrder.Prepare.fixed_cost
#check TTOrder.Prepare.sum_cost
#print axioms TTOrder.Prepare.sum_cost
#check TTOrder.Prepare.normalize_cost
#print axioms TTOrder.Prepare.normalize_cost
#check TTOrder.Prepare.block_cost
#print axioms TTOrder.Prepare.block_cost
#check TTOrder.Prepare.channel_cost
#print axioms TTOrder.Prepare.channel_cost

-- TTOrder.Cost.Prepare.InspectCost
#check TTOrder.Prepare.rounds_cost
#print axioms TTOrder.Prepare.rounds_cost
#check TTOrder.Prepare.inspect_cost
#print axioms TTOrder.Prepare.inspect_cost
#check TTOrder.Prepare.extraction_cost
#print axioms TTOrder.Prepare.extraction_cost
#check TTOrder.Prepare.class_cost
#print axioms TTOrder.Prepare.class_cost

-- TTOrder.Cost.Prepare.Interval
#check TTOrder.Prepare.extra_cost
#print axioms TTOrder.Prepare.extra_cost
#check TTOrder.Prepare.interval_spec
#print axioms TTOrder.Prepare.interval_spec

-- TTOrder.Cost.Prepare.Memo
#check TTOrder.Prepare.store_outside
#print axioms TTOrder.Prepare.store_outside
#check TTOrder.Prepare.archive_keep
#print axioms TTOrder.Prepare.archive_keep
#check TTOrder.Prepare.archive_new
#print axioms TTOrder.Prepare.archive_new
#check TTOrder.Prepare.install_spec
#print axioms TTOrder.Prepare.install_spec
#check TTOrder.Prepare.archive_spec
#print axioms TTOrder.Prepare.archive_spec

-- TTOrder.Cost.Prepare.Small
#check TTOrder.Prepare.Small.handles
#print axioms TTOrder.Prepare.Small.handles
#check TTOrder.Prepare.Ready.axes
#print axioms TTOrder.Prepare.Ready.axes
#check TTOrder.Prepare.small_of_card
#print axioms TTOrder.Prepare.small_of_card
#check TTOrder.Prepare.Small.solve
#print axioms TTOrder.Prepare.Small.solve
#check TTOrder.Prepare.Small.root
#print axioms TTOrder.Prepare.Small.root
#check TTOrder.Prepare.Small.on_train
#print axioms TTOrder.Prepare.Small.on_train

-- TTOrder.Cost.Prepare.Component
#check TTOrder.Prepare.final_spec
#print axioms TTOrder.Prepare.final_spec
#check TTOrder.Prepare.component_spec
#print axioms TTOrder.Prepare.component_spec

-- TTOrder.Cost.Queue.Keys
#check TTOrder.Queue.View.mem
#print axioms TTOrder.Queue.View.mem
#check TTOrder.Queue.View.inj
#print axioms TTOrder.Queue.View.inj
#check TTOrder.Queue.View.length
#print axioms TTOrder.Queue.View.length
#check TTOrder.Queue.Lists.mem
#print axioms TTOrder.Queue.Lists.mem
#check TTOrder.Queue.Implements.step
#print axioms TTOrder.Queue.Implements.step
#check TTOrder.Queue.Implements.space
#print axioms TTOrder.Queue.Implements.space
#check TTOrder.Queue.Implements.keys
#print axioms TTOrder.Queue.Implements.keys
#check TTOrder.Queue.Implements.all_keys
#print axioms TTOrder.Queue.Implements.all_keys

-- TTOrder.Cost.Queue.Search
#check TTOrder.Queue.pick_valid
#print axioms TTOrder.Queue.pick_valid
#check TTOrder.Queue.picked
#print axioms TTOrder.Queue.picked
#check TTOrder.Queue.round_length
#print axioms TTOrder.Queue.round_length
#check TTOrder.Queue.Implements.fits_round
#print axioms TTOrder.Queue.Implements.fits_round
#check TTOrder.Queue.Implements.attempt
#print axioms TTOrder.Queue.Implements.attempt
#check TTOrder.Queue.Implements.bank
#print axioms TTOrder.Queue.Implements.bank
#check TTOrder.Queue.Implements.answer
#print axioms TTOrder.Queue.Implements.answer
#check TTOrder.Queue.Implements.complete
#print axioms TTOrder.Queue.Implements.complete

-- TTOrder.Cost.Queue.Walk
#check TTOrder.Queue.View.minus_eq
#print axioms TTOrder.Queue.View.minus_eq
#check TTOrder.Queue.View.restrict_eq
#print axioms TTOrder.Queue.View.restrict_eq
#check TTOrder.Queue.View.prefix
#print axioms TTOrder.Queue.View.prefix
#check TTOrder.Queue.View.key_nodup
#print axioms TTOrder.Queue.View.key_nodup
#check TTOrder.Queue.pack
#print axioms TTOrder.Queue.pack
#check TTOrder.Queue.covers
#print axioms TTOrder.Queue.covers
#check TTOrder.Queue.verify_iff
#print axioms TTOrder.Queue.verify_iff

-- TTOrder.Cost.Queue.Record
#check TTOrder.Queue.legal
#print axioms TTOrder.Queue.legal
#check TTOrder.Queue.available
#print axioms TTOrder.Queue.available
#check TTOrder.Queue.recorded
#print axioms TTOrder.Queue.recorded
#check TTOrder.Queue.replay_table
#print axioms TTOrder.Queue.replay_table

-- TTOrder.Cost.Queue.Store
#check TTOrder.Queue.read_map
#print axioms TTOrder.Queue.read_map
#check TTOrder.Queue.Implements.exact_output
#print axioms TTOrder.Queue.Implements.exact_output
#check TTOrder.Queue.Implements.out_size
#print axioms TTOrder.Queue.Implements.out_size
#check TTOrder.Queue.Stored.mono
#print axioms TTOrder.Queue.Stored.mono
#check TTOrder.Queue.Stored.decode
#print axioms TTOrder.Queue.Stored.decode

-- TTOrder.Cost.FlatPivot.Basic
#check TTOrder.FlatPivot.subset
#print axioms TTOrder.FlatPivot.subset
#check TTOrder.FlatPivot.rows_retain
#print axioms TTOrder.FlatPivot.rows_retain
#check TTOrder.FlatPivot.rows_update
#print axioms TTOrder.FlatPivot.rows_update

-- TTOrder.Cost.FlatPivot.Trace
#check TTOrder.FlatPivot.advance
#print axioms TTOrder.FlatPivot.advance
#check TTOrder.FlatPivot.tracks
#print axioms TTOrder.FlatPivot.tracks

-- TTOrder.Cost.FlatPivot
#check TTOrder.FlatPivot.get_label
#print axioms TTOrder.FlatPivot.get_label
#check TTOrder.FlatPivot.from_label
#print axioms TTOrder.FlatPivot.from_label
#check TTOrder.FlatPivot.witness_spec
#print axioms TTOrder.FlatPivot.witness_spec

-- TTOrder.Cost.FlatBook.Keys
#check TTOrder.FlatBook.ground_mem
#print axioms TTOrder.FlatBook.ground_mem
#check TTOrder.FlatBook.ground_preimage
#print axioms TTOrder.FlatBook.ground_preimage
#check TTOrder.FlatBook.singleton
#print axioms TTOrder.FlatBook.singleton
#check TTOrder.FlatBook.key_filter
#print axioms TTOrder.FlatBook.key_filter
#check TTOrder.FlatBook.nonempty
#print axioms TTOrder.FlatBook.nonempty
#check TTOrder.FlatBook.any_key
#print axioms TTOrder.FlatBook.any_key
#check TTOrder.FlatBook.add_key
#print axioms TTOrder.FlatBook.add_key
#check TTOrder.FlatBook.diff_key
#print axioms TTOrder.FlatBook.diff_key
#check TTOrder.FlatBook.meets_key
#print axioms TTOrder.FlatBook.meets_key
#check TTOrder.FlatBook.contained_key
#print axioms TTOrder.FlatBook.contained_key
#check TTOrder.FlatBook.cover
#print axioms TTOrder.FlatBook.cover
#check TTOrder.FlatBook.ground_key
#print axioms TTOrder.FlatBook.ground_key
#check TTOrder.FlatBook.ground_length
#print axioms TTOrder.FlatBook.ground_length
#check TTOrder.FlatBook.any_ground
#print axioms TTOrder.FlatBook.any_ground
#check TTOrder.FlatBook.all_ground
#print axioms TTOrder.FlatBook.all_ground
#check TTOrder.FlatBook.neg_key
#print axioms TTOrder.FlatBook.neg_key
#check TTOrder.FlatBook.rest_key
#print axioms TTOrder.FlatBook.rest_key
#check TTOrder.FlatBook.Accurate.test_key
#print axioms TTOrder.FlatBook.Accurate.test_key
#check TTOrder.FlatBook.Accurate.cut_key
#print axioms TTOrder.FlatBook.Accurate.cut_key

-- TTOrder.Cost.FlatBook.Least
#check TTOrder.FlatBook.step_key
#print axioms TTOrder.FlatBook.step_key
#check TTOrder.FlatBook.walk_key
#print axioms TTOrder.FlatBook.walk_key
#check TTOrder.FlatBook.walk_mem
#print axioms TTOrder.FlatBook.walk_mem
#check TTOrder.FlatBook.Accurate.edge_key
#print axioms TTOrder.FlatBook.Accurate.edge_key
#check TTOrder.FlatBook.Accurate.seed_key
#print axioms TTOrder.FlatBook.Accurate.seed_key
#check TTOrder.FlatBook.Accurate.raw_key
#print axioms TTOrder.FlatBook.Accurate.raw_key
#check TTOrder.FlatBook.Accurate.least_key
#print axioms TTOrder.FlatBook.Accurate.least_key
#check TTOrder.FlatBook.Accurate.cell_key
#print axioms TTOrder.FlatBook.Accurate.cell_key

-- TTOrder.Cost.FlatBook.Survey
#check TTOrder.FlatBook.crosses_key
#print axioms TTOrder.FlatBook.crosses_key
#check TTOrder.FlatBook.Accurate.side_key
#print axioms TTOrder.FlatBook.Accurate.side_key
#check TTOrder.FlatBook.Accurate.candidate_key
#print axioms TTOrder.FlatBook.Accurate.candidate_key
#check TTOrder.FlatBook.Accurate.clean_key
#print axioms TTOrder.FlatBook.Accurate.clean_key
#check TTOrder.FlatBook.Accurate.strong_candidate
#print axioms TTOrder.FlatBook.Accurate.strong_candidate
#check TTOrder.FlatBook.Accurate.recognizes
#print axioms TTOrder.FlatBook.Accurate.recognizes

-- TTOrder.Cost.FlatBook.Boundary
#check TTOrder.FlatBook.Accurate.valid_key
#print axioms TTOrder.FlatBook.Accurate.valid_key
#check TTOrder.FlatBook.Accurate.choices_sound
#print axioms TTOrder.FlatBook.Accurate.choices_sound
#check TTOrder.FlatBook.Accurate.left_sound
#print axioms TTOrder.FlatBook.Accurate.left_sound
#check TTOrder.FlatBook.Accurate.choices_complete
#print axioms TTOrder.FlatBook.Accurate.choices_complete
#check TTOrder.FlatBook.Accurate.accept_key
#print axioms TTOrder.FlatBook.Accurate.accept_key

-- TTOrder.Cost.FlatBook
#check TTOrder.FlatBook.Correct.mem
#print axioms TTOrder.FlatBook.Correct.mem
#check TTOrder.FlatBook.Correct.size
#print axioms TTOrder.FlatBook.Correct.size
#check TTOrder.FlatBook.entries_correct
#print axioms TTOrder.FlatBook.entries_correct

-- TTOrder.Cost.Queue.Engine
#check TTOrder.Queue.Runs.refresh
#print axioms TTOrder.Queue.Runs.refresh
#check TTOrder.Queue.Runs.stored
#print axioms TTOrder.Queue.Runs.stored
#check TTOrder.Queue.Runs.answer
#print axioms TTOrder.Queue.Runs.answer
#check TTOrder.Queue.Runs.order
#print axioms TTOrder.Queue.Runs.order

-- TTOrder.Cost.FlatChannels.Basic
#check TTOrder.FlatChannels.keys_mem
#print axioms TTOrder.FlatChannels.keys_mem
#check TTOrder.FlatChannels.keys_size
#print axioms TTOrder.FlatChannels.keys_size
#check TTOrder.FlatChannels.tabulate
#print axioms TTOrder.FlatChannels.tabulate
#check TTOrder.FlatChannels.push_eq
#print axioms TTOrder.FlatChannels.push_eq

-- TTOrder.Cost.FlatChannels.Sweep
#check TTOrder.FlatChannels.linear
#print axioms TTOrder.FlatChannels.linear
#check TTOrder.FlatChannels.advance
#print axioms TTOrder.FlatChannels.advance
#check TTOrder.FlatChannels.captures
#print axioms TTOrder.FlatChannels.captures

-- TTOrder.Cost.FlatChannels.Extract
#check TTOrder.FlatChannels.path_length
#print axioms TTOrder.FlatChannels.path_length
#check TTOrder.FlatChannels.path_at
#print axioms TTOrder.FlatChannels.path_at
#check TTOrder.FlatChannels.layers_eq
#print axioms TTOrder.FlatChannels.layers_eq
#check TTOrder.FlatChannels.channels_eq
#print axioms TTOrder.FlatChannels.channels_eq
#check TTOrder.FlatChannels.size
#print axioms TTOrder.FlatChannels.size
#check TTOrder.FlatChannels.safe
#print axioms TTOrder.FlatChannels.safe
#check TTOrder.FlatChannels.minor_eq
#print axioms TTOrder.FlatChannels.minor_eq
#check TTOrder.FlatChannels.space_eq
#print axioms TTOrder.FlatChannels.space_eq

-- TTOrder.Cost.FlatChannels.Height
#check TTOrder.FlatChannels.bound_of_empty
#print axioms TTOrder.FlatChannels.bound_of_empty
#check TTOrder.FlatChannels.bound_of_label
#print axioms TTOrder.FlatChannels.bound_of_label
#check TTOrder.FlatChannels.bound_witness
#print axioms TTOrder.FlatChannels.bound_witness
#check TTOrder.FlatChannels.bound_channel
#print axioms TTOrder.FlatChannels.bound_channel
#check TTOrder.FlatChannels.rational_size
#print axioms TTOrder.FlatChannels.rational_size
#check TTOrder.FlatChannels.trivial_size
#print axioms TTOrder.FlatChannels.trivial_size

-- TTOrder.Cost.FlatChannels
#check TTOrder.FlatChannels.minor_map
#print axioms TTOrder.FlatChannels.minor_map
#check TTOrder.FlatChannels.coefficient_map
#print axioms TTOrder.FlatChannels.coefficient_map
#check TTOrder.FlatChannels.span_map
#print axioms TTOrder.FlatChannels.span_map
#check TTOrder.FlatChannels.space_map
#print axioms TTOrder.FlatChannels.space_map

-- TTOrder.Cost.Queue.Assemble
#check TTOrder.Queue.allowed_eq
#print axioms TTOrder.Queue.allowed_eq
#check TTOrder.Queue.Decoded.mono
#print axioms TTOrder.Queue.Decoded.mono
#check TTOrder.Queue.Local.compile
#print axioms TTOrder.Queue.Local.compile

-- TTOrder.Cost.Queue.Gate
#check TTOrder.Queue.drop_eq
#print axioms TTOrder.Queue.drop_eq
#check TTOrder.Queue.key_member
#print axioms TTOrder.Queue.key_member
#check TTOrder.Queue.halt_match
#print axioms TTOrder.Queue.halt_match
#check TTOrder.Queue.append_match
#print axioms TTOrder.Queue.append_match
#check TTOrder.Queue.branch_match
#print axioms TTOrder.Queue.branch_match
#check TTOrder.Queue.lasts_iff
#print axioms TTOrder.Queue.lasts_iff
#check TTOrder.Queue.gate_spec
#print axioms TTOrder.Queue.gate_spec

-- TTOrder.Cost.FlatGrow.Witness
#check TTOrder.FlatGrow.picks_key
#print axioms TTOrder.FlatGrow.picks_key
#check TTOrder.FlatGrow.product_key
#print axioms TTOrder.FlatGrow.product_key
#check TTOrder.FlatGrow.extensions_key
#print axioms TTOrder.FlatGrow.extensions_key
#check TTOrder.FlatGrow.rounds_fixed
#print axioms TTOrder.FlatGrow.rounds_fixed
#check TTOrder.FlatGrow.first_key
#print axioms TTOrder.FlatGrow.first_key
#check TTOrder.FlatGrow.improving_key
#print axioms TTOrder.FlatGrow.improving_key
#check TTOrder.FlatGrow.rounds_key
#print axioms TTOrder.FlatGrow.rounds_key
#check TTOrder.FlatGrow.grow_key
#print axioms TTOrder.FlatGrow.grow_key

-- TTOrder.Cost.FlatGrow
#check TTOrder.FlatGrow.all_key
#print axioms TTOrder.FlatGrow.all_key
#check TTOrder.FlatGrow.reaches_key
#print axioms TTOrder.FlatGrow.reaches_key
#check TTOrder.FlatGrow.forced_key
#print axioms TTOrder.FlatGrow.forced_key
#check TTOrder.FlatGrow.keep_key
#print axioms TTOrder.FlatGrow.keep_key
#check TTOrder.FlatGrow.part_key
#print axioms TTOrder.FlatGrow.part_key
#check TTOrder.FlatGrow.family_key
#print axioms TTOrder.FlatGrow.family_key

-- TTOrder.Cost.Queue.Strategy
#check TTOrder.Queue.Lists.length
#print axioms TTOrder.Queue.Lists.length
#check TTOrder.Queue.Resolves.local_row
#print axioms TTOrder.Queue.Resolves.local_row

-- TTOrder.Cost.Low.Shift
#check TTOrder.Low.rules
#print axioms TTOrder.Low.rules
#check TTOrder.Low.walk
#print axioms TTOrder.Low.walk
#check TTOrder.Low.reach
#print axioms TTOrder.Low.reach
#check TTOrder.Low.whole_two
#print axioms TTOrder.Low.whole_two
#check TTOrder.Low.endpoints
#print axioms TTOrder.Low.endpoints

-- TTOrder.Cost.FlatHigh.Code
#check TTOrder.FlatHigh.repeat_fixed
#print axioms TTOrder.FlatHigh.repeat_fixed

-- TTOrder.Cost.FlatHigh.Moves
#check TTOrder.FlatHigh.moves_key
#print axioms TTOrder.FlatHigh.moves_key
#check TTOrder.FlatHigh.done_key
#print axioms TTOrder.FlatHigh.done_key
#check TTOrder.FlatHigh.tick_stop
#print axioms TTOrder.FlatHigh.tick_stop
#check TTOrder.FlatHigh.tick_go
#print axioms TTOrder.FlatHigh.tick_go

-- TTOrder.Cost.FlatHigh.Trial
#check TTOrder.FlatHigh.prepend_key
#print axioms TTOrder.FlatHigh.prepend_key
#check TTOrder.FlatHigh.scan_rank
#print axioms TTOrder.FlatHigh.scan_rank
#check TTOrder.FlatHigh.through_key
#print axioms TTOrder.FlatHigh.through_key
#check TTOrder.FlatHigh.trial_key
#print axioms TTOrder.FlatHigh.trial_key
#check TTOrder.FlatHigh.attempts_key
#print axioms TTOrder.FlatHigh.attempts_key

-- TTOrder.Cost.FlatHigh
#check TTOrder.FlatHigh.phase_finish
#print axioms TTOrder.FlatHigh.phase_finish
#check TTOrder.FlatHigh.phase_fail
#print axioms TTOrder.FlatHigh.phase_fail
#check TTOrder.FlatHigh.phase_go
#print axioms TTOrder.FlatHigh.phase_go
#check TTOrder.FlatHigh.phases_key
#print axioms TTOrder.FlatHigh.phases_key
#check TTOrder.FlatHigh.solve_key
#print axioms TTOrder.FlatHigh.solve_key
#check TTOrder.FlatHigh.solve_correct
#print axioms TTOrder.FlatHigh.solve_correct

-- TTOrder.Cost.Low.Pair
#check TTOrder.Low.strip
#print axioms TTOrder.Low.strip
#check TTOrder.Low.ends
#print axioms TTOrder.Low.ends
#check TTOrder.Low.join
#print axioms TTOrder.Low.join

-- TTOrder.Cost.Low.Order
#check TTOrder.Low.Accurate.probe_eq
#print axioms TTOrder.Low.Accurate.probe_eq
#check TTOrder.Low.Accurate.two
#print axioms TTOrder.Low.Accurate.two
#check TTOrder.Low.Accurate.pair_spec
#print axioms TTOrder.Low.Accurate.pair_spec
#check TTOrder.Low.Accurate.pair_sound
#print axioms TTOrder.Low.Accurate.pair_sound
#check TTOrder.Low.Accurate.nonempty
#print axioms TTOrder.Low.Accurate.nonempty
#check TTOrder.Low.Accurate.three
#print axioms TTOrder.Low.Accurate.three

-- TTOrder.Cost.FlatAlgebra.Basic
#check TTOrder.FlatAlgebra.flatten_injective
#print axioms TTOrder.FlatAlgebra.flatten_injective
#check TTOrder.FlatAlgebra.row_eq
#print axioms TTOrder.FlatAlgebra.row_eq
#check TTOrder.FlatAlgebra.dimension_eq
#print axioms TTOrder.FlatAlgebra.dimension_eq
#check TTOrder.FlatAlgebra.dimension_le
#print axioms TTOrder.FlatAlgebra.dimension_le
#check TTOrder.FlatAlgebra.dimension_map
#print axioms TTOrder.FlatAlgebra.dimension_map
#check TTOrder.FlatAlgebra.first_spec
#print axioms TTOrder.FlatAlgebra.first_spec
#check TTOrder.FlatAlgebra.prune_spec
#print axioms TTOrder.FlatAlgebra.prune_spec
#check TTOrder.FlatAlgebra.prune_map
#print axioms TTOrder.FlatAlgebra.prune_map

-- TTOrder.Cost.FlatAlgebra.Powers
#check TTOrder.FlatAlgebra.dimension_get
#print axioms TTOrder.FlatAlgebra.dimension_get
#check TTOrder.FlatAlgebra.prune_length
#print axioms TTOrder.FlatAlgebra.prune_length
#check TTOrder.FlatAlgebra.prune_independent
#print axioms TTOrder.FlatAlgebra.prune_independent
#check TTOrder.FlatAlgebra.basis_independent
#print axioms TTOrder.FlatAlgebra.basis_independent
#check TTOrder.FlatAlgebra.basis_size
#print axioms TTOrder.FlatAlgebra.basis_size
#check TTOrder.FlatAlgebra.products_le
#print axioms TTOrder.FlatAlgebra.products_le
#check TTOrder.FlatAlgebra.powers_eq
#print axioms TTOrder.FlatAlgebra.powers_eq
#check TTOrder.FlatAlgebra.basis_eq
#print axioms TTOrder.FlatAlgebra.basis_eq
#check TTOrder.FlatAlgebra.basis_length
#print axioms TTOrder.FlatAlgebra.basis_length
#check TTOrder.FlatAlgebra.products_map
#print axioms TTOrder.FlatAlgebra.products_map
#check TTOrder.FlatAlgebra.powers_map
#print axioms TTOrder.FlatAlgebra.powers_map
#check TTOrder.FlatAlgebra.basis_natural
#print axioms TTOrder.FlatAlgebra.basis_natural
#check TTOrder.FlatAlgebra.basis_map
#print axioms TTOrder.FlatAlgebra.basis_map
#check TTOrder.FlatAlgebra.independent_map
#print axioms TTOrder.FlatAlgebra.independent_map

-- TTOrder.Cost.FlatAlgebra
#check TTOrder.FlatAlgebra.contains_iff
#print axioms TTOrder.FlatAlgebra.contains_iff
#check TTOrder.FlatAlgebra.contains_map
#print axioms TTOrder.FlatAlgebra.contains_map
#check TTOrder.FlatAlgebra.central_map
#print axioms TTOrder.FlatAlgebra.central_map
#check TTOrder.FlatAlgebra.blocks
#print axioms TTOrder.FlatAlgebra.blocks
#check TTOrder.FlatAlgebra.blocks_dimension
#print axioms TTOrder.FlatAlgebra.blocks_dimension
#check TTOrder.FlatAlgebra.blocks_contains
#print axioms TTOrder.FlatAlgebra.blocks_contains
#check TTOrder.FlatAlgebra.inspect_exact
#print axioms TTOrder.FlatAlgebra.inspect_exact

-- TTOrder.Cost.FlatSelect.Basic
#check TTOrder.FlatSelect.slots_eq
#print axioms TTOrder.FlatSelect.slots_eq
#check TTOrder.FlatSelect.slots_map
#print axioms TTOrder.FlatSelect.slots_map
#check TTOrder.FlatSelect.winners_eq
#print axioms TTOrder.FlatSelect.winners_eq
#check TTOrder.FlatSelect.argmin_map
#print axioms TTOrder.FlatSelect.argmin_map

-- TTOrder.Cost.FlatSelect.Inspect
#check TTOrder.FlatSelect.algebra_eq
#print axioms TTOrder.FlatSelect.algebra_eq
#check TTOrder.FlatSelect.dim_eq
#print axioms TTOrder.FlatSelect.dim_eq
#check TTOrder.FlatSelect.covered_eq
#print axioms TTOrder.FlatSelect.covered_eq
#check TTOrder.FlatSelect.enough_eq
#print axioms TTOrder.FlatSelect.enough_eq
#check TTOrder.FlatSelect.options_eq
#print axioms TTOrder.FlatSelect.options_eq
#check TTOrder.FlatSelect.best_eq
#print axioms TTOrder.FlatSelect.best_eq
#check TTOrder.FlatSelect.run_eq
#print axioms TTOrder.FlatSelect.run_eq
#check TTOrder.FlatSelect.pool_map
#print axioms TTOrder.FlatSelect.pool_map
#check TTOrder.FlatSelect.algebra_map
#print axioms TTOrder.FlatSelect.algebra_map
#check TTOrder.FlatSelect.covered_map
#print axioms TTOrder.FlatSelect.covered_map
#check TTOrder.FlatSelect.dim_map
#print axioms TTOrder.FlatSelect.dim_map
#check TTOrder.FlatSelect.options_map
#print axioms TTOrder.FlatSelect.options_map
#check TTOrder.FlatSelect.best_map
#print axioms TTOrder.FlatSelect.best_map
#check TTOrder.FlatSelect.run_map
#print axioms TTOrder.FlatSelect.run_map

-- TTOrder.Cost.FlatSelect
#check TTOrder.FlatSelect.basis_spec
#print axioms TTOrder.FlatSelect.basis_spec
#check TTOrder.FlatSelect.uniform_list
#print axioms TTOrder.FlatSelect.uniform_list
#check TTOrder.FlatSelect.unkey
#print axioms TTOrder.FlatSelect.unkey
#check TTOrder.FlatSelect.uniform
#print axioms TTOrder.FlatSelect.uniform

-- TTOrder.Cost.Queue.Rating
#check TTOrder.Queue.Lists.mem_key
#print axioms TTOrder.Queue.Lists.mem_key
#check TTOrder.Queue.Lists.decode
#print axioms TTOrder.Queue.Lists.decode
#check TTOrder.Queue.Rated.cmp
#print axioms TTOrder.Queue.Rated.cmp
#check TTOrder.Queue.Rated.score_eq
#print axioms TTOrder.Queue.Rated.score_eq
#check TTOrder.Queue.Lists.maximizer
#print axioms TTOrder.Queue.Lists.maximizer

-- TTOrder.Cost.Queue.Restore
#check TTOrder.Queue.patch_map
#print axioms TTOrder.Queue.patch_map
#check TTOrder.Queue.Rated.short
#print axioms TTOrder.Queue.Rated.short
#check TTOrder.Queue.Rated.instruction
#print axioms TTOrder.Queue.Rated.instruction

-- TTOrder.Cost.Queue.Slots
#check TTOrder.Queue.SlotOk.into
#print axioms TTOrder.Queue.SlotOk.into
#check TTOrder.Queue.SlotOk.dual
#print axioms TTOrder.Queue.SlotOk.dual
#check TTOrder.Queue.slot_search
#print axioms TTOrder.Queue.slot_search
#check TTOrder.Queue.slot_read
#print axioms TTOrder.Queue.slot_read

-- TTOrder.Cost.Queue.Rows
#check TTOrder.Queue.pool_length
#print axioms TTOrder.Queue.pool_length
#check TTOrder.Queue.rated_three
#print axioms TTOrder.Queue.rated_three
#check TTOrder.Queue.rated_two
#print axioms TTOrder.Queue.rated_two

-- TTOrder.Cost.Queue.Budget
#check TTOrder.Queue.flat_bound
#print axioms TTOrder.Queue.flat_bound
#check TTOrder.Queue.fill_bound
#print axioms TTOrder.Queue.fill_bound
#check TTOrder.Queue.Rated.proposals
#print axioms TTOrder.Queue.Rated.proposals

-- TTOrder.Cost.FlatAux.Layer
#check TTOrder.FlatAux.layer_eq
#print axioms TTOrder.FlatAux.layer_eq
#check TTOrder.FlatAux.ends_eq
#print axioms TTOrder.FlatAux.ends_eq
#check TTOrder.FlatAux.close_eq
#print axioms TTOrder.FlatAux.close_eq
#check TTOrder.FlatAux.finish_eq
#print axioms TTOrder.FlatAux.finish_eq
#check TTOrder.FlatAux.tail_eq
#print axioms TTOrder.FlatAux.tail_eq
#check TTOrder.FlatAux.build_eq
#print axioms TTOrder.FlatAux.build_eq

-- TTOrder.Cost.FlatAux.Transfer
#check TTOrder.FlatAux.wts_map
#print axioms TTOrder.FlatAux.wts_map
#check TTOrder.FlatAux.cov_map
#print axioms TTOrder.FlatAux.cov_map
#check TTOrder.FlatAux.value_eq
#print axioms TTOrder.FlatAux.value_eq

-- TTOrder.Cost.FlatAux.Index
#check TTOrder.FlatAux.ground
#print axioms TTOrder.FlatAux.ground
#check TTOrder.FlatAux.index_name
#print axioms TTOrder.FlatAux.index_name
#check TTOrder.FlatAux.goal_eq
#print axioms TTOrder.FlatAux.goal_eq
#check TTOrder.FlatAux.start_eq
#print axioms TTOrder.FlatAux.start_eq
#check TTOrder.FlatAux.tiles
#print axioms TTOrder.FlatAux.tiles

-- TTOrder.Cost.FlatAux.Rank
#check TTOrder.FlatAux.size_pos
#print axioms TTOrder.FlatAux.size_pos
#check TTOrder.FlatAux.bounds
#print axioms TTOrder.FlatAux.bounds
#check TTOrder.FlatAux.passes_iff
#print axioms TTOrder.FlatAux.passes_iff
#check TTOrder.FlatAux.capped_eq
#print axioms TTOrder.FlatAux.capped_eq

-- TTOrder.Cost.FlatAux
#check TTOrder.FlatAux.decode_correct
#print axioms TTOrder.FlatAux.decode_correct
#check TTOrder.FlatAux.correct_for
#print axioms TTOrder.FlatAux.correct_for
#check TTOrder.FlatAux.solve_correct
#print axioms TTOrder.FlatAux.solve_correct

-- TTOrder.Cost.FlatFactor.Basic
#check TTOrder.FlatFactor.cell_eq
#print axioms TTOrder.FlatFactor.cell_eq
#check TTOrder.FlatFactor.fixed
#print axioms TTOrder.FlatFactor.fixed
#check TTOrder.FlatFactor.free
#print axioms TTOrder.FlatFactor.free
#check TTOrder.FlatFactor.track_eq
#print axioms TTOrder.FlatFactor.track_eq
#check TTOrder.FlatFactor.marked_eq
#print axioms TTOrder.FlatFactor.marked_eq

-- TTOrder.Cost.FlatFactor.Height
#check TTOrder.FlatFactor.short_closed
#print axioms TTOrder.FlatFactor.short_closed
#check TTOrder.FlatFactor.short_word
#print axioms TTOrder.FlatFactor.short_word
#check TTOrder.FlatFactor.closed_trivial
#print axioms TTOrder.FlatFactor.closed_trivial
#check TTOrder.FlatFactor.Safe.tail
#print axioms TTOrder.FlatFactor.Safe.tail

-- TTOrder.Cost.FlatFactor.Sweep
#check TTOrder.FlatFactor.Positive.cons
#print axioms TTOrder.FlatFactor.Positive.cons
#check TTOrder.FlatFactor.Result.train
#print axioms TTOrder.FlatFactor.Result.train
#check TTOrder.FlatFactor.advance
#print axioms TTOrder.FlatFactor.advance
#check TTOrder.FlatFactor.sweep_spec
#print axioms TTOrder.FlatFactor.sweep_spec

-- TTOrder.Cost.FlatFactor.Decode
#check TTOrder.FlatFactor.point_spec
#print axioms TTOrder.FlatFactor.point_spec
#check TTOrder.FlatFactor.names_mem
#print axioms TTOrder.FlatFactor.names_mem
#check TTOrder.FlatFactor.decode_aux
#print axioms TTOrder.FlatFactor.decode_aux
#check TTOrder.FlatFactor.decode_factor
#print axioms TTOrder.FlatFactor.decode_factor
#check TTOrder.FlatFactor.run_spec
#print axioms TTOrder.FlatFactor.run_spec

-- TTOrder.Cost.FlatFactor
#check TTOrder.FlatFactor.connected_reindex
#print axioms TTOrder.FlatFactor.connected_reindex
#check TTOrder.FlatFactor.restore_eq
#print axioms TTOrder.FlatFactor.restore_eq
#check TTOrder.FlatFactor.Reencoded.connected
#print axioms TTOrder.FlatFactor.Reencoded.connected

-- TTOrder.Cost.FlatRealize.Basic
#check TTOrder.FlatRealize.read_apply
#print axioms TTOrder.FlatRealize.read_apply
#check TTOrder.FlatRealize.exists_chart
#print axioms TTOrder.FlatRealize.exists_chart
#check TTOrder.FlatRealize.basis_of_list
#print axioms TTOrder.FlatRealize.basis_of_list
#check TTOrder.FlatRealize.table_map
#print axioms TTOrder.FlatRealize.table_map
#check TTOrder.FlatRealize.inverse_map
#print axioms TTOrder.FlatRealize.inverse_map
#check TTOrder.FlatRealize.read_map
#print axioms TTOrder.FlatRealize.read_map
#check TTOrder.FlatRealize.read_basis
#print axioms TTOrder.FlatRealize.read_basis

-- TTOrder.Cost.FlatRealize.Action
#check TTOrder.FlatRealize.action_eq
#print axioms TTOrder.FlatRealize.action_eq
#check TTOrder.FlatRealize.scalar_eq
#print axioms TTOrder.FlatRealize.scalar_eq
#check TTOrder.FlatRealize.plus_eq
#print axioms TTOrder.FlatRealize.plus_eq
#check TTOrder.FlatRealize.action_map
#print axioms TTOrder.FlatRealize.action_map
#check TTOrder.FlatRealize.scalar_map
#print axioms TTOrder.FlatRealize.scalar_map
#check TTOrder.FlatRealize.plus_map
#print axioms TTOrder.FlatRealize.plus_map

-- TTOrder.Cost.FlatRealize.Output
#check TTOrder.FlatRealize.encode_eq
#print axioms TTOrder.FlatRealize.encode_eq
#check TTOrder.FlatRealize.encode_map
#print axioms TTOrder.FlatRealize.encode_map
#check TTOrder.FlatRealize.choose_eq
#print axioms TTOrder.FlatRealize.choose_eq
#check TTOrder.FlatRealize.choose_basis
#print axioms TTOrder.FlatRealize.choose_basis

-- TTOrder.Cost.FlatRealize
#check TTOrder.FlatRealize.regular3_spec
#print axioms TTOrder.FlatRealize.regular3_spec
#check TTOrder.FlatRealize.plus2_spec
#print axioms TTOrder.FlatRealize.plus2_spec

-- TTOrder.Cost.FlatChars.Records
#check TTOrder.FlatChars.closed_id
#print axioms TTOrder.FlatChars.closed_id
#check TTOrder.FlatChars.map_delta
#print axioms TTOrder.FlatChars.map_delta
#check TTOrder.FlatChars.map_coord
#print axioms TTOrder.FlatChars.map_coord
#check TTOrder.FlatChars.map_poly
#print axioms TTOrder.FlatChars.map_poly
#check TTOrder.FlatChars.map_value
#print axioms TTOrder.FlatChars.map_value
#check TTOrder.FlatChars.map_root
#print axioms TTOrder.FlatChars.map_root
#check TTOrder.FlatChars.eval_perm
#print axioms TTOrder.FlatChars.eval_perm
#check TTOrder.FlatChars.records_perm
#print axioms TTOrder.FlatChars.records_perm

-- TTOrder.Cost.FlatChars.Coeffs
#check TTOrder.FlatChars.coeffs_eq
#print axioms TTOrder.FlatChars.coeffs_eq
#check TTOrder.FlatChars.coeffs_perm
#print axioms TTOrder.FlatChars.coeffs_perm

-- TTOrder.Cost.FlatChars.Perm
#check TTOrder.FlatChars.perm_map
#print axioms TTOrder.FlatChars.perm_map

-- TTOrder.Cost.FlatChars.Polynomial
#check TTOrder.FlatChars.algebraic
#print axioms TTOrder.FlatChars.algebraic

-- TTOrder.Cost.FlatChars
#check TTOrder.FlatChars.closed_ratFunc
#print axioms TTOrder.FlatChars.closed_ratFunc
