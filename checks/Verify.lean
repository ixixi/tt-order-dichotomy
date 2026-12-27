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

-- TTOrder.ClockBudget
#check TTOrder.sectorCost_le_five
#print axioms TTOrder.sectorCost_le_five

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
