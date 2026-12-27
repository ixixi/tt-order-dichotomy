module

import TTOrderMachine

/-! Public theorems in the machine development. -/

-- TTOrderMachine.Records
#check TTOrder.ThreePartitionCompat.representable_iff
#print axioms TTOrder.ThreePartitionCompat.representable_iff
#check TTOrder.ThreePartitionCompat.valid_iff
#print axioms TTOrder.ThreePartitionCompat.valid_iff
#check TTOrder.ThreePartitionCompat.packing_iff
#print axioms TTOrder.ThreePartitionCompat.packing_iff
#check TTOrder.ThreePartitionCompat.mem_iff
#print axioms TTOrder.ThreePartitionCompat.mem_iff
#check TTOrder.ThreePartitionCompat.unary_iff
#print axioms TTOrder.ThreePartitionCompat.unary_iff
#check TTOrder.ThreePartitionCompat.record_iff
#print axioms TTOrder.ThreePartitionCompat.record_iff
#check TTOrder.ThreePartitionCompat.count_matters
#print axioms TTOrder.ThreePartitionCompat.count_matters
#check TTOrder.ThreePartitionCompat.frontier_encoding
#print axioms TTOrder.ThreePartitionCompat.frontier_encoding
#check TTOrder.ThreePartitionCompat.frontier_length
#print axioms TTOrder.ThreePartitionCompat.frontier_length
#check TTOrder.ThreePartitionCompat.length_lt
#print axioms TTOrder.ThreePartitionCompat.length_lt

-- TTOrderMachine.Unary
#check TTOrder.ThreePartitionCompat.fields_eq
#print axioms TTOrder.ThreePartitionCompat.fields_eq
#check TTOrder.ThreePartitionCompat.fields_time
#print axioms TTOrder.ThreePartitionCompat.fields_time
#check TTOrder.ThreePartitionCompat.expand_fields
#print axioms TTOrder.ThreePartitionCompat.expand_fields
#check TTOrder.ThreePartitionCompat.expand_time
#print axioms TTOrder.ThreePartitionCompat.expand_time
#check TTOrder.ThreePartitionCompat.read_fields
#print axioms TTOrder.ThreePartitionCompat.read_fields
#check TTOrder.ThreePartitionCompat.read_time
#print axioms TTOrder.ThreePartitionCompat.read_time
#check TTOrder.ThreePartitionCompat.send_time
#print axioms TTOrder.ThreePartitionCompat.send_time
#check TTOrder.ThreePartitionCompat.send_iff
#print axioms TTOrder.ThreePartitionCompat.send_iff
#check TTOrder.ThreePartitionCompat.receive_time
#print axioms TTOrder.ThreePartitionCompat.receive_time
#check TTOrder.ThreePartitionCompat.receive_iff
#print axioms TTOrder.ThreePartitionCompat.receive_iff
#check TTOrder.ThreePartitionCompat.unary_npComplete
#print axioms TTOrder.ThreePartitionCompat.unary_npComplete

-- TTOrderMachine.Header
#check TTOrder.ThreePartitionCompat.frame_time
#print axioms TTOrder.ThreePartitionCompat.frame_time
#check TTOrder.ThreePartitionCompat.natCode_time
#print axioms TTOrder.ThreePartitionCompat.natCode_time
#check TTOrder.ThreePartitionCompat.header_time
#print axioms TTOrder.ThreePartitionCompat.header_time

-- TTOrderMachine.Pack
#check TTOrder.Fixed.pack_time
#print axioms TTOrder.Fixed.pack_time
#check TTOrder.Fixed.length_le_pack
#print axioms TTOrder.Fixed.length_le_pack

-- TTOrderMachine.Length
#check TTOrder.Fixed.list_length_bound
#print axioms TTOrder.Fixed.list_length_bound
#check TTOrder.Fixed.witness_length
#print axioms TTOrder.Fixed.witness_length

-- TTOrderMachine.Verify
#check TTOrder.Fixed.lookup_eq
#print axioms TTOrder.Fixed.lookup_eq
#check TTOrder.Fixed.lookup_time
#print axioms TTOrder.Fixed.lookup_time
#check TTOrder.Fixed.test_time
#print axioms TTOrder.Fixed.test_time
#check TTOrder.Fixed.mark_time
#print axioms TTOrder.Fixed.mark_time
#check TTOrder.Fixed.valid_time
#print axioms TTOrder.Fixed.valid_time
#check TTOrder.Fixed.eligible_time
#print axioms TTOrder.Fixed.eligible_time

-- TTOrderMachine.Normalize
#check TTOrder.ThreePartitionCompat.good_iff
#print axioms TTOrder.ThreePartitionCompat.good_iff
#check TTOrder.ThreePartitionCompat.good_time
#print axioms TTOrder.ThreePartitionCompat.good_time
#check TTOrder.ThreePartitionCompat.normalize_time
#print axioms TTOrder.ThreePartitionCompat.normalize_time
#check TTOrder.ThreePartitionCompat.receive_encode
#print axioms TTOrder.ThreePartitionCompat.receive_encode
#check TTOrder.ThreePartitionCompat.receive_valid
#print axioms TTOrder.ThreePartitionCompat.receive_valid
#check TTOrder.ThreePartitionCompat.normalize_eq
#print axioms TTOrder.ThreePartitionCompat.normalize_eq

-- TTOrderMachine.Tokens
#check TTOrder.ThreePartitionCompat.itemStep_time
#print axioms TTOrder.ThreePartitionCompat.itemStep_time
#check TTOrder.ThreePartitionCompat.clockStep_time
#print axioms TTOrder.ThreePartitionCompat.clockStep_time
#check TTOrder.ThreePartitionCompat.itemBits_time
#print axioms TTOrder.ThreePartitionCompat.itemBits_time
#check TTOrder.ThreePartitionCompat.clockBits_time
#print axioms TTOrder.ThreePartitionCompat.clockBits_time
#check TTOrder.ThreePartitionCompat.bodyBits_time
#print axioms TTOrder.ThreePartitionCompat.bodyBits_time
#check TTOrder.ThreePartitionCompat.itemBits_eq
#print axioms TTOrder.ThreePartitionCompat.itemBits_eq
#check TTOrder.ThreePartitionCompat.clockBits_eq
#print axioms TTOrder.ThreePartitionCompat.clockBits_eq
#check TTOrder.ThreePartitionCompat.bodyBits_asFrontier
#print axioms TTOrder.ThreePartitionCompat.bodyBits_asFrontier

-- TTOrderMachine.Hard
#check TTOrder.ThreePartitionCompat.printTrain_time
#print axioms TTOrder.ThreePartitionCompat.printTrain_time
#check TTOrder.ThreePartitionCompat.printTrain_eq
#print axioms TTOrder.ThreePartitionCompat.printTrain_eq
#check TTOrder.hardMap_time
#print axioms TTOrder.hardMap_time
#check TTOrder.hardMap_eq
#print axioms TTOrder.hardMap_eq
#check TTOrder.hardMap_iff
#print axioms TTOrder.hardMap_iff
#check TTOrder.fixed_width_reduction
#print axioms TTOrder.fixed_width_reduction
#check TTOrder.hard_of_three_partition
#print axioms TTOrder.hard_of_three_partition

-- TTOrderMachine.Restricted
#check TTOrder.decoded_hardMap
#print axioms TTOrder.decoded_hardMap
#check TTOrder.hardMap_restricted_iff
#print axioms TTOrder.hardMap_restricted_iff
#check TTOrder.restricted_hard
#print axioms TTOrder.restricted_hard

-- TTOrderMachine.Checked
#check TTOrder.Fixed.check_time
#print axioms TTOrder.Fixed.check_time
#check TTOrder.Fixed.pack_iff
#print axioms TTOrder.Fixed.pack_iff
#check TTOrder.Fixed.sound
#print axioms TTOrder.Fixed.sound
#check TTOrder.Fixed.length_of_check
#print axioms TTOrder.Fixed.length_of_check

-- TTOrderMachine.Complete
#check TTOrder.restricted_mem_NP
#print axioms TTOrder.restricted_mem_NP
#check TTOrder.restricted_npComplete
#print axioms TTOrder.restricted_npComplete
#check TTOrder.saving_one_state
#print axioms TTOrder.saving_one_state

-- TTOrderMachine.Flat
#check TTOrder.Flat.sane_time
#print axioms TTOrder.Flat.sane_time
#check TTOrder.Flat.legal_time
#print axioms TTOrder.Flat.legal_time
#check TTOrder.Flat.write_time
#print axioms TTOrder.Flat.write_time
#check TTOrder.Flat.length_bound
#print axioms TTOrder.Flat.length_bound
#check TTOrder.Flat.finite_write_time
#print axioms TTOrder.Flat.finite_write_time
#check TTOrder.Flat.finite_length_bound
#print axioms TTOrder.Flat.finite_length_bound

-- TTOrderMachine.Flat.Rational
#check TTOrder.Flat.binary_natCode_time
#print axioms TTOrder.Flat.binary_natCode_time
#check TTOrder.Flat.rational_put_time
#print axioms TTOrder.Flat.rational_put_time
#check TTOrder.Flat.rational_write_time
#print axioms TTOrder.Flat.rational_write_time
#check TTOrder.Flat.encRat_le_word
#print axioms TTOrder.Flat.encRat_le_word
#check TTOrder.Flat.word_le_twice_encRat_add_one
#print axioms TTOrder.Flat.word_le_twice_encRat_add_one
#check TTOrder.Flat.rational_length_bound
#print axioms TTOrder.Flat.rational_length_bound

-- TTOrderMachine.LocalTime.Basic
#check TTOrder.Local.rational_operations
#print axioms TTOrder.Local.rational_operations
#check TTOrder.Local.finite_operations
#print axioms TTOrder.Local.finite_operations

-- TTOrderMachine.LocalTime.Read
#check TTOrder.Local.tuples_time
#print axioms TTOrder.Local.tuples_time
#check TTOrder.Local.fetch_time
#print axioms TTOrder.Local.fetch_time
#check TTOrder.Local.row_time
#print axioms TTOrder.Local.row_time
#check TTOrder.Local.coeff_time
#print axioms TTOrder.Local.coeff_time
#check TTOrder.Local.coreAt_time
#print axioms TTOrder.Local.coreAt_time

-- TTOrderMachine.LocalTime.Values
#check TTOrder.Local.product_time
#print axioms TTOrder.Local.product_time
#check TTOrder.Local.lhs_time
#print axioms TTOrder.Local.lhs_time
#check TTOrder.Local.rhs_time
#print axioms TTOrder.Local.rhs_time
#check TTOrder.Local.signed_time
#print axioms TTOrder.Local.signed_time

-- TTOrderMachine.LocalTime.Transition
#check TTOrder.Local.initial_time
#print axioms TTOrder.Local.initial_time
#check TTOrder.Local.terminal_time
#print axioms TTOrder.Local.terminal_time
#check TTOrder.Local.transition_time
#print axioms TTOrder.Local.transition_time

-- TTOrderMachine.LocalTime
#check TTOrder.Local.sweep_time
#print axioms TTOrder.Local.sweep_time
#check TTOrder.Local.check_time
#print axioms TTOrder.Local.check_time
#check TTOrder.Local.finite_check_time
#print axioms TTOrder.Local.finite_check_time
#check TTOrder.Local.rational_check_time
#print axioms TTOrder.Local.rational_check_time

-- TTOrderMachine.LocalLength
#check TTOrder.Local.Length.frame_bound
#print axioms TTOrder.Local.Length.frame_bound
#check TTOrder.Local.Length.certificate_bound
#print axioms TTOrder.Local.Length.certificate_bound
#check TTOrder.Local.finite_length
#print axioms TTOrder.Local.finite_length
#check TTOrder.Local.rational_length
#print axioms TTOrder.Local.rational_length

-- TTOrderMachine.General
#check TTOrder.rational_mem_NP
#print axioms TTOrder.rational_mem_NP
#check TTOrder.rational_npComplete
#print axioms TTOrder.rational_npComplete
#check TTOrder.finite_mem_NP
#print axioms TTOrder.finite_mem_NP
#check TTOrder.finite_npComplete
#print axioms TTOrder.finite_npComplete

-- TTOrderMachine.Parsing.Word
#check TTOrder.Parsing.Letter.after_words
#print axioms TTOrder.Parsing.Letter.after_words
#check TTOrder.Parsing.Letter.many_words
#print axioms TTOrder.Parsing.Letter.many_words
#check TTOrder.Parsing.Fast.skip
#print axioms TTOrder.Parsing.Fast.skip
#check TTOrder.Parsing.Fast.many
#print axioms TTOrder.Parsing.Fast.many
#check TTOrder.Parsing.natural_fast
#print axioms TTOrder.Parsing.natural_fast

-- TTOrderMachine.Parsing.Header
#check TTOrder.Parsing.split_time
#print axioms TTOrder.Parsing.split_time
#check TTOrder.Parsing.split_words
#print axioms TTOrder.Parsing.split_words
#check TTOrder.Parsing.link_shapes
#print axioms TTOrder.Parsing.link_shapes
#check TTOrder.Parsing.split_write
#print axioms TTOrder.Parsing.split_write

-- TTOrderMachine.Parsing.Body
#check TTOrder.Parsing.slots_time
#print axioms TTOrder.Parsing.slots_time
#check TTOrder.Parsing.total_time
#print axioms TTOrder.Parsing.total_time
#check TTOrder.Parsing.body_cons
#print axioms TTOrder.Parsing.body_cons
#check TTOrder.Parsing.body_write
#print axioms TTOrder.Parsing.body_write
#check TTOrder.Parsing.readBlock_time
#print axioms TTOrder.Parsing.readBlock_time
#check TTOrder.Parsing.body_time
#print axioms TTOrder.Parsing.body_time

-- TTOrderMachine.Parsing.Scalar
#check TTOrder.Parsing.ratPair_word
#print axioms TTOrder.Parsing.ratPair_word
#check TTOrder.Parsing.rational_fast
#print axioms TTOrder.Parsing.rational_fast
#check TTOrder.Parsing.search_word
#print axioms TTOrder.Parsing.search_word
#check TTOrder.Parsing.search_time
#print axioms TTOrder.Parsing.search_time
#check TTOrder.Parsing.finite_fast
#print axioms TTOrder.Parsing.finite_fast

-- TTOrderMachine.Parsing
#check TTOrder.Parsing.candidate_write
#print axioms TTOrder.Parsing.candidate_write
#check TTOrder.Parsing.parse_iff
#print axioms TTOrder.Parsing.parse_iff
#check TTOrder.Parsing.parse_eq_decode
#print axioms TTOrder.Parsing.parse_eq_decode
#check TTOrder.Parsing.valid_iff
#print axioms TTOrder.Parsing.valid_iff
#check TTOrder.Parsing.candidate_time
#print axioms TTOrder.Parsing.candidate_time
#check TTOrder.Parsing.valid_time
#print axioms TTOrder.Parsing.valid_time
#check TTOrder.Parsing.parse_time
#print axioms TTOrder.Parsing.parse_time
#check TTOrder.Parsing.finite_parse_time
#print axioms TTOrder.Parsing.finite_parse_time
#check TTOrder.Parsing.rational_parse_time
#print axioms TTOrder.Parsing.rational_parse_time

-- TTOrderMachine.Basis.Projection
#check TTOrder.RawBasis.row_image
#print axioms TTOrder.RawBasis.row_image
#check TTOrder.RawBasis.rank_span
#print axioms TTOrder.RawBasis.rank_span
#check TTOrder.RawBasis.rank_drop
#print axioms TTOrder.RawBasis.rank_drop
#check TTOrder.RawBasis.rank_map
#print axioms TTOrder.RawBasis.rank_map

-- TTOrderMachine.Basis.Scan
#check TTOrder.RawBasis.vec_resize
#print axioms TTOrder.RawBasis.vec_resize
#check TTOrder.RawBasis.rank_resize
#print axioms TTOrder.RawBasis.rank_resize
#check TTOrder.RawBasis.cancel_length
#print axioms TTOrder.RawBasis.cancel_length
#check TTOrder.RawBasis.cancel_get
#print axioms TTOrder.RawBasis.cancel_get
#check TTOrder.RawBasis.vec_cancel
#print axioms TTOrder.RawBasis.vec_cancel
#check TTOrder.RawBasis.pivot_mem
#print axioms TTOrder.RawBasis.pivot_mem
#check TTOrder.RawBasis.pivot_none
#print axioms TTOrder.RawBasis.pivot_none
#check TTOrder.RawBasis.rank_scan
#print axioms TTOrder.RawBasis.rank_scan

-- TTOrderMachine.Basis.Finite
#check TTOrder.RawBasis.pivotStep_growth
#print axioms TTOrder.RawBasis.pivotStep_growth
#check TTOrder.RawBasis.pivotStep_time
#print axioms TTOrder.RawBasis.pivotStep_time
#check TTOrder.RawBasis.finite_rank_time
#print axioms TTOrder.RawBasis.finite_rank_time

-- TTOrderMachine.Basis.Rational
#check TTOrder.RawBasis.rational_rank_time
#print axioms TTOrder.RawBasis.rational_rank_time

-- TTOrderMachine.RowSelect
#check TTOrder.RawBasis.select_time
#print axioms TTOrder.RawBasis.select_time

-- TTOrderMachine.ScanTime.Guard
#check TTOrder.RawBasis.clip_eq
#print axioms TTOrder.RawBasis.clip_eq
#check TTOrder.RawBasis.finite_clip
#print axioms TTOrder.RawBasis.finite_clip
#check TTOrder.RawBasis.rational_clip
#print axioms TTOrder.RawBasis.rational_clip
#check TTOrder.RawBasis.clip_bound
#print axioms TTOrder.RawBasis.clip_bound
#check TTOrder.RawBasis.maxRank_time
#print axioms TTOrder.RawBasis.maxRank_time
#check TTOrder.RawBasis.bits_time
#print axioms TTOrder.RawBasis.bits_time
#check TTOrder.RawBasis.budget_time
#print axioms TTOrder.RawBasis.budget_time
#check TTOrder.RawBasis.clip_time
#print axioms TTOrder.RawBasis.clip_time

-- TTOrderMachine.ScanTime.Push
#check TTOrder.RawBasis.keys_time
#print axioms TTOrder.RawBasis.keys_time
#check TTOrder.RawBasis.locate_time
#print axioms TTOrder.RawBasis.locate_time
#check TTOrder.RawBasis.read_time
#print axioms TTOrder.RawBasis.read_time
#check TTOrder.RawBasis.advance_time
#print axioms TTOrder.RawBasis.advance_time
#check TTOrder.RawBasis.push_time
#print axioms TTOrder.RawBasis.push_time
#check TTOrder.RawBasis.extend_time
#print axioms TTOrder.RawBasis.extend_time
#check TTOrder.RawBasis.step_time
#print axioms TTOrder.RawBasis.step_time

-- TTOrderMachine.ScanTime
#check TTOrder.RawBasis.tiles_time
#print axioms TTOrder.RawBasis.tiles_time
#check TTOrder.RawBasis.scan_time
#print axioms TTOrder.RawBasis.scan_time
#check TTOrder.RawBasis.signSum_time
#print axioms TTOrder.RawBasis.signSum_time
#check TTOrder.RawBasis.passes_time
#print axioms TTOrder.RawBasis.passes_time
#check TTOrder.RawBasis.finite_passes_time
#print axioms TTOrder.RawBasis.finite_passes_time
#check TTOrder.RawBasis.rational_passes_time
#print axioms TTOrder.RawBasis.rational_passes_time

-- TTOrderMachine.TestOrder
#check TTOrder.RawBasis.Test.time
#print axioms TTOrder.RawBasis.Test.time
#check TTOrder.RawBasis.Test.matches
#print axioms TTOrder.RawBasis.Test.matches
#check TTOrder.RawBasis.decoded
#print axioms TTOrder.RawBasis.decoded
#check TTOrder.RawBasis.Test.given_mem
#print axioms TTOrder.RawBasis.Test.given_mem
#check TTOrder.RawBasis.Test.one_mem
#print axioms TTOrder.RawBasis.Test.one_mem
#check TTOrder.RawBasis.rational_given_mem_P
#print axioms TTOrder.RawBasis.rational_given_mem_P
#check TTOrder.RawBasis.finite_given_mem_P
#print axioms TTOrder.RawBasis.finite_given_mem_P
#check TTOrder.RawBasis.rational_one_mem_P
#print axioms TTOrder.RawBasis.rational_one_mem_P
#check TTOrder.RawBasis.finite_one_mem_P
#print axioms TTOrder.RawBasis.finite_one_mem_P

-- TTOrderMachine.FlatPoint.Time
#check TTOrder.FlatPoint.clip_eq
#print axioms TTOrder.FlatPoint.clip_eq
#check TTOrder.FlatPoint.clip_bound
#print axioms TTOrder.FlatPoint.clip_bound
#check TTOrder.FlatPoint.budget_time
#print axioms TTOrder.FlatPoint.budget_time
#check TTOrder.FlatPoint.clip_time
#print axioms TTOrder.FlatPoint.clip_time
#check TTOrder.FlatPoint.cell_time
#print axioms TTOrder.FlatPoint.cell_time
#check TTOrder.FlatPoint.act_time
#print axioms TTOrder.FlatPoint.act_time
#check TTOrder.FlatPoint.sweep_time
#print axioms TTOrder.FlatPoint.sweep_time
#check TTOrder.FlatPoint.value_time
#print axioms TTOrder.FlatPoint.value_time

-- TTOrderMachine.FlatPoint
#check TTOrder.FlatPoint.finite_time
#print axioms TTOrder.FlatPoint.finite_time
#check TTOrder.FlatPoint.rational_time
#print axioms TTOrder.FlatPoint.rational_time
#check TTOrder.FlatPoint.finite_eq
#print axioms TTOrder.FlatPoint.finite_eq
#check TTOrder.FlatPoint.rational_eq
#print axioms TTOrder.FlatPoint.rational_eq

-- TTOrderMachine.TraceTime.Guard
#check TTOrder.Labelled.keep_guard
#print axioms TTOrder.Labelled.keep_guard
#check TTOrder.Labelled.finite_guard
#print axioms TTOrder.Labelled.finite_guard
#check TTOrder.Labelled.rational_guard
#print axioms TTOrder.Labelled.rational_guard
#check TTOrder.Labelled.keep_bound
#print axioms TTOrder.Labelled.keep_bound
#check TTOrder.Labelled.allowance_time
#print axioms TTOrder.Labelled.allowance_time
#check TTOrder.Labelled.keep_time
#print axioms TTOrder.Labelled.keep_time

-- TTOrderMachine.TraceTime
#check TTOrder.Labelled.candidates_time
#print axioms TTOrder.Labelled.candidates_time
#check TTOrder.Labelled.retain_time
#print axioms TTOrder.Labelled.retain_time
#check TTOrder.Labelled.update_time
#print axioms TTOrder.Labelled.update_time
#check TTOrder.Labelled.travel_time
#print axioms TTOrder.Labelled.travel_time
#check TTOrder.Labelled.witness_time
#print axioms TTOrder.Labelled.witness_time
#check TTOrder.Labelled.finite_witness_time
#print axioms TTOrder.Labelled.finite_witness_time
#check TTOrder.Labelled.rational_witness_time
#print axioms TTOrder.Labelled.rational_witness_time

-- TTOrderMachine.Permutation
#check TTOrder.RawBasis.position_length
#print axioms TTOrder.RawBasis.position_length
#check TTOrder.RawBasis.Test.permutation
#print axioms TTOrder.RawBasis.Test.permutation
#check TTOrder.RawBasis.rational_permutation
#print axioms TTOrder.RawBasis.rational_permutation
#check TTOrder.RawBasis.finite_permutation
#print axioms TTOrder.RawBasis.finite_permutation

-- TTOrderMachine.FlatSolve
#check TTOrder.FlatSolve.determinant_time
#print axioms TTOrder.FlatSolve.determinant_time
#check TTOrder.FlatSolve.quotient_time
#print axioms TTOrder.FlatSolve.quotient_time
#check TTOrder.FlatSolve.coordinates_time
#print axioms TTOrder.FlatSolve.coordinates_time
#check TTOrder.FlatSolve.solve_time
#print axioms TTOrder.FlatSolve.solve_time
#check TTOrder.FlatSolve.finite_time
#print axioms TTOrder.FlatSolve.finite_time
#check TTOrder.FlatSolve.rational_time
#print axioms TTOrder.FlatSolve.rational_time

-- TTOrderMachine.BuildTime
#check TTOrder.FlatBuild.atPos_time
#print axioms TTOrder.FlatBuild.atPos_time
#check TTOrder.FlatBuild.cross_time
#print axioms TTOrder.FlatBuild.cross_time
#check TTOrder.FlatBuild.joinAt_time
#print axioms TTOrder.FlatBuild.joinAt_time
#check TTOrder.FlatBuild.table_time
#print axioms TTOrder.FlatBuild.table_time
#check TTOrder.FlatBuild.component_time
#print axioms TTOrder.FlatBuild.component_time
#check TTOrder.FlatBuild.make_time
#print axioms TTOrder.FlatBuild.make_time
#check TTOrder.FlatBuild.core_time
#print axioms TTOrder.FlatBuild.core_time
#check TTOrder.FlatBuild.run_time
#print axioms TTOrder.FlatBuild.run_time

-- TTOrderMachine.FindTime
#check TTOrder.FlatBuild.descend_time
#print axioms TTOrder.FlatBuild.descend_time
#check TTOrder.FlatBuild.descend_spec
#print axioms TTOrder.FlatBuild.descend_spec
#check TTOrder.FlatBuild.rationalFind_time
#print axioms TTOrder.FlatBuild.rationalFind_time
#check TTOrder.FlatBuild.rationalFind_spec
#print axioms TTOrder.FlatBuild.rationalFind_spec
#check TTOrder.FlatBuild.finiteFind_time
#print axioms TTOrder.FlatBuild.finiteFind_time
#check TTOrder.FlatBuild.finiteFind_spec
#print axioms TTOrder.FlatBuild.finiteFind_spec

-- TTOrderMachine.Reconstruct
#check TTOrder.FlatBuild.emit_time
#print axioms TTOrder.FlatBuild.emit_time
#check TTOrder.FlatBuild.build_time
#print axioms TTOrder.FlatBuild.build_time
#check TTOrder.FlatBuild.emit_spec
#print axioms TTOrder.FlatBuild.emit_spec
#check TTOrder.FlatBuild.build_none
#print axioms TTOrder.FlatBuild.build_none
#check TTOrder.FlatBuild.build_spec
#print axioms TTOrder.FlatBuild.build_spec
#check TTOrder.FlatBuild.reconstruction
#print axioms TTOrder.FlatBuild.reconstruction
#check TTOrder.FlatBuild.rational_reconstruction
#print axioms TTOrder.FlatBuild.rational_reconstruction
#check TTOrder.FlatBuild.finite_reconstruction
#print axioms TTOrder.FlatBuild.finite_reconstruction

-- TTOrderMachine.Transducer
#check TTOrder.FlatBuild.solves
#print axioms TTOrder.FlatBuild.solves
#check TTOrder.FlatBuild.identity_order
#print axioms TTOrder.FlatBuild.identity_order
#check TTOrder.FlatBuild.rational_one
#print axioms TTOrder.FlatBuild.rational_one
#check TTOrder.FlatBuild.finite_one
#print axioms TTOrder.FlatBuild.finite_one

-- TTOrderMachine.Characters.Roots
#check TTOrder.Characters.sqrt_time
#print axioms TTOrder.Characters.sqrt_time
#check TTOrder.Characters.candidate_time
#print axioms TTOrder.Characters.candidate_time
#check TTOrder.Characters.rationalRoots_time
#print axioms TTOrder.Characters.rationalRoots_time
#check TTOrder.Characters.finiteRoots_time
#print axioms TTOrder.Characters.finiteRoots_time
#check TTOrder.Characters.rational_arithmetic
#print axioms TTOrder.Characters.rational_arithmetic
#check TTOrder.Characters.finite_arithmetic
#print axioms TTOrder.Characters.finite_arithmetic

-- TTOrderMachine.Characters.Matrix
#check TTOrder.Characters.entry_time
#print axioms TTOrder.Characters.entry_time
#check TTOrder.Characters.mat_time
#print axioms TTOrder.Characters.mat_time
#check TTOrder.Characters.site_time
#print axioms TTOrder.Characters.site_time
#check TTOrder.Characters.diag_time
#print axioms TTOrder.Characters.diag_time
#check TTOrder.Characters.mul_time
#print axioms TTOrder.Characters.mul_time
#check TTOrder.Characters.delta_time
#print axioms TTOrder.Characters.delta_time
#check TTOrder.Characters.coord_time
#print axioms TTOrder.Characters.coord_time
#check TTOrder.Characters.poly_time
#print axioms TTOrder.Characters.poly_time
#check TTOrder.Characters.read_time
#print axioms TTOrder.Characters.read_time

-- TTOrderMachine.Characters
#check TTOrder.Characters.sites_time
#print axioms TTOrder.Characters.sites_time
#check TTOrder.Characters.records_time
#print axioms TTOrder.Characters.records_time
#check TTOrder.Characters.rational_records_time
#print axioms TTOrder.Characters.rational_records_time
#check TTOrder.Characters.finite_records_time
#print axioms TTOrder.Characters.finite_records_time
#check TTOrder.Characters.rational_read_time
#print axioms TTOrder.Characters.rational_read_time
#check TTOrder.Characters.finite_read_time
#print axioms TTOrder.Characters.finite_read_time

-- TTOrderMachine.PartialTime.Product
#check TTOrder.Partial.choices_time
#print axioms TTOrder.Partial.choices_time
#check TTOrder.Partial.probe_time
#print axioms TTOrder.Partial.probe_time
#check TTOrder.Partial.factor_time
#print axioms TTOrder.Partial.factor_time
#check TTOrder.Partial.productAt_time
#print axioms TTOrder.Partial.productAt_time

-- TTOrderMachine.PartialTime.Sweep
#check TTOrder.Partial.layers_time
#print axioms TTOrder.Partial.layers_time
#check TTOrder.Partial.act_time
#print axioms TTOrder.Partial.act_time
#check TTOrder.Partial.push_time
#print axioms TTOrder.Partial.push_time
#check TTOrder.Partial.generate_time
#print axioms TTOrder.Partial.generate_time
#check TTOrder.Partial.step_time
#print axioms TTOrder.Partial.step_time
#check TTOrder.Partial.sweep_time
#print axioms TTOrder.Partial.sweep_time

-- TTOrderMachine.PartialTime
#check TTOrder.Partial.check_time
#print axioms TTOrder.Partial.check_time
#check TTOrder.Partial.finite_time
#print axioms TTOrder.Partial.finite_time
#check TTOrder.Partial.allowance_time
#print axioms TTOrder.Partial.allowance_time
#check TTOrder.Partial.rational_time
#print axioms TTOrder.Partial.rational_time
#check TTOrder.Six.mapBlock_time
#print axioms TTOrder.Six.mapBlock_time
#check TTOrder.Six.map_time
#print axioms TTOrder.Six.map_time

-- TTOrderMachine.Partial
#check TTOrder.Partial.Probe.scan_time
#print axioms TTOrder.Partial.Probe.scan_time
#check TTOrder.Partial.Probe.scan_eq
#print axioms TTOrder.Partial.Probe.scan_eq
#check TTOrder.Partial.probes_finite
#print axioms TTOrder.Partial.probes_finite

-- TTOrderMachine.FlatPad.Data
#check TTOrder.FlatPad.cell_time
#print axioms TTOrder.FlatPad.cell_time
#check TTOrder.FlatPad.block_time
#print axioms TTOrder.FlatPad.block_time
#check TTOrder.FlatPad.run_time
#print axioms TTOrder.FlatPad.run_time
#check TTOrder.FlatPad.data_time
#print axioms TTOrder.FlatPad.data_time

-- TTOrderMachine.FlatPad
#check TTOrder.FlatPad.padBits_time
#print axioms TTOrder.FlatPad.padBits_time
#check TTOrder.FlatPad.padBits_decode
#print axioms TTOrder.FlatPad.padBits_decode
#check TTOrder.FlatPad.language_iff
#print axioms TTOrder.FlatPad.language_iff
#check TTOrder.FlatPad.given_iff
#print axioms TTOrder.FlatPad.given_iff
#check TTOrder.FlatPad.const_time
#print axioms TTOrder.FlatPad.const_time
#check TTOrder.FlatPad.reduction
#print axioms TTOrder.FlatPad.reduction
#check TTOrder.FlatPad.transfer
#print axioms TTOrder.FlatPad.transfer
#check TTOrder.FlatPad.searchable
#print axioms TTOrder.FlatPad.searchable
#check TTOrder.FlatPad.searchable_of_le
#print axioms TTOrder.FlatPad.searchable_of_le
#check TTOrder.FlatPad.solvable_of_four
#print axioms TTOrder.FlatPad.solvable_of_four

-- TTOrderMachine.Components
#check TTOrder.Grouping.mem_axes
#print axioms TTOrder.Grouping.mem_axes
#check TTOrder.Grouping.side_axes
#print axioms TTOrder.Grouping.side_axes
#check TTOrder.Grouping.group_time
#print axioms TTOrder.Grouping.group_time
#check TTOrder.Grouping.side_one
#print axioms TTOrder.Grouping.side_one
#check TTOrder.Grouping.group_eq
#print axioms TTOrder.Grouping.group_eq
#check TTOrder.Grouping.partition_time
#print axioms TTOrder.Grouping.partition_time
#check TTOrder.Grouping.partition_eq
#print axioms TTOrder.Grouping.partition_eq
#check TTOrder.Grouping.least_iff
#print axioms TTOrder.Grouping.least_iff
#check TTOrder.Grouping.parts_spec
#print axioms TTOrder.Grouping.parts_spec
#check TTOrder.Grouping.zero_iff
#print axioms TTOrder.Grouping.zero_iff
#check TTOrder.Grouping.expand
#print axioms TTOrder.Grouping.expand
#check TTOrder.Grouping.searchable
#print axioms TTOrder.Grouping.searchable

-- TTOrderMachine.FlatPivot.Guard
#check TTOrder.FlatPivot.keep_guard
#print axioms TTOrder.FlatPivot.keep_guard
#check TTOrder.FlatPivot.keep_bound
#print axioms TTOrder.FlatPivot.keep_bound
#check TTOrder.FlatPivot.limit_time
#print axioms TTOrder.FlatPivot.limit_time
#check TTOrder.FlatPivot.keep_time
#print axioms TTOrder.FlatPivot.keep_time

-- TTOrderMachine.FlatPivot.Travel
#check TTOrder.FlatPivot.pos_time
#print axioms TTOrder.FlatPivot.pos_time
#check TTOrder.FlatPivot.weight_time
#print axioms TTOrder.FlatPivot.weight_time
#check TTOrder.FlatPivot.candidates_time
#print axioms TTOrder.FlatPivot.candidates_time
#check TTOrder.FlatPivot.retain_time
#print axioms TTOrder.FlatPivot.retain_time
#check TTOrder.FlatPivot.update_time
#print axioms TTOrder.FlatPivot.update_time
#check TTOrder.FlatPivot.travel_time
#print axioms TTOrder.FlatPivot.travel_time
#check TTOrder.FlatPivot.witness_time
#print axioms TTOrder.FlatPivot.witness_time

-- TTOrderMachine.FlatPivot.Spec
#check TTOrder.FlatPivot.rational_time
#print axioms TTOrder.FlatPivot.rational_time
#check TTOrder.FlatPivot.rational_spec
#print axioms TTOrder.FlatPivot.rational_spec
#check TTOrder.FlatPivot.finite_time
#print axioms TTOrder.FlatPivot.finite_time
#check TTOrder.FlatPivot.finite_spec
#print axioms TTOrder.FlatPivot.finite_spec

-- TTOrderMachine.FlatPivot
#check TTOrder.FlatPivot.Extractor.extended
#print axioms TTOrder.FlatPivot.Extractor.extended

-- TTOrderMachine.QueueTime
#check TTOrder.Queue.trim_eq
#print axioms TTOrder.Queue.trim_eq
#check TTOrder.Queue.trim_size
#print axioms TTOrder.Queue.trim_size
#check TTOrder.Queue.frame_time
#print axioms TTOrder.Queue.frame_time
#check TTOrder.Queue.bound_time
#print axioms TTOrder.Queue.bound_time
#check TTOrder.Queue.trim_time
#print axioms TTOrder.Queue.trim_time
#check TTOrder.Queue.iterate_time
#print axioms TTOrder.Queue.iterate_time
#check TTOrder.Queue.Fast.keys
#print axioms TTOrder.Queue.Fast.keys
#check TTOrder.Queue.Fast.pick
#print axioms TTOrder.Queue.Fast.pick
#check TTOrder.Queue.Fast.round
#print axioms TTOrder.Queue.Fast.round
#check TTOrder.Queue.Fast.bank
#print axioms TTOrder.Queue.Fast.bank
#check TTOrder.Queue.Fast.out
#print axioms TTOrder.Queue.Fast.out

-- TTOrderMachine.WalkTime
#check TTOrder.Queue.minus_time
#print axioms TTOrder.Queue.minus_time
#check TTOrder.Queue.restrict_time
#print axioms TTOrder.Queue.restrict_time
#check TTOrder.Queue.sameAxes_time
#print axioms TTOrder.Queue.sameAxes_time
#check TTOrder.Queue.verify_time
#print axioms TTOrder.Queue.verify_time

-- TTOrderMachine.FlatBook.Keys
#check TTOrder.FlatBook.Fast.pull
#print axioms TTOrder.FlatBook.Fast.pull
#check TTOrder.FlatBook.Fast.read
#print axioms TTOrder.FlatBook.Fast.read
#check TTOrder.FlatBook.one_time
#print axioms TTOrder.FlatBook.one_time
#check TTOrder.FlatBook.add_time
#print axioms TTOrder.FlatBook.add_time
#check TTOrder.FlatBook.diff_time
#print axioms TTOrder.FlatBook.diff_time
#check TTOrder.FlatBook.free_time
#print axioms TTOrder.FlatBook.free_time
#check TTOrder.FlatBook.rest_time
#print axioms TTOrder.FlatBook.rest_time
#check TTOrder.FlatBook.neg_time
#print axioms TTOrder.FlatBook.neg_time
#check TTOrder.FlatBook.meets_time
#print axioms TTOrder.FlatBook.meets_time
#check TTOrder.FlatBook.contained_time
#print axioms TTOrder.FlatBook.contained_time
#check TTOrder.FlatBook.Fast.test_time
#print axioms TTOrder.FlatBook.Fast.test_time
#check TTOrder.FlatBook.Fast.cut_time
#print axioms TTOrder.FlatBook.Fast.cut_time

-- TTOrderMachine.FlatBook.Reach
#check TTOrder.FlatBook.Fast.edge_time
#print axioms TTOrder.FlatBook.Fast.edge_time
#check TTOrder.FlatBook.Fast.seed_time
#print axioms TTOrder.FlatBook.Fast.seed_time
#check TTOrder.FlatBook.FastGraph.pull
#print axioms TTOrder.FlatBook.FastGraph.pull
#check TTOrder.FlatBook.FastGraph.step_time
#print axioms TTOrder.FlatBook.FastGraph.step_time
#check TTOrder.FlatBook.FastGraph.walk_time
#print axioms TTOrder.FlatBook.FastGraph.walk_time
#check TTOrder.FlatBook.Fast.graph
#print axioms TTOrder.FlatBook.Fast.graph

-- TTOrderMachine.FlatBook.Survey
#check TTOrder.FlatBook.Fast.raw_time
#print axioms TTOrder.FlatBook.Fast.raw_time
#check TTOrder.FlatBook.Fast.least_time
#print axioms TTOrder.FlatBook.Fast.least_time
#check TTOrder.FlatBook.Fast.side_time
#print axioms TTOrder.FlatBook.Fast.side_time
#check TTOrder.FlatBook.Fast.candidates_time
#print axioms TTOrder.FlatBook.Fast.candidates_time

-- TTOrderMachine.FlatBook
#check TTOrder.FlatBook.crosses_time
#print axioms TTOrder.FlatBook.crosses_time
#check TTOrder.FlatBook.Fast.clean_time
#print axioms TTOrder.FlatBook.Fast.clean_time
#check TTOrder.FlatBook.Fast.valid_time
#print axioms TTOrder.FlatBook.Fast.valid_time
#check TTOrder.FlatBook.Fast.choices_time
#print axioms TTOrder.FlatBook.Fast.choices_time
#check TTOrder.FlatBook.Fast.accept_time
#print axioms TTOrder.FlatBook.Fast.accept_time
#check TTOrder.FlatBook.Fast.entries_time
#print axioms TTOrder.FlatBook.Fast.entries_time
#check TTOrder.FlatBook.entries_time
#print axioms TTOrder.FlatBook.entries_time

-- TTOrderMachine.EngineTime
#check TTOrder.Queue.capacity_bound
#print axioms TTOrder.Queue.capacity_bound
#check TTOrder.Queue.capacity_time
#print axioms TTOrder.Queue.capacity_time
#check TTOrder.Queue.Efficient.refresh
#print axioms TTOrder.Queue.Efficient.refresh
#check TTOrder.Queue.Efficient.store
#print axioms TTOrder.Queue.Efficient.store
#check TTOrder.Queue.Efficient.solve
#print axioms TTOrder.Queue.Efficient.solve

-- TTOrderMachine.FlatChannels.Update
#check TTOrder.FlatChannels.keys_time
#print axioms TTOrder.FlatChannels.keys_time
#check TTOrder.FlatChannels.layers_time
#print axioms TTOrder.FlatChannels.layers_time
#check TTOrder.FlatChannels.probe_time
#print axioms TTOrder.FlatChannels.probe_time
#check TTOrder.FlatChannels.factor_time
#print axioms TTOrder.FlatChannels.factor_time
#check TTOrder.FlatChannels.act_time
#print axioms TTOrder.FlatChannels.act_time
#check TTOrder.FlatChannels.push_time
#print axioms TTOrder.FlatChannels.push_time
#check TTOrder.FlatChannels.generate_time
#print axioms TTOrder.FlatChannels.generate_time
#check TTOrder.FlatChannels.step_time
#print axioms TTOrder.FlatChannels.step_time

-- TTOrderMachine.FlatChannels.Sweep
#check TTOrder.FlatChannels.sweep_time
#print axioms TTOrder.FlatChannels.sweep_time
#check TTOrder.FlatChannels.rows_time
#print axioms TTOrder.FlatChannels.rows_time
#check TTOrder.FlatChannels.unpack_time
#print axioms TTOrder.FlatChannels.unpack_time
#check TTOrder.FlatChannels.normalized_time
#print axioms TTOrder.FlatChannels.normalized_time
#check TTOrder.FlatChannels.coefficients_time
#print axioms TTOrder.FlatChannels.coefficients_time

-- TTOrderMachine.FlatChannels
#check TTOrder.FlatChannels.Provider.extended
#print axioms TTOrder.FlatChannels.Provider.extended
#check TTOrder.FlatChannels.request_time
#print axioms TTOrder.FlatChannels.request_time
#check TTOrder.FlatChannels.rat_safe
#print axioms TTOrder.FlatChannels.rat_safe
#check TTOrder.FlatChannels.finite_safe
#print axioms TTOrder.FlatChannels.finite_safe

-- TTOrderMachine.AssembleTime
#check TTOrder.Queue.RowTime.efficient
#print axioms TTOrder.Queue.RowTime.efficient
#check TTOrder.Queue.RowTime.output
#print axioms TTOrder.Queue.RowTime.output

-- TTOrderMachine.FlatGrow.Witness
#check TTOrder.FlatGrow.picks_time
#print axioms TTOrder.FlatGrow.picks_time
#check TTOrder.FlatGrow.product_time
#print axioms TTOrder.FlatGrow.product_time
#check TTOrder.FlatGrow.extensions_time
#print axioms TTOrder.FlatGrow.extensions_time
#check TTOrder.FlatGrow.advance_time
#print axioms TTOrder.FlatGrow.advance_time
#check TTOrder.FlatGrow.rounds_time
#print axioms TTOrder.FlatGrow.rounds_time
#check TTOrder.FlatGrow.grow_time
#print axioms TTOrder.FlatGrow.grow_time

-- TTOrderMachine.FlatGrow
#check TTOrder.FlatGrow.reaches_time
#print axioms TTOrder.FlatGrow.reaches_time
#check TTOrder.FlatGrow.forced_time
#print axioms TTOrder.FlatGrow.forced_time
#check TTOrder.FlatGrow.keep_time
#print axioms TTOrder.FlatGrow.keep_time
#check TTOrder.FlatGrow.part_time
#print axioms TTOrder.FlatGrow.part_time
#check TTOrder.FlatGrow.family_time
#print axioms TTOrder.FlatGrow.family_time

-- TTOrderMachine.GateTime
#check TTOrder.Queue.eligible_time
#print axioms TTOrder.Queue.eligible_time
#check TTOrder.Queue.lasts_time
#print axioms TTOrder.Queue.lasts_time
#check TTOrder.Queue.gate_time
#print axioms TTOrder.Queue.gate_time
#check TTOrder.Queue.branch_next
#print axioms TTOrder.Queue.branch_next
#check TTOrder.Queue.branch_lift
#print axioms TTOrder.Queue.branch_lift
#check TTOrder.Queue.strategy_time
#print axioms TTOrder.Queue.strategy_time
#check TTOrder.Queue.HeavyTime.row
#print axioms TTOrder.Queue.HeavyTime.row

-- TTOrderMachine.FlatHigh.Size
#check TTOrder.FlatHigh.moves_mem
#print axioms TTOrder.FlatHigh.moves_mem
#check TTOrder.FlatHigh.append_axis
#print axioms TTOrder.FlatHigh.append_axis
#check TTOrder.FlatHigh.tick_size
#print axioms TTOrder.FlatHigh.tick_size
#check TTOrder.FlatHigh.inner_size
#print axioms TTOrder.FlatHigh.inner_size
#check TTOrder.FlatHigh.trial_size
#print axioms TTOrder.FlatHigh.trial_size
#check TTOrder.FlatHigh.phase_size
#print axioms TTOrder.FlatHigh.phase_size

-- TTOrderMachine.FlatHigh.Tick
#check TTOrder.FlatHigh.Timed.pull
#print axioms TTOrder.FlatHigh.Timed.pull
#check TTOrder.FlatHigh.Timed.read
#print axioms TTOrder.FlatHigh.Timed.read
#check TTOrder.FlatHigh.Timed.front_time
#print axioms TTOrder.FlatHigh.Timed.front_time
#check TTOrder.FlatHigh.Timed.back_time
#print axioms TTOrder.FlatHigh.Timed.back_time
#check TTOrder.FlatHigh.Timed.moves_time
#print axioms TTOrder.FlatHigh.Timed.moves_time
#check TTOrder.FlatHigh.Timed.done_time
#print axioms TTOrder.FlatHigh.Timed.done_time
#check TTOrder.FlatHigh.Timed.tick_time
#print axioms TTOrder.FlatHigh.Timed.tick_time
#check TTOrder.FlatHigh.tickBudget_time
#print axioms TTOrder.FlatHigh.tickBudget_time
#check TTOrder.FlatHigh.phaseBudget_time
#print axioms TTOrder.FlatHigh.phaseBudget_time

-- TTOrderMachine.FlatHigh
#check TTOrder.FlatHigh.repeat_time
#print axioms TTOrder.FlatHigh.repeat_time
#check TTOrder.FlatHigh.Timed.through_time
#print axioms TTOrder.FlatHigh.Timed.through_time
#check TTOrder.FlatHigh.Timed.trial_time
#print axioms TTOrder.FlatHigh.Timed.trial_time
#check TTOrder.FlatHigh.Timed.phase_time
#print axioms TTOrder.FlatHigh.Timed.phase_time
#check TTOrder.FlatHigh.Timed.phases_time
#print axioms TTOrder.FlatHigh.Timed.phases_time
#check TTOrder.FlatHigh.solve_time
#print axioms TTOrder.FlatHigh.solve_time

-- TTOrderMachine.LowTime
#check TTOrder.Low.Fast.pull
#print axioms TTOrder.Low.Fast.pull
#check TTOrder.Low.Fast.probe_time
#print axioms TTOrder.Low.Fast.probe_time
#check TTOrder.Low.Fast.direct_time
#print axioms TTOrder.Low.Fast.direct_time
#check TTOrder.Low.Fast.pair_time
#print axioms TTOrder.Low.Fast.pair_time
#check TTOrder.Low.Fast.choose_time
#print axioms TTOrder.Low.Fast.choose_time

-- TTOrderMachine.Low
#check TTOrder.Low.key_eq
#print axioms TTOrder.Low.key_eq
#check TTOrder.Low.ask_ok
#print axioms TTOrder.Low.ask_ok
#check TTOrder.Low.fast
#print axioms TTOrder.Low.fast
#check TTOrder.Low.ground_eq
#print axioms TTOrder.Low.ground_eq
#check TTOrder.Low.read_ok
#print axioms TTOrder.Low.read_ok
#check TTOrder.Low.read_time
#print axioms TTOrder.Low.read_time
#check TTOrder.Low.search_two
#print axioms TTOrder.Low.search_two
#check TTOrder.Low.search_three
#print axioms TTOrder.Low.search_three
#check TTOrder.Low.rational_two
#print axioms TTOrder.Low.rational_two
#check TTOrder.Low.finite_two
#print axioms TTOrder.Low.finite_two
#check TTOrder.Low.rational_three
#print axioms TTOrder.Low.rational_three
#check TTOrder.Low.finite_three
#print axioms TTOrder.Low.finite_three

-- TTOrderMachine.FlatAlgebra
#check TTOrder.FlatAlgebra.row_time
#print axioms TTOrder.FlatAlgebra.row_time
#check TTOrder.FlatAlgebra.dimension_time
#print axioms TTOrder.FlatAlgebra.dimension_time
#check TTOrder.FlatAlgebra.contains_time
#print axioms TTOrder.FlatAlgebra.contains_time
#check TTOrder.FlatAlgebra.prune_time
#print axioms TTOrder.FlatAlgebra.prune_time
#check TTOrder.FlatAlgebra.products_time
#print axioms TTOrder.FlatAlgebra.products_time
#check TTOrder.FlatAlgebra.powers_time
#print axioms TTOrder.FlatAlgebra.powers_time
#check TTOrder.FlatAlgebra.basis_time
#print axioms TTOrder.FlatAlgebra.basis_time
#check TTOrder.FlatAlgebra.central_time
#print axioms TTOrder.FlatAlgebra.central_time
#check TTOrder.FlatAlgebra.fast
#print axioms TTOrder.FlatAlgebra.fast
#check TTOrder.FlatAlgebra.rational_time
#print axioms TTOrder.FlatAlgebra.rational_time
#check TTOrder.FlatAlgebra.finite_time
#print axioms TTOrder.FlatAlgebra.finite_time

-- TTOrderMachine.FlatSelect
#check TTOrder.FlatSelect.slots_time
#print axioms TTOrder.FlatSelect.slots_time
#check TTOrder.FlatSelect.familySize_time
#print axioms TTOrder.FlatSelect.familySize_time
#check TTOrder.FlatSelect.winners_time
#print axioms TTOrder.FlatSelect.winners_time
#check TTOrder.FlatSelect.Fast.pull
#print axioms TTOrder.FlatSelect.Fast.pull
#check TTOrder.FlatSelect.pool_time
#print axioms TTOrder.FlatSelect.pool_time
#check TTOrder.FlatSelect.algebra_time
#print axioms TTOrder.FlatSelect.algebra_time
#check TTOrder.FlatSelect.covered_time
#print axioms TTOrder.FlatSelect.covered_time
#check TTOrder.FlatSelect.dim_time
#print axioms TTOrder.FlatSelect.dim_time
#check TTOrder.FlatSelect.enough_time
#print axioms TTOrder.FlatSelect.enough_time
#check TTOrder.FlatSelect.best_time
#print axioms TTOrder.FlatSelect.best_time
#check TTOrder.FlatSelect.run_time
#print axioms TTOrder.FlatSelect.run_time

-- TTOrderMachine.FlatSelect.Provider
#check TTOrder.FlatSelect.provider_fast
#print axioms TTOrder.FlatSelect.provider_fast
#check TTOrder.FlatSelect.provider_run_time
#print axioms TTOrder.FlatSelect.provider_run_time

-- TTOrderMachine.Connected
#check TTOrder.Queue.connected
#print axioms TTOrder.Queue.connected

-- TTOrderMachine.FlatAux.Build
#check TTOrder.FlatAux.adjust_time
#print axioms TTOrder.FlatAux.adjust_time
#check TTOrder.FlatAux.entry_time
#print axioms TTOrder.FlatAux.entry_time
#check TTOrder.FlatAux.layer_time
#print axioms TTOrder.FlatAux.layer_time
#check TTOrder.FlatAux.coef_time
#print axioms TTOrder.FlatAux.coef_time
#check TTOrder.FlatAux.ends_time
#print axioms TTOrder.FlatAux.ends_time
#check TTOrder.FlatAux.close_time
#print axioms TTOrder.FlatAux.close_time
#check TTOrder.FlatAux.finish_time
#print axioms TTOrder.FlatAux.finish_time
#check TTOrder.FlatAux.build_time
#print axioms TTOrder.FlatAux.build_time

-- TTOrderMachine.FlatAux.Rank
#check TTOrder.FlatAux.capped_time
#print axioms TTOrder.FlatAux.capped_time
#check TTOrder.FlatAux.apply_time
#print axioms TTOrder.FlatAux.apply_time
#check TTOrder.FlatAux.rational_time
#print axioms TTOrder.FlatAux.rational_time
#check TTOrder.FlatAux.finite_time
#print axioms TTOrder.FlatAux.finite_time

-- TTOrderMachine.FlatAux
#check TTOrder.FlatAux.goal_time
#print axioms TTOrder.FlatAux.goal_time
#check TTOrder.FlatAux.solve_time
#print axioms TTOrder.FlatAux.solve_time

-- TTOrderMachine.FlatChars
#check TTOrder.FlatChars.coeffs_time
#print axioms TTOrder.FlatChars.coeffs_time
#check TTOrder.FlatChars.rational_coeffs_time
#print axioms TTOrder.FlatChars.rational_coeffs_time
#check TTOrder.FlatChars.finite_coeffs_time
#print axioms TTOrder.FlatChars.finite_coeffs_time

-- TTOrderMachine.FlatRealize.Action
#check TTOrder.FlatRealize.det_time
#print axioms TTOrder.FlatRealize.det_time
#check TTOrder.FlatRealize.inv_entry
#print axioms TTOrder.FlatRealize.inv_entry
#check TTOrder.FlatRealize.inverse_time
#print axioms TTOrder.FlatRealize.inverse_time
#check TTOrder.FlatRealize.table_time
#print axioms TTOrder.FlatRealize.table_time
#check TTOrder.FlatRealize.read_time
#print axioms TTOrder.FlatRealize.read_time
#check TTOrder.FlatRealize.action_time
#print axioms TTOrder.FlatRealize.action_time
#check TTOrder.FlatRealize.scalar_time
#print axioms TTOrder.FlatRealize.scalar_time
#check TTOrder.FlatRealize.plus_time
#print axioms TTOrder.FlatRealize.plus_time

-- TTOrderMachine.FlatRealize
#check TTOrder.FlatRealize.encode_time
#print axioms TTOrder.FlatRealize.encode_time
#check TTOrder.FlatRealize.choose_time
#print axioms TTOrder.FlatRealize.choose_time
#check TTOrder.FlatRealize.regular3_time
#print axioms TTOrder.FlatRealize.regular3_time
#check TTOrder.FlatRealize.plus2_time
#print axioms TTOrder.FlatRealize.plus2_time

-- TTOrderMachine.FlatRealize.Anchor
#check TTOrder.FlatRealize.Anchor.extended
#print axioms TTOrder.FlatRealize.Anchor.extended
#check TTOrder.FlatRealize.minor_time
#print axioms TTOrder.FlatRealize.minor_time

-- TTOrderMachine.RatingTime
#check TTOrder.Queue.RowFast.atWord
#print axioms TTOrder.Queue.RowFast.atWord
#check TTOrder.Queue.RowFast.pull
#print axioms TTOrder.Queue.RowFast.pull
#check TTOrder.Queue.marks_time
#print axioms TTOrder.Queue.marks_time
#check TTOrder.Queue.coversRow_time
#print axioms TTOrder.Queue.coversRow_time
#check TTOrder.Queue.RowFast.score_time
#print axioms TTOrder.Queue.RowFast.score_time
#check TTOrder.Queue.RowFast.best_time
#print axioms TTOrder.Queue.RowFast.best_time
#check TTOrder.Queue.pool_time
#print axioms TTOrder.Queue.pool_time
#check TTOrder.Queue.patch_time
#print axioms TTOrder.Queue.patch_time
#check TTOrder.Queue.RowFast.fill_time
#print axioms TTOrder.Queue.RowFast.fill_time

-- TTOrderMachine.Resolve.Access
#check TTOrder.Resolve.Kit.side_key
#print axioms TTOrder.Resolve.Kit.side_key
#check TTOrder.Resolve.Kit.certificate
#print axioms TTOrder.Resolve.Kit.certificate
#check TTOrder.Resolve.Kit.access
#print axioms TTOrder.Resolve.Kit.access

-- TTOrderMachine.Resolve.Apply
#check TTOrder.Resolve.Kit.Supplies.rated
#print axioms TTOrder.Resolve.Kit.Supplies.rated
#check TTOrder.Resolve.Kit.Supplies.result
#print axioms TTOrder.Resolve.Kit.Supplies.result

-- TTOrderMachine.Resolve.Time
#check TTOrder.Resolve.cached_time
#print axioms TTOrder.Resolve.cached_time
#check TTOrder.Resolve.Immediate.branch
#print axioms TTOrder.Resolve.Immediate.branch
#check TTOrder.Resolve.Immediate.stop
#print axioms TTOrder.Resolve.Immediate.stop
#check TTOrder.Resolve.Immediate.restore
#print axioms TTOrder.Resolve.Immediate.restore
#check TTOrder.Resolve.Kit.solve_time
#print axioms TTOrder.Resolve.Kit.solve_time
#check TTOrder.Resolve.Kit.two_time
#print axioms TTOrder.Resolve.Kit.two_time
#check TTOrder.Resolve.Kit.three_time
#print axioms TTOrder.Resolve.Kit.three_time
#check TTOrder.Resolve.Kit.rows_time
#print axioms TTOrder.Resolve.Kit.rows_time
#check TTOrder.Resolve.Kit.process_time
#print axioms TTOrder.Resolve.Kit.process_time
#check TTOrder.Resolve.Kit.dispatch
#print axioms TTOrder.Resolve.Kit.dispatch
#check TTOrder.Resolve.Kit.time
#print axioms TTOrder.Resolve.Kit.time

-- TTOrderMachine.FlatFactor.Size
#check TTOrder.FlatFactor.guard
#print axioms TTOrder.FlatFactor.guard
#check TTOrder.FlatFactor.rational_safe
#print axioms TTOrder.FlatFactor.rational_safe
#check TTOrder.FlatFactor.finite_safe
#print axioms TTOrder.FlatFactor.finite_safe
#check TTOrder.FlatFactor.push_bound
#print axioms TTOrder.FlatFactor.push_bound
#check TTOrder.FlatFactor.step_bound
#print axioms TTOrder.FlatFactor.step_bound

-- TTOrderMachine.FlatFactor.Time
#check TTOrder.FlatFactor.limit_time
#print axioms TTOrder.FlatFactor.limit_time
#check TTOrder.FlatFactor.growth_time
#print axioms TTOrder.FlatFactor.growth_time
#check TTOrder.FlatFactor.push_time
#print axioms TTOrder.FlatFactor.push_time
#check TTOrder.FlatFactor.marked_time
#print axioms TTOrder.FlatFactor.marked_time
#check TTOrder.FlatFactor.cell_time
#print axioms TTOrder.FlatFactor.cell_time
#check TTOrder.FlatFactor.product_time
#print axioms TTOrder.FlatFactor.product_time
#check TTOrder.FlatFactor.step_time
#print axioms TTOrder.FlatFactor.step_time
#check TTOrder.FlatFactor.run_time
#print axioms TTOrder.FlatFactor.run_time

-- TTOrderMachine.FlatFactor
#check TTOrder.FlatFactor.names_eq
#print axioms TTOrder.FlatFactor.names_eq
#check TTOrder.FlatFactor.restore_time
#print axioms TTOrder.FlatFactor.restore_time
#check TTOrder.FlatFactor.contract_time
#print axioms TTOrder.FlatFactor.contract_time
#check TTOrder.FlatFactor.contract_spec
#print axioms TTOrder.FlatFactor.contract_spec
#check TTOrder.FlatFactor.transfer
#print axioms TTOrder.FlatFactor.transfer
#check TTOrder.Grouping.ConnectedSearch.rational
#print axioms TTOrder.Grouping.ConnectedSearch.rational
#check TTOrder.Grouping.ConnectedSearch.finite
#print axioms TTOrder.Grouping.ConnectedSearch.finite

-- TTOrderMachine.Resolve.Proof
#check TTOrder.Resolve.Kit.exterior
#print axioms TTOrder.Resolve.Kit.exterior
#check TTOrder.Resolve.Kit.heavy_eq
#print axioms TTOrder.Resolve.Kit.heavy_eq
#check TTOrder.Resolve.Kit.resolves
#print axioms TTOrder.Resolve.Kit.resolves
#check TTOrder.Resolve.Kit.connected
#print axioms TTOrder.Resolve.Kit.connected

-- TTOrderMachine.Dichotomy
#check TTOrder.rational_four
#print axioms TTOrder.rational_four
#check TTOrder.finite_four
#print axioms TTOrder.finite_four
#check TTOrder.fixed_small_in_p
#print axioms TTOrder.fixed_small_in_p
#check TTOrder.fixed_width_dichotomy
#print axioms TTOrder.fixed_width_dichotomy

-- External starting point
#check Cslib.Complexity.ThreePartition_npComplete_unary
#print axioms Cslib.Complexity.ThreePartition_npComplete_unary
