# A Complexity Dichotomy for Tensor-Train Axis Ordering at Fixed Width

[Preprint on Zenodo](https://doi.org/10.5281/zenodo.25687212) · [PDF](paper/main.pdf) · [TeX](paper/main.tex) · [Lean audit](checks/Verify.lean) · [Machine audit](machine/Audit.lean)

**Can a permutation of the axes save one state?** Take a tensor train on binary axes with six states at every internal bond. Each slice has entries in $\lbrace 0,1\rbrace$ and at most one $1$ per row. The cut after axis 14 has rank six, so that order really needs all six states. Deciding whether *some* order needs only five is NP-complete, even on this class of inputs.

Drop the target width to four and there is a deterministic polynomial-time algorithm over the rationals and every fixed finite field. It handles input trains of arbitrary width. What changes between four and five?

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof. The [guide to the formal statements](#guide-to-the-formal-statements) covers all 32 results. No proof assumes an unproved external theorem. The [two audits](#reproduce-the-checks) find no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

## The width threshold

The input lists the core slices of an exact tensor train. For any proposed order, the least possible positive bond dimension at a cut is the larger of one and the matrix rank across that cut. For $d$ binary axes the matrix has $2^d$ entries, but the rank tests run directly on the cores. The difficulty lies in choosing the order.

[Theorem 1.1](paper/main.pdf) fixes the target width $b\ge1$ and uses the paper's binary code for the rationals or a coefficient code and reader for a fixed finite field. Time is measured in the bit length of the input.

| Target | Result for explicit tensor trains |
| --- | --- |
| $1\le b\le4$ | Find an order in deterministic polynomial time and write an exact train with every bond of minimum positive dimension in that order, or report failure. |
| $b\ge5$ | Deciding whether a successful order exists is NP-complete. |

**Theorem 1.2 extends the six-state example to every fixed $b\ge5$.** Over any field with a coefficient code and reader the general decision problem is NP-hard. The restricted language is NP-complete under the following conditions on the supplied train.

- There are more than 14 axes, each of dimension $b-3$.
- Each internal bond has dimension $b+1$. The cut after the first 14 axes has rank $b+1$.
- Every slice is zero-one with at most one 1 per row.

The reordered train may use arbitrary cores over the field. Section 8.3 verifies the restricted language with a finite-state cut test whose acceptance table may depend on the field.

A single polynomial-time many-one reduction from unary 3-Partition proves hardness for both languages (§8.2). It always prints a train satisfying the input restrictions, with at most linear output length. Only the coefficient words for zero and one depend on the field and code. For each source string, the output train admits an optimal order common to all fields. Any packing gives such an order of width $b$. If no packing exists, the supplied order is optimal with width $b+1$.

## Finding an order

The supplied order suffices at width one. At width two we search one interval, and at width three we try endpoints in each component. Section 3.2 outlines the proof for width four. We work backwards from a target set of axes. If single-axis projection fails and there are at least 177 selected maximal blocks, we can rule out a path or choose one block to delete. **Any successful shorter path can then be repaired.** This lets each table row store just one successful path or a failure.

**Theorem 1.3** gives search tables over any field for `1 ≤ b ≤ 4`. A branching target can be described by at most 176 block representatives and three more axes per side to witness the rank. This gives `182 = 176 + 2·3` slots in a full interval. Two axes per side suffice in a saved interval, giving `180 = 176 + 2·2`. For `d` axes put `B_e(d) = 1 + d(1 + d(d+1)^e)` and `R(d) = B_182(d) + max(0, 4d−6) B_180(d)`. The tables have at most `R(d)` rows across all components. Once the rules are fixed, at most `R(d)(72d(d+1)+1)(3d+1)` cut queries on the padded train suffice. This excludes selecting rules and preparing their lists.

**Machine time (§9).** For the fields of Theorem 1.1 the full computation takes polynomial time, including constructing the component trains, selecting rules and running auxiliary tests. The machine can revisit targets and try extra words. For each gap of one shorter word, the tables try at most 72 repairs, pairing slots of the same type. With the required smaller intervals solved, the machine tries all pairs including duplicates and reversals, at most 735 per gap for a two-dimensional algebra and 900 for a three-dimensional algebra.

## Testing an order and writing the train

For every fixed `b ≥ 1` in Theorem 1.1 a deterministic polynomial-time multitape Turing machine tests a proposed order and on success writes an exact train with every bond minimal in that order. The permutation alone certifies membership in NP. Its framed unary list code `p` takes `d²` bits for `d` axes.

On success the word is `1y` for a supplied order, or `1D(p)y` when returning the order too. Here `D` is the delimiter of §8.2. Decoding the train code `y` preserves the bonds and recovers the tensor with its axes permuted. Failure, including malformed train strings or invalid permutations, gives the empty word.

The machine computes each core from the two adjacent cuts. It finds the physical indices of a nonsingular minor at a given cut of positive rank and evaluates tensor entries in polynomial time. Both cores beside the same cut use the identical prefix list to recover their common basis. A separate verifier can check success from local linear identities without computing a basis. It allows arbitrary proposed rows. Choosing bases of reachable rows gives short certificates.

Proposition 7.4 counts field operations and zero tests for reconstruction over any field. Its procedure stores samples that the machine may recompute for each output entry. With the codes of the proposition, the train it constructs has length at most quadratic in the input bit length over the rationals and linear over a fixed finite field.

## Guide to the formal statements

Cslib Frontier proves NP membership and NP-hardness for unary 3-Partition in Lean. [Unary.lean](machine/TTOrderMachine/Unary.lean) proves polynomial-time reductions in both directions between the library’s encoding and the paper’s bit-string encoding. These reductions transfer both results to the paper’s language. [Hard.lean](machine/TTOrderMachine/Hard.lean) then proves NP-hardness of axis ordering at every fixed target width of at least five.

[Dichotomy.lean](machine/TTOrderMachine/Dichotomy.lean) states the classification for every fixed positive target, including search and output through width four. [TestOrder.lean](machine/TTOrderMachine/TestOrder.lean) tests a proposed order, and [Permutation.lean](machine/TTOrderMachine/Permutation.lean) gives the permutation-only certificate. [Reconstruct.lean](machine/TTOrderMachine/Reconstruct.lean) writes the train with minimal bonds. [Transducer.lean](machine/TTOrderMachine/Transducer.lean) combines this reconstruction with a polynomial-time map on all strings that returns a successful order on every yes instance. It supplies the order at width one. [Low.lean](machine/TTOrderMachine/Low.lean) completes the search and reconstruction at widths two and three.

[General.lean](machine/TTOrderMachine/General.lean) uses the local equations to establish NP membership and NP-completeness independently. [Complete.lean](machine/TTOrderMachine/Complete.lean) states Theorem 1.2 as `TTOrder.saving_one_state` for `b = 5 + t` over any field with a code and reader. [Paper.lean](TTOrder/Paper.lean) contains the search theorem and the rank gap `uniform_rank_gap` for the reduction.

### Independent comparison of the decision problem

The [Palomar metadata](machine/formalization.yaml) describes the decision part of Theorem 1.1. The statement defines P, NP and polynomial-time many-one completeness using the deterministic multitape machines of CSLib. The solution proves equivalence to the complexity classes in Cslib Frontier.

[comparator.json](machine/comparator.json) pairs [Challenge.lean](machine/TTOrderReview/Challenge.lean) and [Solution.lean](machine/TTOrderReview/Solution.lean). The challenge defines the tensor, encoding, cut ranks and general decision language without importing project definitions. Its single intentional `sorry` marks `TTOrderReview.fixed_width_dichotomy`. The solution proves that statement with no holes. It covers NP membership at every fixed positive bound, membership in P through width four and NP-completeness from width five, over the rationals and all fixed finite fields with nonempty prefix-free coefficient words. The project proofs also cover the output guarantee and Theorem 1.2.

### Results by section

The theorem names below are relative to their file namespaces.

| Paper | Lean source and scope |
| --- | --- |
| Theorem 1.1, dichotomy | [All fixed widths](machine/TTOrderMachine/Dichotomy.lean), `TTOrder.fixed_width_dichotomy`, `fixed_small_in_p`, `rational_four`, `finite_four`. |
| §1, Given an order, and §9.2 | [Specified order and width one](machine/TTOrderMachine/TestOrder.lean), `rational_given_mem_P`, `finite_given_mem_P`, `rational_one_mem_P`, `finite_one_mem_P`. [Witness](machine/TTOrderMachine/Permutation.lean), `position_length`, `rational_permutation`, `finite_permutation`. |
| Theorem 1.1 and §9.2, output | [Given an order](machine/TTOrderMachine/Reconstruct.lean), `build_time`, `build_none`, `build_spec`, `rational_reconstruction`, `finite_reconstruction`. [Order and train](machine/TTOrderMachine/Transducer.lean), `solves`, `identity_order`, `rational_one`, `finite_one`. |
| Theorem 1.1, widths two and three | [Search and output](machine/TTOrderMachine/Low.lean), `search_two`, `search_three`, `rational_two`, `finite_two`, `rational_three`, `finite_three`. |
| Theorem 1.1, general inputs | [Membership and completeness](machine/TTOrderMachine/General.lean), `rational_mem_NP`, `finite_mem_NP`, `rational_npComplete`, `finite_npComplete`. [Reduction on bit strings](machine/TTOrderMachine/Hard.lean), `hardMap_time`, `hardMap_eq`, `hardMap_iff`, `hard_of_three_partition`. |
| Theorem 1.2, Saving one state | [Combined statement](machine/TTOrderMachine/Complete.lean), `TTOrder.saving_one_state`, `restricted_mem_NP`, `restricted_npComplete`. [Both languages](machine/TTOrderMachine/Restricted.lean), `Supplied`, `restrictedLanguage`, `hardMap_restricted_iff`, `restricted_hard`, `decoded_hardMap`. The same reduction works for both decision languages. |
| Theorem 1.2, common optimal order | [Order from any packing](TTOrder/Clock/Uniform.lean), `packing_order_uniform`, `uniform_gap`. [Tensor](TTOrder/Paper.lean), `uniform_rank_gap`. [Supplied train](TTOrder/Cost/Path/Concrete.lean), `concrete_pad_eval`, `concrete_gap`, `concrete_unary`. For each source string an optimal order of the output axes is chosen before the field. |
| Theorem 1.3 | [Orders](TTOrder/Basic.lean) and [paths](TTOrder/Walk.lean). [Paper](TTOrder/Paper.lean), `TTOrder.search_through_four`. [Answer](TTOrder/Cost/Encoding/Answer.lean), `search_tables`. [Global](TTOrder/Upper/Search/Global.lean) sums the rows using superadditivity. [Small](TTOrder/Upper/Small.lean) transfers orders back to the base field. For a nonempty axis type, the answer includes a successful order or certifies failure. The zero case is separate. [Search](TTOrder/Upper/Search.lean) combines the component orders. |
| §2 | [Sparse sums](TTOrder/Cost/Oracle/Sparse/Determinant.lean), `sparse_det`. [Oracle](TTOrder/Cost/Oracle/Work.lean), `compressed_threshold`, `row_pivot`, `trials_bound`. [Reconstruction](TTOrder/TT.lean), `verify_reconstruct`. [Padding](TTOrder/Cost/Padding.lean), `rank_pad`, [padded cores](TTOrder/Cost/PadTrain.lean) and [deterministic rows](TTOrder/Cost/Deterministic.lean). |
| §3 | [Rank gains](TTOrder/Upper/Grid.lean), [cliques](TTOrder/Upper/Components/Clique.lean), [factorization](TTOrder/Upper/Components/Factor.lean), [cut ranks](TTOrder/Upper/Components/Rank.lean), [orders on components](TTOrder/Upper/Components/Paths.lean), [component restrictions](TTOrder/Upper/Restricted.lean), [complementary cuts](TTOrder/Cuts.lean), [projection](TTOrder/Upper/Project.lean), [implications](TTOrder/Upper/Implication.lean), [crossing cuts](TTOrder/Upper/Crossing.lean) and [high intervals](TTOrder/Upper/HighTensor.lean). |
| Proposition 3.5 and Corollary 3.6 | [Shifting ranks](TTOrder/Cost/Low/Shift.lean), `rules`, `walk`, `whole_two`, `endpoints`. [Endpoint pairs](TTOrder/Cost/Low/Pair.lean), `ends`, `join`. [Search](TTOrder/Cost/Low/Order.lean), `Accurate.two`, `Accurate.pair_spec`, `Accurate.three`. |
| §3.2, deletion threshold and counts | [Extraction](TTOrder/Algebra/Extract.lean), `extract_177`. [Rank bound](TTOrder/Algebra/Module.lean), `frozen_budget`. [Paths](TTOrder/Upper/Window/Tensor.lean), `reject`, `after_deletion`. [Branches](TTOrder/Upper/Search/Tensor.lean), `local_rule`, `key_bound`. [Common types](TTOrder/Upper/Repair/Trials.lean), `full_exists`, `trials_bound`. |
| §§4–5 | [Product representation](TTOrder/Algebra/Product.lean), [open blocks](TTOrder/Algebra/Open.lean), [faithful actions](TTOrder/Algebra/Orbit.lean), [uniform families](TTOrder/Algebra/Extract.lean), [frozen groups](TTOrder/Algebra/Module.lean), [change of action](TTOrder/Algebra/Switch.lean) and [example](TTOrder/Algebra/Example.lean). |
| §6 | [Repair](TTOrder/Upper/Repair.lean), `delete_repair`, `repair_at`. Deletion precedes the choice of a shorter path. Any successful shorter path of length `m` gives at most `72(m+1)` trials, one of which succeeds. |
| §7 | [Auxiliary tests](TTOrder/Upper/Auxiliary.lean), [strong sides](TTOrder/Upper/Strong.lean), [interval reuse](TTOrder/Upper/Sides/Reuse.lean), [counting strong sides](TTOrder/Upper/Sides/Laminar.lean), [list comparison](TTOrder/Upper/Search/Choose.lean), [rules](TTOrder/Upper/Search/Rule.lean), [stages](TTOrder/Upper/Search/Stage.lean), [table entries](TTOrder/Upper/Search/Table.lean) and [totals](TTOrder/Upper/Search/Total.lean). Each reached row tests at most `72d(d+1)+1` words of length at most `3d`. |
| §7.1 | [Auxiliary train](TTOrder/Cost/Auxiliary.lean), `assembly`, `solve`. Bounds cover assembly from a given pivot and endpoint data and candidate rows for a single size-three test. |
| §7.2, finding intervals | [Least side](TTOrder/Cost/Prepare/Minimum.lean), `least_spec`. [Crossings and candidates](TTOrder/Cost/Prepare/Survey.lean), `detects`, `recover_side`. [Boundaries](TTOrder/Cost/Prepare/Boundary.lean), `boundary_success`. [Complete list](TTOrder/Cost/Prepare/Catalogue.lean), `catalogue_spec`, `catalogue_cost`. |
| §7.6, small intervals | [Block count and search](TTOrder/Cost/Prepare/Small.lean), `Ready.axes`, `small_of_card`, `Small.solve`, `Small.on_train`. With fewer than 354 axes available to add, the large family rule cannot apply. Once single-axis projection fails, each selected maximal block needs at least two axes. |
| §7.6, rule selection | [Last axis](TTOrder/Cost/Prepare/Last.lean), [growth](TTOrder/Cost/Prepare/Grow.lean), [blocks](TTOrder/Cost/Prepare/Blocks.lean), [rows](TTOrder/Cost/Prepare/Row.lean), `row_tests`. [Coefficient sweeps](TTOrder/Cost/Prepare/ColumnCost.lean), [algebra tests](TTOrder/Cost/Prepare/InspectCost.lean) and [single-component bound](TTOrder/Cost/Prepare/Component.lean), `component_spec`, count arithmetic for the search, excluding index manipulation, character enumeration and construction of auxiliary cores. |
| §§7.4, 7.6 | [Queries in one row](TTOrder/Cost/Program/Row.lean), `entry_eq`, `entry_cost`. [Tables](TTOrder/Cost/Program/Table.lean), `evaluate_eq`, `evaluate_cost`. [All components](TTOrder/Cost/Program/Forest.lean), `all_calls`, `component_eq`. [Total arithmetic for queries](TTOrder/Cost/Program/Evaluation.lean), `serve_eq`, `total`. |
| §7.5 | [Parsing](machine/TTOrderMachine/Parsing.lean), `parse_eq_decode`, `rational_parse_time`, `finite_parse_time`. [Capped header](machine/TTOrderMachine/Parsing/Header.lean), [core lists](machine/TTOrderMachine/Parsing/Body.lean) and [scalar readers](machine/TTOrderMachine/Parsing/Scalar.lean). |
| §7.5 | [Point evaluation](TTOrder/Cost/Point.lean), `eval_eq`, `eval_cost`. [Rational sizes](TTOrder/Cost/Point/Size.lean), `on_bits`, including partial dot products. |
| §7.6 | [Arithmetic costs](TTOrder/Cost/SweepWork/Cost.lean), `test_cost`, `on_bits`. [Complete cuts and adaptive queries](TTOrder/Cost/SweepWork/Cut.lean), `cut_cost`, `play_eq`, `play_cost`. [Size-three test](TTOrder/Cost/SweepWork/Auxiliary.lean), `auxiliary`. |
| §7.6 | [Minors](TTOrder/Cost/Height/Input.lean), `suffix_minor`, `threshold`. [Pivot scans](TTOrder/Cost/Elimination.lean), `on_bits`, `rational_test`. [All intermediate values](TTOrder/Cost/SweepWork.lean), `rational`, `cut_safe`, including candidate generation, elimination and readout. |
| §7.7, Proposition 7.4 | [Minor search](TTOrder/Cost/Recover/Search.lean), `search_spec`. [Core construction](TTOrder/Cost/Recover/Build.lean), `recover`. [Correctness and arithmetic](TTOrder/Cost/Recover/Cost.lean), `recovers_cost`. [Samples and determinants](TTOrder/Cost/Recover/Schedule.lean), `layer_charge`, `last_charge`. |
| §7.7, output | [Rational reconstruction](TTOrder/Cost/Recover.lean), `rational`, `safe`, and [finite-field reconstruction](TTOrder/Cost/Recover/Output.lean), `finite`. [Cramer calculations](TTOrder/Cost/Recover/Height.lean), `quotient_safe`. [Length bounds](TTOrder/Cost/Height.lean), `rational_output`, `finite_output_iff`. The permutation is supplied separately. |
| §8 | [Unary input](TTOrder/Clock/Instance.lean), [separated endpoints](TTOrder/Clock/Separated.lean), [central cuts](TTOrder/Clock/Split.lean), [decoding](TTOrder/Clock/Decode.lean), [encoding](TTOrder/Clock/Encode.lean) and [optimal orders from packings](TTOrder/Clock/Uniform.lean). |
| §8.1 | [Six states](TTOrder/Cost/Path/Register.lean), [endpoint cores](TTOrder/Cost/Path/Ends.lean) and [the padded train](TTOrder/Cost/Path/Concrete.lean). |
| §8.2 | [Record encoding](machine/TTOrderMachine/Records.lean), [unary strings](machine/TTOrderMachine/Unary.lean), [invalid strings](machine/TTOrderMachine/Normalize.lean), [header](machine/TTOrderMachine/Header.lean) and [core words](machine/TTOrderMachine/Tokens.lean). |
| §8.3, Lemma 8.4 | [Cut minors](TTOrder/Cost/Fixed/Rank.lean), [reachable arrays](TTOrder/Cost/Fixed/Walk.lean), [finite-state test](TTOrder/Cost/Fixed/Test.lean), `test_iff`, and [legal orders](TTOrder/Cost/Fixed/Legal.lean), `eligible_iff`. |
| §8.3, verifier | [Alphabet and train](TTOrder/Cost/Fixed/Codec.lean), `pack_image`. [Printing](machine/TTOrderMachine/Pack.lean), `pack_time`. [Polynomial verification](machine/TTOrderMachine/Verify.lean), `eligible_time`. [Witness size](machine/TTOrderMachine/Length.lean), `witness_length`. [Input equality and soundness](machine/TTOrderMachine/Checked.lean), `check_time`, `pack_iff`, `sound`. |
| §9.1, Proposition 9.1 | [Row selection](TTOrder/Cost/RawBasis/Select.lean), `select`, `selected`, `count`, `spans`. [Selection time](machine/TTOrderMachine/RowSelect.lean), `select_time`, using [rational rank](machine/TTOrderMachine/Basis/Rational.lean), `rational_rank_time`, or [finite-field rank](machine/TTOrderMachine/Basis/Finite.lean), `finite_rank_time`. |
| §9.1, cut test | [Coordinates](TTOrder/Cost/RawBasis/Move.lean), `push_eq`. [Spanning](TTOrder/Cost/RawBasis/Correct.lean), `generates`. [Correctness](TTOrder/Cost/RawBasis/Passes.lean), `passes_iff`. [Running time](machine/TTOrderMachine/ScanTime.lean), `rational_passes_time`, `finite_passes_time`. |
| §9.1, extracting a minor | [Labels](TTOrder/Cost/Trace/Basic.lean), `witness`. [Tracking](TTOrder/Cost/Trace/Sound.lean), `tracks`. [Nonzero determinant](TTOrder/Cost/Trace/Minor.lean), `witness_eq`. [Running time](machine/TTOrderMachine/TraceTime.lean), `rational_witness_time`, `finite_witness_time`. |
| §§9.1, 9.6, list lengths | [Framed words](machine/TTOrderMachine/ScanTime/Guard.lean), `RawBasis.framed`, `RawBasis.budget`. [Rows with labels](machine/TTOrderMachine/TraceTime/Guard.lean), `Labelled.allowance`. [Search lists](machine/TTOrderMachine/QueueTime.lean), `Queue.bound`. Each uses `fr(k,h) = k(2h+1)` for at most `k` words of at most `h` bits each. |
| §9.1, point evaluation | [Values and time](machine/TTOrderMachine/FlatPoint.lean), `rational_eq`, `finite_eq`, `rational_time`, `finite_time`. |
| §9.2, order | [Decision from cut tests](TTOrder/Cost/RawBasis/Order.lean), `order_iff`, `width_one`, `supplied`. See also the testing and output statements above. |
| §9.2, adjacent cuts | [Descending search](machine/TTOrderMachine/FindTime.lean), `descend_time`, `descend_spec`. [Individual cores](TTOrder/Cost/FlatBuild/Basic.lean), `core`, `run`. [Tuples](TTOrder/Cost/FlatBuild/Lookup.lean), `materialize`, `xval`, `rightval`. [Coordinates](TTOrder/Cost/FlatBuild/Layer.lean), `component_layer`, `component_last`. |
| §9.2, arithmetic and time | [Cramer solutions](TTOrder/Cost/FlatSolve.lean), `solve_eq`. [Time per solve](machine/TTOrderMachine/FlatSolve.lean), `rational_time`, `finite_time`. [Time for the cores](machine/TTOrderMachine/BuildTime.lean), `component_time`, `core_time`, `run_time`. |
| §9.2, correctness and decoding | [Independent core computations](TTOrder/Cost/FlatBuild/Stream.lean), `run_eq`. [Assembly](TTOrder/Cost/FlatBuild/Assemble.lean), `empty_stream`, `assemble`. [Minimal bonds and reindexing](TTOrder/Cost/FlatBuild.lean), `realizes`, `Represents`, `writes`. |
| §9.3, Lemma 9.2 | [Minor coordinates](TTOrder/Cost/Local/Action.lean), `point_readout`. [Local equations](TTOrder/Cost/Local/Chain.lean), `certified_sound`, `chain_exists`, `certified_iff`. [Sizes](TTOrder/Cost/Local/Size.lean), `short_rational`, `rational_on_bits`, `on_bits`. |
| §9.3, certificates | [Core lists](TTOrder/Cost/Flat/Decode.lean), `decode_iff`. [Verifier](TTOrder/Cost/Local/Raw.lean), `check`. [Soundness](TTOrder/Cost/Local/Sound.lean), `check_sound`. [Completeness](TTOrder/Cost/Local/Complete.lean), `rational_full`, `field_full`. |
| §9.3, machines | [Core dimensions and encoding](machine/TTOrderMachine/Flat.lean), [rational words](machine/TTOrderMachine/Flat/Rational.lean), [lengths](machine/TTOrderMachine/LocalLength.lean), `rational_length`, `finite_length`, and [polynomial time](machine/TTOrderMachine/LocalTime.lean), `rational_check_time`, `finite_check_time`. |
| §9.4, Proposition 9.3 | [Six grid elements](TTOrder/Cost/Six.lean), `finite_grid`, `eval`, `bonds`, `order`. [Sparse choices](TTOrder/Cost/Partial/Menu.lean), `chosen`. [Update](TTOrder/Cost/Partial/Action.lean), `push_eq`. [Correctness](TTOrder/Cost/Partial/Sound.lean), `captures`. [Threshold](TTOrder/Cost/Partial/Check.lean), `rational_size`, `check_iff`. |
| §9.4, capped ranks | [Time for a sweep](machine/TTOrderMachine/PartialTime/Sweep.lean), `sweep_time`. [Grid tests](machine/TTOrderMachine/PartialTime.lean), `check_time`, `rational_time`, `finite_time`. [Capped generic partial rank](machine/TTOrderMachine/Partial.lean), `rational`, `finite`, `Probe.scan_time`, `Probe.scan_eq`, `probes_finite`. |
| §9.4, partial-cut pivots | [Labelled sweep](TTOrder/Cost/FlatPivot/Trace.lean), `tracks`. [Size bound](machine/TTOrderMachine/FlatPivot/Guard.lean), `keep_guard`. [Label search](machine/TTOrderMachine/FlatPivot/Travel.lean), `witness_time`. [Pivots under extension](machine/TTOrderMachine/FlatPivot.lean), `Extractor.extended`, `overRat`, `overFinite`. |
| §9.4, high intervals | [Simulation](TTOrder/Cost/FlatHigh.lean), `solve_key`, `solve_correct`. [State length](machine/TTOrderMachine/FlatHigh/Size.lean), `tick_size`, `phase_size`. [Bounded loops](machine/TTOrderMachine/FlatHigh.lean), `solve_time`. [Endpoint enumeration](machine/TTOrderMachine/LowTime.lean), `Fast.direct_time`, `Fast.choose_time`. |
| §9.4, components | [Partition and local search](machine/TTOrderMachine/Components.lean), `partition_time`, `partition_eq`, `parts_spec`, `zero_iff`, `LocalSearch`, `searchable`. The component routine receives the input string and the axes of one component in supplied order. |
| §9.4, changing the target | [Padded cores](TTOrder/Cost/FlatPad.lean), `run_eq`, `fits`. [Time](machine/TTOrderMachine/FlatPad/Data.lean), `run_time`. [Padding on strings](machine/TTOrderMachine/FlatPad.lean), `padBits_time`, `padBits_decode`, `language_iff`, `given_iff`, `reduction`, `searchable_of_le`, `solvable_of_four`. The last implication takes a width-four order search as a hypothesis. |
| §9.4, encoding a component | [Contraction](TTOrder/Cost/FlatFactor/Basic.lean), [entry sizes](TTOrder/Cost/FlatFactor/Height.lean), [renaming](TTOrder/Cost/FlatFactor.lean), `Reencoded.connected`, `restore_eq`. [Time and transfer](machine/TTOrderMachine/FlatFactor.lean), `contract_time`, `contract_spec`, `transfer`. |
| §9.5, intervals and blocks | [Listing intervals](TTOrder/Cost/FlatBook.lean), `entries_correct`, [time](machine/TTOrderMachine/FlatBook.lean), `entries_time`. [Maximal blocks](TTOrder/Cost/FlatGrow.lean), `family_key`, [growth](machine/TTOrderMachine/FlatGrow/Witness.lean), `grow_time`, [time](machine/TTOrderMachine/FlatGrow.lean), `family_time`. |
| §9.5, coefficient spaces | [Computation](TTOrder/Cost/FlatChannels/Extract.lean), `space_eq`, [heights](TTOrder/Cost/FlatChannels/Height.lean), `rational_size`, [scalar extension](TTOrder/Cost/FlatChannels.lean), `space_map`, [machines](machine/TTOrderMachine/FlatChannels.lean), `Provider.extended`, `overRat`, `overFinite`. |
| §9.5, uniform family | [Selection criterion](TTOrder/Cost/Prepare/Uniform.lean), `Exact.uniform`. [Algebra tests](TTOrder/Cost/FlatAlgebra.lean), `inspect_exact`. [Selection](TTOrder/Cost/FlatSelect.lean), `uniform`. [Matrix operations](machine/TTOrderMachine/FlatAlgebra.lean) and [selection time](machine/TTOrderMachine/FlatSelect.lean), `run_time`. |
| §9.5, Proposition 9.4 | [Two-dimensional algebras](TTOrder/Cost/Characters/Chart.lean), `exists_site`, `resolve`, `of_root`. [Quadratic equations](TTOrder/Cost/Characters/Roots.lean), `finite_exact`, `rational_exact`. [Character records](TTOrder/Cost/Characters/Records.lean), `records_perm`, `records_length`. [Enumeration and evaluation](machine/TTOrderMachine/Characters.lean), `rational_records_time`, `finite_records_time`, `rational_read_time`, `finite_read_time`, for fixed matrix size and a supplied spanning list. |
| §9.5, characters and actions | [Rational functions](TTOrder/Cost/FlatChars.lean), `closed_ratFunc`. [Character values](machine/TTOrderMachine/FlatChars.lean). [Endpoint maps](TTOrder/Cost/FlatRealize.lean), `regular3_spec`, `plus2_spec`, and [time](machine/TTOrderMachine/FlatRealize.lean), `regular3_time`, `plus2_time`. |
| §9.5, auxiliary search | [Ranks](TTOrder/Cost/FlatAux/Rank.lean), [correctness](TTOrder/Cost/FlatAux.lean), `solve_correct`, and [time](machine/TTOrderMachine/FlatAux.lean), `solve_time`. [Field choices](machine/TTOrderMachine/Resolve/Fields.lean), `ofRat`, `ofFinite`. |
| §9.6, deletion and repair | [Success flags](TTOrder/Cost/Queue/Rows.lean), `rated_two`, `rated_three`. [Selection and candidates](TTOrder/Cost/Queue/Rating.lean), `Rated.score_eq`, `pool`, `fill`. [Candidate count](TTOrder/Cost/Queue/Budget.lean), `Rated.proposals`. [Repair](TTOrder/Cost/Queue/Restore.lean), `Rated.instruction`, and [time](machine/TTOrderMachine/RatingTime.lean), `RowFast.fill_time`. |
| §9.6, intervals | [Targets](TTOrder/Cost/Queue/Keys.lean), `all_keys`. [Saved words](TTOrder/Cost/Queue/Search.lean), `bank`, `complete`. [Catalogue](TTOrder/Cost/Queue/Engine.lean), `Runs.stored`, `Runs.answer`. [List bounds and time](machine/TTOrderMachine/QueueTime.lean), `trim_eq`, `Fast.out`, and [all passes](machine/TTOrderMachine/EngineTime.lean). |
| §9.6, width four | [Reading block data](machine/TTOrderMachine/Resolve/Access.lean), [rules](machine/TTOrderMachine/Resolve/Apply.lean), `Supplies.rated`, `Supplies.result`, [time](machine/TTOrderMachine/Resolve/Time.lean), [assembly](machine/TTOrderMachine/AssembleTime.lean) and [connected inputs](machine/TTOrderMachine/Resolve/Proof.lean), `resolves`, `connected`. |

For the encoded version, [Input](TTOrder/Cost/Encoding/Input.lean) checks the dimensions, recovers the train and rejects noncanonical input. [Order](TTOrder/Cost/Encoding/Order.lean) verifies renaming to the supplied order. [Answer](TTOrder/Cost/Encoding/Answer.lean), `Encoding.Input.on_bits`, gives the same row bound with input length in place of axis count. [Scalars](TTOrder/Cost/Encoding/Scalars.lean) supplies concrete readers for rational numbers and finite alphabets.

## Reproduce the checks

Use Lean 4.37.1 and the dependencies pinned in `lake-manifest.json`. From a fresh checkout run

```sh
lake exe cache get $(grep -rh '^public import Mathlib\.' TTOrder/ | awk '{print $3}' | sort -u)
lake build TTOrder
lake env lean checks/Verify.lean
```

The parser, polynomial-time algorithms, reductions and verifiers use a second Lake package under [machine](machine/lakefile.toml). Its [manifest](machine/lake-manifest.json) pins [Cslib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5) and [Cslib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603). The machine audit also checks `Cslib.Complexity.ThreePartition_npComplete_unary`. From the repository root run

```sh
cd machine
lake build TTOrderMachine
lake env lean Audit.lean
```

Both audits print theorem statements and their transitive axiom dependencies.

On Linux with Bash, after building both packages, run [the replay script](checks/replay.sh) from the repository root in a trusted checkout.

```sh
bash checks/replay.sh
```

The script generates local exports and rechecks the dependencies of the audited project declarations with `con-ron --verified`. It compares the general decision theorem in the challenge and solution using both Comparator with Lean's default kernel and `con-ron --verified --compare`.

To build the comparison directly, run `lake build TTOrderReview.Challenge TTOrderReview.Solution` in `machine/`. The [manual preflight](.github/workflows/palomar-preflight.yml) uses this subproject and `machine/comparator.json`.

The paper is self-contained TeX. To reproduce the PDF with the same TeX installation, run the following in a temporary directory containing a copy of `paper/main.tex`.

```sh
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

This preprint and the Lean development were prepared with AI assistance.

## Licences

The original code is licensed under [Apache-2.0](LICENSE). The [preprint and its TeX source](https://doi.org/10.5281/zenodo.25687212) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party dependencies retain their respective licences.
