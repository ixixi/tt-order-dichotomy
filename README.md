# NP-Completeness of Tensor-Train Axis Ordering for Fixed Width Bounds of Five or More

[Working paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean audit](checks/Verify.lean) · [Machine audit](machine/Audit.lean)

Given the cores of an exact tensor train, can we permute its axes so that the same tensor has a train of width at most `b`? Equivalently, every nontrivial prefix of the new order must have matrix rank at most `b` across its cut. The input train may have arbitrary positive dimensions and bonds.

* **General inputs.** Over the rationals with the paper's binary code or any fixed finite field with a coefficient code and reader, the problem is in NP for each fixed `b ≥ 1` and NP-complete for each fixed `b ≥ 5`. The witness gives an order and local linear identities certifying that every minor of size `b+1` vanishes at every prefix. The verifier checks the identities and the input bits. Its soundness allows arbitrary proposed rows. Choosing bases of reachable rows gives short certificates.
* **Saving one state.** Over any field with a coefficient code and reader the problem is NP-hard for each fixed `b ≥ 5`. It is NP-complete even as a separate language restricted to supplied trains with more than 14 axes, physical dimensions `b−3`, deterministic zero-one cores, all internal bonds `b+1` and rank `b+1` after axis 14. Each supplied slice has at most one 1 per row. The new cores may be arbitrary. A finite-state test whose acceptance table may depend on the field verifies the cuts.
* **The reduction.** A single polynomial-time map from unary 3-Partition proves both hardness results. Its output length is at most linear. The optimum is `b` for a yes instance and `b+1` otherwise. For each instance the same cores work over every field, and some order is optimal over all fields. The reduction prints only the train, using the chosen coefficient words for zero and one.
* **Widths one through four.** Over any field the tables return an order exactly when one exists. For `d` axes put `B_e(d) = 1 + d(1 + d(d+1)^e)` and `R(d) = B_182(d) + max(0, 4d−6) B_180(d)`. Once the rules are fixed, all tables together use at most `R(d)` reached rows including failures, and at most `R(d)(72d(d+1)+1)(3d+1)` cut queries on the padded train. This excludes selecting rules and preparing their lists. Total search time remains open.

The input format can be parsed in polynomial time over the rationals and fixed finite fields with the codes of the general NP result. Given a successful order at any fixed positive target, we construct an exact train minimizing all bonds in that order. We count the arithmetic for finding minors, sampling entries and computing the cores. The output length is at most quadratic over the rationals and linear over a fixed finite field with the listing code of §7.5.

## Guide to the formal statements

[General.lean](machine/TTOrderMachine/General.lean) proves NP membership and NP-completeness on arbitrary input trains over the rationals and finite fields. [Complete.lean](machine/TTOrderMachine/Complete.lean) covers the restricted language over any field with a code and reader. [Paper.lean](TTOrder/Paper.lean) contains the search theorem and a separate mathematical realization of the rank gap.

The theorem names below are relative to their file namespaces.

| Paper | Lean source and scope |
| --- | --- |
| Theorem 1.1, general inputs | [Membership and completeness](machine/TTOrderMachine/General.lean), `rational_mem_NP`, `finite_mem_NP`, `rational_npComplete`, `finite_npComplete`. [Reduction on bit strings](machine/TTOrderMachine/Hard.lean), `hardMap_time`, `hardMap_eq`, `hardMap_iff`, `hard_of_three_partition`. |
| Theorem 1.1, restricted inputs | [Decoded output](machine/TTOrderMachine/Restricted.lean), `decoded_hardMap`, `restricted_hard`. [Completeness](machine/TTOrderMachine/Complete.lean), `restricted_mem_NP`, `restricted_npComplete`. [Supplied train](TTOrder/Cost/Path/Concrete.lean), `concrete_gap`, `concrete_unary`, with `b = 5 + t`. |
| Theorem 1.2 | [Paper](TTOrder/Paper.lean), `TTOrder.search_through_four`. [Answer](TTOrder/Cost/Encoding/Answer.lean), `search_tables`. [Global](TTOrder/Upper/Search/Global.lean) sums the rows using superadditivity. [Small](TTOrder/Upper/Small.lean) transfers orders back to the base field. For a nonempty axis type, the answer includes a successful order or certifies failure. The zero case is separate. [Search](TTOrder/Upper/Search.lean) combines the component orders. |
| §2 | [Oracle](TTOrder/Cost/Oracle/Work.lean), `compressed_threshold`, `row_pivot`, `trials_bound`. [Reconstruction](TTOrder/TT.lean), `verify_reconstruct`. [Padding](TTOrder/Cost/Padding.lean), `rank_pad`, [padded cores](TTOrder/Cost/PadTrain.lean) and [deterministic rows](TTOrder/Cost/Deterministic.lean). |
| §3 | [Rank gains](TTOrder/Upper/Grid.lean), [component restrictions](TTOrder/Upper/Restricted.lean), [implications](TTOrder/Upper/Implication.lean), [crossing cuts](TTOrder/Upper/Crossing.lean) and [high intervals](TTOrder/Upper/HighTensor.lean). |
| §§4–5 | [Product representation](TTOrder/Algebra/Product.lean), [open blocks](TTOrder/Algebra/Open.lean), [faithful actions](TTOrder/Algebra/Orbit.lean), [uniform families](TTOrder/Algebra/Extract.lean), [frozen groups](TTOrder/Algebra/Module.lean), [change of action](TTOrder/Algebra/Switch.lean) and [example](TTOrder/Algebra/Example.lean). |
| §6 | [Repair](TTOrder/Upper/Repair.lean), `delete_repair`, `repair_at`. Deletion precedes the choice of a shorter path. Any successful shorter path of length `m` gives at most `72(m+1)` trials, one of which succeeds. |
| §7 | [Auxiliary tests](TTOrder/Upper/Auxiliary.lean), [interval reuse](TTOrder/Upper/Strong.lean), [list comparison](TTOrder/Upper/Search/Choose.lean), [rules](TTOrder/Upper/Search/Rule.lean), [stages](TTOrder/Upper/Search/Stage.lean), [table entries](TTOrder/Upper/Search/Table.lean) and [totals](TTOrder/Upper/Search/Total.lean). Each reached row tests at most `72d(d+1)+1` words of length at most `3d`. |
| §7.1 | [Auxiliary train](TTOrder/Cost/Auxiliary.lean), `assembly`, `solve`. Bounds cover assembly from a given pivot and endpoint data and candidate rows for a single size-three test. |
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
| §9.1, Lemma 9.1 | [Minor coordinates](TTOrder/Cost/Local/Action.lean), `point_readout`. [Local equations](TTOrder/Cost/Local/Chain.lean), `certified_sound`, `chain_exists`, `certified_iff`. [Sizes](TTOrder/Cost/Local/Size.lean), `short_rational`, `rational_on_bits`, `on_bits`. |
| §9.2, certificates | [Core lists](TTOrder/Cost/Flat/Decode.lean), `decode_iff`. [Verifier](TTOrder/Cost/Local/Raw.lean), `check`. [Soundness](TTOrder/Cost/Local/Sound.lean), `check_sound`. [Completeness](TTOrder/Cost/Local/Complete.lean), `rational_full`, `field_full`. |
| §9.2, machines | [Core dimensions and encoding](machine/TTOrderMachine/Flat.lean), [rational words](machine/TTOrderMachine/Flat/Rational.lean), [lengths](machine/TTOrderMachine/LocalLength.lean), `rational_length`, `finite_length`, and [polynomial time](machine/TTOrderMachine/LocalTime.lean), `rational_check_time`, `finite_check_time`. |

For the encoded version, [Input](TTOrder/Cost/Encoding/Input.lean) checks the dimensions, recovers the train and rejects noncanonical input. [Order](TTOrder/Cost/Encoding/Order.lean) verifies renaming to the supplied order. [Answer](TTOrder/Cost/Encoding/Answer.lean), `Encoding.Input.on_bits`, gives the same row bound with input length in place of axis count. [Scalars](TTOrder/Cost/Encoding/Scalars.lean) supplies concrete readers for rational numbers and finite alphabets.

## Reproduce the checks

Use Lean 4.37.1 and the dependencies pinned in `lake-manifest.json`. From a fresh checkout run

```sh
lake exe cache get $(grep -rh '^public import Mathlib\.' TTOrder/ | awk '{print $3}' | sort -u)
lake build TTOrder
lake env lean checks/Verify.lean
```

The parser, polynomial-time reductions and both verifiers use a second Lake package under [machine](machine/lakefile.toml). Its [manifest](machine/lake-manifest.json) pins [Cslib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5) and [Cslib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603). The starting point is `Cslib.Complexity.ThreePartition_npComplete_unary`. From the repository root run

```sh
cd machine
lake build TTOrderMachine
lake env lean Audit.lean
```

Both audits print theorem statements and their transitive axiom dependencies. The accepted set consists of `propext`, `Classical.choice` and `Quot.sound`.

The paper is self-contained TeX. To reproduce the PDF with the same TeX installation, run the following in a temporary directory containing a copy of `paper/main.tex`.

```sh
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

This working draft and the Lean development were prepared with AI assistance.
