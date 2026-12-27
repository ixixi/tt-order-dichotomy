# Search Tables and Uniform Rank Gaps for Tensor-Train Axis Orders

[Working paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean declarations and axiom checks](checks/Verify.lean)

A tensor train lists its axes in one order. Can a permutation reduce the largest bond while representing exactly the same tensor? We measure an order by the maximum rank across its nontrivial prefix cuts. The two main results concern arbitrary coefficient fields.

* **Widths one through four.** The search tables return an order precisely when one exists. In that order the tensor admits a train of the required width over the original field. For `d` axes in total, put `B_e(d) = 1 + d(1 + d(d+1)^e)`. Across all components, the root and interior tables together have at most `R(d) = B_182(d) + max(0, 4d−6) B_180(d)` reached rows. The count includes failures.
* **Every target width b ≥ 5.** An explicit train encodes an indexed 3-Partition instance. Its supplied order attains rank and bond dimension `b+1` at cut 14. Its optimum is `b` for a positive instance and `b+1` otherwise. One optimal order works over all fields. At every threshold the cores are zero-one, with at most one 1 per row of each slice. The physical dimension is `b−3`, hence binary at five.

The row count excludes the work of constructing the tables and the auxiliary rank tests. The Lean proofs use noncomputable choices, including choices of spanning rows. The bit complexity of search, verification and the encoding transformation remains under study.

## Guide to the formal statements

[Paper.lean](TTOrder/Paper.lean) collects the main statements. `TTOrder.search_through_four` proves that tables of the stated size exist and that every admissible table gives a correct answer. `TTOrder.uniform_rank_gap` quantifies the optimal order before the field and uses `b = 5 + t`.

The references below give the main entry points. A theorem name in the table is relative to the namespace of its file.

| Paper | Lean source and scope |
| --- | --- |
| Theorem 1.1 | [Answer](TTOrder/Cost/Encoding/Answer.lean), `search_tables`. [Global](TTOrder/Upper/Search/Global.lean) sums the rows using superadditivity. [Small](TTOrder/Upper/Small.lean) transfers orders back to the base field. For a nonempty axis type, the answer includes a successful order or certifies failure. The zero case is separate. [Search](TTOrder/Upper/Search.lean) combines the component orders. |
| Theorem 1.2 | [Gap](TTOrder/Clock/Gap.lean), `gap_five_six`, `inputTT_pad_gap`, `unary_train_reduction`. [Uniform](TTOrder/Clock/Uniform.lean), `uniform_gap`, `packing_order_uniform`, `deterministic_input`. The train is defined independently of the packing. |
| §2 | [Oracle](TTOrder/Cost/Oracle/Work.lean), `compressed_threshold`, `row_pivot`, `trials_bound`. [Reconstruction](TTOrder/TT.lean), `verify_reconstruct`. [Padding](TTOrder/Cost/Padding.lean), `rank_pad`, [padded cores](TTOrder/Cost/PadTrain.lean) and [deterministic rows](TTOrder/Cost/Deterministic.lean). |
| §3 | [Rank gains](TTOrder/Upper/Grid.lean), [component restrictions](TTOrder/Upper/Restricted.lean), [implications](TTOrder/Upper/Implication.lean), [crossing cuts](TTOrder/Upper/Crossing.lean) and [high intervals](TTOrder/Upper/HighTensor.lean). |
| §§4–5 | [Product representation](TTOrder/Algebra/Product.lean), [open blocks](TTOrder/Algebra/Open.lean), [faithful actions](TTOrder/Algebra/Orbit.lean), [uniform families](TTOrder/Algebra/Extract.lean), [frozen groups](TTOrder/Algebra/Module.lean), [change of action](TTOrder/Algebra/Switch.lean) and [example](TTOrder/Algebra/Example.lean). |
| §6 | [Repair](TTOrder/Upper/Repair.lean), `delete_repair`, `repair_at`. Deletion precedes the choice of a shorter path. Any successful shorter path of length `m` gives at most `72(m+1)` trials, one of which succeeds. |
| §7 | [Auxiliary tests](TTOrder/Upper/Auxiliary.lean), [interval reuse](TTOrder/Upper/Strong.lean), [list comparison](TTOrder/Upper/Search/Choose.lean), [rules](TTOrder/Upper/Search/Rule.lean), [stages](TTOrder/Upper/Search/Stage.lean), [table entries](TTOrder/Upper/Search/Table.lean) and [totals](TTOrder/Upper/Search/Total.lean). Each reached row tests at most `72d(d+1)+1` words of length at most `3d`. |
| §8 | [Unary input](TTOrder/Clock/Instance.lean), [separated endpoints](TTOrder/Clock/Separated.lean), [central cuts](TTOrder/Clock/Split.lean), [decoding](TTOrder/Clock/Decode.lean), [encoding](TTOrder/Clock/Encode.lean) and [input cores](TTOrder/Clock/Input.lean). |

For the encoded version, [Input](TTOrder/Cost/Encoding/Input.lean) checks the dimensions, recovers the train and rejects noncanonical input. [Order](TTOrder/Cost/Encoding/Order.lean) verifies renaming to the supplied order. [Answer](TTOrder/Cost/Encoding/Answer.lean), `Encoding.Input.on_bits`, gives the same row bound with input length in place of axis count. [Scalars](TTOrder/Cost/Encoding/Scalars.lean) supplies concrete readers for rational numbers and finite alphabets.

## Reproduce the checks

Use Lean 4.37.1 and the dependencies pinned in `lake-manifest.json`. From a fresh checkout run

```sh
lake exe cache get $(grep -rh '^public import Mathlib\.' TTOrder/ | awk '{print $3}' | sort -u)
lake build TTOrder
lake env lean checks/Verify.lean
```

The audit prints the theorem statements and their transitive axiom dependencies. The accepted set consists of `propext`, `Classical.choice` and `Quot.sound`.

The paper is self-contained TeX. To reproduce the PDF with the same TeX installation, run the following in a temporary directory containing a copy of `paper/main.tex`.

```sh
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1
done
```

This working draft and the Lean development were prepared with AI assistance.
