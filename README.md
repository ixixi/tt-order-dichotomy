# NP-Hardness and Search Tables for Tensor-Train Axis Orders

[Working paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean audit](checks/Verify.lean) · [Machine audit](machine/Audit.lean)

Can a binary tensor train be reordered so that its largest bond goes from six to five? This is NP-hard even when the supplied cores are deterministic and use only zero and one. We measure an order by the largest matrix rank across its nontrivial prefix cuts.

* **Every fixed target b ≥ 5.** Fix a field with a coefficient code and a reader. The language of bit strings encoding trains admitting width at most `b` is NP-hard. The same holds if membership also requires more than 14 axes, physical dimensions `b−3`, deterministic zero-one cores, all internal bonds `b+1` and rank `b+1` after axis 14. Each row of each supplied slice has at most one 1. The polynomial-time reduction from unary 3-Partition has at most linear output length. Its optimum is `b` for a yes instance and `b+1` otherwise. The cores and an optimal order are common to all fields. The output bits depend on the two chosen coefficient words.
* **Widths one through four.** The search tables return an order precisely when one exists. In that order the tensor admits a train of the required width over the original field. For `d` axes in total, put `B_e(d) = 1 + d(1 + d(d+1)^e)`. Across all components, the root and interior tables together have at most `R(d) = B_182(d) + max(0, 4d−6) B_180(d)` reached rows. The count includes failures.

For any successful permutation and any fixed positive target, we also bound the length of an exact train that minimizes every bond in that order. The bound is quadratic over the rationals and linear over a fixed finite field.

The row count excludes the work of selecting the rules and performing the auxiliary tests. Several arguments use noncomputable choices, including choices of spanning rows. The proofs give no total running time for search or verification on encoded trains.

## Guide to the formal statements

[Restricted.lean](machine/TTOrderMachine/Restricted.lean) states the restrictions directly on the decoded output of the machine. [Hard.lean](machine/TTOrderMachine/Hard.lean) proves polynomial time and hardness for the general language on the same bit strings. [Paper.lean](TTOrder/Paper.lean) contains the search theorem and a separate mathematical realization of the rank gap.

The references below give the main entry points. A theorem name in the table is relative to the namespace of its file.

| Paper | Lean source and scope |
| --- | --- |
| Theorem 1.1 | [General language](machine/TTOrderMachine/Hard.lean), `hardMap_time`, `hardMap_eq`, `hardMap_iff`, `hard_of_three_partition`. [Restricted language](machine/TTOrderMachine/Restricted.lean), `decoded_hardMap`, `restricted_hard`. [Supplied train](TTOrder/Cost/Path/Concrete.lean), `concrete_gap`, `concrete_unary`, with `b = 5 + t`. |
| Theorem 1.2 | [Paper](TTOrder/Paper.lean), `TTOrder.search_through_four`. [Answer](TTOrder/Cost/Encoding/Answer.lean), `search_tables`. [Global](TTOrder/Upper/Search/Global.lean) sums the rows using superadditivity. [Small](TTOrder/Upper/Small.lean) transfers orders back to the base field. For a nonempty axis type, the answer includes a successful order or certifies failure. The zero case is separate. [Search](TTOrder/Upper/Search.lean) combines the component orders. |
| §2 | [Oracle](TTOrder/Cost/Oracle/Work.lean), `compressed_threshold`, `row_pivot`, `trials_bound`. [Reconstruction](TTOrder/TT.lean), `verify_reconstruct`. [Padding](TTOrder/Cost/Padding.lean), `rank_pad`, [padded cores](TTOrder/Cost/PadTrain.lean) and [deterministic rows](TTOrder/Cost/Deterministic.lean). |
| §3 | [Rank gains](TTOrder/Upper/Grid.lean), [component restrictions](TTOrder/Upper/Restricted.lean), [implications](TTOrder/Upper/Implication.lean), [crossing cuts](TTOrder/Upper/Crossing.lean) and [high intervals](TTOrder/Upper/HighTensor.lean). |
| §§4–5 | [Product representation](TTOrder/Algebra/Product.lean), [open blocks](TTOrder/Algebra/Open.lean), [faithful actions](TTOrder/Algebra/Orbit.lean), [uniform families](TTOrder/Algebra/Extract.lean), [frozen groups](TTOrder/Algebra/Module.lean), [change of action](TTOrder/Algebra/Switch.lean) and [example](TTOrder/Algebra/Example.lean). |
| §6 | [Repair](TTOrder/Upper/Repair.lean), `delete_repair`, `repair_at`. Deletion precedes the choice of a shorter path. Any successful shorter path of length `m` gives at most `72(m+1)` trials, one of which succeeds. |
| §7 | [Auxiliary tests](TTOrder/Upper/Auxiliary.lean), [interval reuse](TTOrder/Upper/Strong.lean), [list comparison](TTOrder/Upper/Search/Choose.lean), [rules](TTOrder/Upper/Search/Rule.lean), [stages](TTOrder/Upper/Search/Stage.lean), [table entries](TTOrder/Upper/Search/Table.lean) and [totals](TTOrder/Upper/Search/Total.lean). Each reached row tests at most `72d(d+1)+1` words of length at most `3d`. |
| §7.1 | [Auxiliary train](TTOrder/Cost/Auxiliary.lean), `assembly`, `solve`. Bounds cover assembly from a given pivot and endpoint data and candidate rows for a single size-three test. |
| §7.5 | [Rational sweep](TTOrder/Cost/Height/Input.lean), `suffix_minor`, `threshold`. [Short reconstructions](TTOrder/Cost/Height.lean), `rational_output`, `finite_output_iff`. The length is for the train alone, with the permutation supplied separately. |
| §8 | [Unary input](TTOrder/Clock/Instance.lean), [separated endpoints](TTOrder/Clock/Separated.lean), [central cuts](TTOrder/Clock/Split.lean), [decoding](TTOrder/Clock/Decode.lean), [encoding](TTOrder/Clock/Encode.lean) and [optimal orders from packings](TTOrder/Clock/Uniform.lean). |
| §8.1 | [Six states](TTOrder/Cost/Path/Register.lean), [endpoint cores](TTOrder/Cost/Path/Ends.lean) and [the padded train](TTOrder/Cost/Path/Concrete.lean). |
| §8.2 | [Record encoding](machine/TTOrderMachine/Records.lean), [unary strings](machine/TTOrderMachine/Unary.lean), [invalid strings](machine/TTOrderMachine/Normalize.lean), [header](machine/TTOrderMachine/Header.lean) and [core words](machine/TTOrderMachine/Tokens.lean). |

For the encoded version, [Input](TTOrder/Cost/Encoding/Input.lean) checks the dimensions, recovers the train and rejects noncanonical input. [Order](TTOrder/Cost/Encoding/Order.lean) verifies renaming to the supplied order. [Answer](TTOrder/Cost/Encoding/Answer.lean), `Encoding.Input.on_bits`, gives the same row bound with input length in place of axis count. [Scalars](TTOrder/Cost/Encoding/Scalars.lean) supplies concrete readers for rational numbers and finite alphabets.

## Reproduce the checks

Use Lean 4.37.1 and the dependencies pinned in `lake-manifest.json`. From a fresh checkout run

```sh
lake exe cache get $(grep -rh '^public import Mathlib\.' TTOrder/ | awk '{print $3}' | sort -u)
lake build TTOrder
lake env lean checks/Verify.lean
```

The polynomial-time reductions use a second Lake package under [machine](machine/lakefile.toml). Its [manifest](machine/lake-manifest.json) pins [Cslib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5) and [Cslib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603). The starting point is `Cslib.Complexity.ThreePartition_npComplete_unary`. From the repository root run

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
