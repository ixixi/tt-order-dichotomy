# A Fixed-Width Dichotomy for Tensor-Train Order Finding

[Working draft (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean audit](checks/Verify.lean)

Given an explicit open-boundary tensor train, can its physical axes be ordered
so that every nontrivial prefix cut has rank at most a fixed bound? The draft
proposes a polynomial-time construction through width four and NP-completeness
from width five. **The full dichotomy is still being formalized.** The draft
and Lean sources were prepared with AI assistance.

## Results in Lean

| Area | What the declarations establish |
| --- | --- |
| [Cuts](TTOrder/Cuts.lean), [minors](TTOrder/Minors.lean), [contractions](TTOrder/Contraction.lean) | Complement symmetry, a minor witnessing rank, invariance under field extension and a rank bound for product contractions. |
| [Walks](TTOrder/Walk.lean), [projection](TTOrder/Upper/Project.lean) | Positive-width equivalence with orders, reversal and projection. A product evaluation preserving support rank permits single-axis deletion and reinsertion. |
| [Trains](TTOrder/Train.lean), [reconstruction](TTOrder/TT.lean), [rows](TTOrder/Rows.lean) | The bond bounds the rank. For a nonzero tensor one train attains all prefix ranks at once. Extending actual spanning rows suffices. A zero tensor has a width-one train in any nonempty order. |
| [Padding](TTOrder/Cost/Padding.lean), [padded cores](TTOrder/Cost/PadTrain.lean) | Each new label adds one to every nontrivial cut rank. The explicit transformation of the cores preserves boundary size one. |
| [Implications](TTOrder/Upper/Witness.lean), [thresholds](TTOrder/Upper/Threshold.lean) | **Conditional on local rank detection**, small witnesses and simultaneous removal of maximal blocks, including a version using tests capped at five. |
| [Small actions](TTOrder/Algebra/Orbit.lean), [extraction](TTOrder/Algebra/Extract.lean) | Dimension bounds and the classification in sizes at most three over arbitrary fields. Uniform spanning families for the specified indexed matrix spaces. |
| [Unary instances](TTOrder/Clock/Instance.lean), [paths](TTOrder/Clock/Paths.lean), [endpoints](TTOrder/Clock/Guard.lean) | Total decoding with a fixed invalid-input image, packing cardinalities, path words, matching properties and the binary tensor. |
| [Separated endpoints](TTOrder/Clock/Separated.lean), [central cuts](TTOrder/Clock/Split.lean) | Exact rank from three crossing counts. Every order of width at most five has a consistent orientation of the endpoints at all cuts with at least seven ordinary vertices on each side. |

The main remaining steps include local rank detection over a suitable field,
the passage from actual tensors to the matrix spaces, the search and repair
arguments, both directions of the packing reduction, the explicit width-six
input train and the bit complexity proofs. Existence of a train in a given
order alone gives no running-time bound. The finite-field evaluation maximum
in the code is indexed by its evaluation field.

## Reproduce the checks

The toolchain is Lean 4.37.1. The Lake manifest pins mathlib and its dependencies.
In a fresh checkout, fetch the cache for the imported modules, then build.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Data.Fintype.Pi Mathlib.Data.Finset.Card Mathlib.Data.Nat.Basic
lake build TTOrder
lake env lean checks/Verify.lean
```

The audit prints statements and transitive dependencies. The local check
allows only `propext`, `Classical.choice` and `Quot.sound`. For the draft,
run pdfLaTeX three times with shell escape disabled in a separate directory
containing a copy of `paper/main.tex`.
