# A Fixed-Width Dichotomy for Tensor-Train Order Finding

[Working draft (PDF)](paper/main.pdf) · [TeX source](paper/main.tex)

Given an explicit open-boundary tensor train, can we permute its physical
axes so that every internal cut has rank at most a fixed bound? The draft
proposes a polynomial-time construction through width four and
NP-completeness from width five. These claims await independent review and
formalization. The draft and initial Lean sources were prepared with AI assistance.

## Checked in Lean

| File | Declaration | Scope |
| --- | --- | --- |
| [Basic](TTOrder/Basic.lean) | `TTOrder.hasOrder_mono` | An order that meets a bound also meets any larger bound. |
| [ClockBudget](TTOrder/ClockBudget.lean) | `TTOrder.sectorCost_le_five` | An arithmetic equivalence for the sum of three powers of two. |

The first result concerns the coordinate tensor. The second requires a
separate rank identity to apply to tensor cuts. The search theorem,
the reduction and the bit complexity bounds remain open in this project.

## Local build

Use Lean 4.37.1. The Lake manifest pins mathlib and its dependencies.
In a fresh checkout, fetch the cache for the imported modules, then build.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Data.Fintype.Pi Mathlib.Data.Finset.Card Mathlib.Data.Nat.Basic
lake build TTOrder
lake env lean checks/Verify.lean
```

The audit prints the types and dependencies of both theorems. Their only
axioms at the initial build were `propext`, `Classical.choice` and `Quot.sound`.
The draft uses pdfLaTeX. Run three passes with shell escape disabled in a
separate directory containing a copy of `paper/main.tex`.
