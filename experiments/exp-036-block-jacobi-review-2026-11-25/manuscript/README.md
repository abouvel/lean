# Mixed-precision block Jacobi proof run

The default Lake build includes the ten named results in Sahil Bhola's manuscript. The final result applies to every successful sequence of mixed-precision steps. For each step it proves the error recurrence with the paper's coefficients. If α < 1 it also proves the finite-step bound and the asymptotic error floor β/(1−α). The attached TeX and the [repository copy](../../exp-033-block-jacobi-proof-packets-2026-11-06/original/main.tex) have identical SHA-256 hashes.

Open the [verification ledger](verification.md) for the status, Lean declaration, source file and transitive axioms of each result. The [run artifact](../artifacts/2026-12-03-full-block-jacobi-proof.md) records the errors encountered and their resolution.

## Reproduce the run

From the repository root with the pinned Lean toolchain on the path, run

```bash
python3 experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/check.py
```

The checker runs `bash pipeline/verify.sh`, checks the active TeX labels against [targets.tsv](targets.tsv), and asks Lean to inspect each named theorem and its transitive axiom dependencies. It writes the Markdown ledger to stdout and compiler messages to stderr. To save a new run, redirect stdout to a dated Markdown file in this directory. The process exits nonzero if any check fails.

If the repository gate fails, the checker rebuilds each affected target module before inspecting its declarations. A row with **proof error** identifies a diagnostic inside that declaration. **Build blocked** identifies another error in the module or its dependencies. **Missing theorem** identifies a declaration that disappeared or changed kind. Individual rows can still show **proved** while the repository gate shows **failed**.

## How the results fit together

| Manuscript result | What Lean checks |
| --- | --- |
| Parallel binary-tree reduction | The offset-pairing schedule, including unchanged carries, returns a sum of componentwise-perturbed original leaves at depth ⌈log₂ n⌉. |
| Block dot product | Sequential products within each tile and a balanced tree over tiles yield both input perturbations with γ indexed by tile size plus tree depth. |
| Sequential reduction corollary | Sequential reduction of the partials gives both representations with index T + ⌈n/T⌉ − 1. |
| Block matrix–vector product | Rowwise tiled execution constructs one matrix perturbation for the same input matrix and vector. |
| Triangular update | The rounded inner product, subtraction and division give a perturbed row equation, including the diagonal coefficient. |
| Triangular solve | Forward and backward substitution preserve the triangular structure of the perturbation and satisfy the input system with that perturbation. |
| Cholesky factorization | A successful trace produces an upper triangular factor with a symmetric perturbation bounded by γₙ₊₁ times the componentwise absolute-factor product. |
| Cholesky solve | Factorization and both substitutions produce a single perturbation with both constants printed in the manuscript. |
| Real block Jacobi | The signed error recurrence gives the power bounds, convergence for every starting guess iff the complex spectral radius is below one, and infinity-norm contraction when q < 1. |
| Mixed-precision block Jacobi | The tiled residual, conversion, block Cholesky solves and rounded update yield the stated α, β, finite-time and limsup bounds. |

The last proof uses the tiled matvec and local Cholesky solve declarations directly. It assembles local perturbations in the original coordinates and cancels the previous error before taking norms. Two consequences follow from that identity. Componentwise, the entrywise nonnegative inverse (I−G)⁻¹ bounds the correction. In the infinity norm, η < 1 lets the proof move the correction feedback term to the left and divide by 1−η. The separate precision-limit proof uses the diagonal factorization error to bound every computed factor column as the precision varies. [Mixed iteration](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) · [Componentwise estimates](../../../lean/Research/Projects/BlockJacobi/Componentwise.lean) · [Precision limit](../../../lean/Research/Projects/BlockJacobi/PrecisionLimit.lean)

## Modeling choices and scope

Each executed scalar operation has its own bounded relative error. Cholesky square root uses the same relative-error law, which the manuscript uses in its Cholesky argument while its opening display lists four arithmetic operations. The trace requires successful positive pivots. Residual conversion to correction precision incurs its own rounding error. The theorem takes the original matrix blocks as inputs to the factorization, as in the stated backward-error bound. A separate storage conversion of those blocks would need its own error term.

An arbitrary coordinate bijection describes the equal-sized diagonal blocks. Positive matvec tile size and divisibility make the paper's n/S count exact. The real solution, both precisions, computed factors and iterates appear in the theorem. The execution assumptions specify the elementary operations and allow arbitrary admissible rounding choices. Particular IEEE formats, device code and hardware timing are outside the audited claims.

## Two observations around the theorems

The tree and sequential tile calculations minimize their continuous error indices at 1/log 2 and √n respectively. With integer ceilings restored, a size-one tile minimizes the tree error index, and size two ties for n ≥ 2. This calculation concerns the stability bound. [Tile-size proofs](../../../lean/Research/Projects/BlockJacobi/TileSize.lean)

The sentence before the mixed-precision theorem suggests that computed corrections tend to zero. Under the stated relative-error model, the iterate can stay exactly at the solution while every computed correction equals −1/1024. Take the scalar system A = D = b = x = 1, with solution precision 1/512 and correction precision 1/256. An admissible matvec returns 1 + 1/1024. The residual and exact block solve give −1/1024. An update error of 1/1023 rounds the new iterate back to 1. Lean checks the entire step, η < 1, α < 1 and the failure of the corrections to tend to zero. The ten named results all hold for this model. [Formal counterexample](../../../lean/Research/Projects/BlockJacobi/CorrectionExample.lean)
