# Mixed-precision Block Jacobi correction assembly

```text
artifact_id: 2026-11-25-mixed-precision-block-correction
date: 2026-11-25
project: mixed-precision-block-jacobi
status: partial
memory_mode: retrieved
retrieved_artifacts:
  - mixed-precision-block-jacobi-trial-001-stateless / 2026-11-06-stateless
  - mixed-precision-block-jacobi-trial-001-retrieved / 2026-11-08-retrieved
  - replay-035-12
verification: bash pipeline/verify.sh passed for the new assembly lemma
```

## Request

Determine whether to retry the final mixed-precision theorem or change the proof architecture. This was a follow-up to the archived attempts.

## Target

Verify the manuscript’s recurrence, finite-iterate bound, and limsup bound for the actual rounded algorithms and the stated constants and hypotheses. The milestone in this run is the assembly of the per-block Cholesky solve equations in the original coordinates. The original acceptance criteria remain in the [evaluator requirements](../../exp-033-block-jacobi-proof-packets-2026-11-06/tasks/mixed-precision-block-jacobi/evaluator/requirements.json).

## Result

`Research.BlockJacobi.correction_backward_error` proves that if each computed block correction satisfies its perturbed equation with entrywise coefficient `coeff`, then the assembled correction solves `(D + ΔD)c = rhs` with `|ΔD| ≤ coeff * |Rhatᵀ| * |Rhat|` entrywise. This preserves the manuscript’s `c₂` when the local Cholesky solve proof supplies that coefficient. The full theorem is open. [Lean module](../../../lean/Research/Projects/BlockJacobi.lean#L70)

## Decisions and reasoning

- The [stateless run](../runs/mixed-precision-block-jacobi-trial-001-stateless/artifacts/2026-11-06-stateless.md) narrowed the remaining work to connecting the rounded Cholesky factorization and triangular substitutions to their backward-error equations. It already proved the tiled matrix-vector and residual bounds for its execution model.
- The [retrieved run](../runs/mixed-precision-block-jacobi-trial-001-retrieved/artifacts/2026-11-08-retrieved.md) already checked norm algebra with the exact `α` and `β` and both recurrence consequences. The computational one-step bound was the remaining obligation, so this follow-up started at the Cholesky solve interface.
- The [accepted Cholesky solve replay](../../exp-035-block-jacobi-handoff-replay-2026-11-08/replay-035-12/result.json) established that a per-block solve theorem with the required perturbation bound is available in the archive. It motivated the assembly milestone and the next step of matching the archived proof to the final iteration’s kernel.

## What worked

Use the block layout equivalence to rewrite a matrix-vector product as a sum over block and within-block indices. All other blocks contribute zero. Mathlib’s `Matrix.blockDiagonal_mul` and `Matrix.submatrix_mul_equiv` show that the entrywise absolute factor product preserves the block partition. This gives the entrywise bound with the same coefficient in the original coordinates.

## What failed

Both archived final candidates built with a placeholder in the computational one-step bound and failed the verifier’s scan with `Verification failed: unresolved proof placeholder found.` In the new lemma, `Unknown constant Matrix.map_submatrix` led to expressing the commuting map and reindex operations by definitional equality with `change`.

## Reusable observations

Keep the componentwise bounds through multiplication by `D⁻¹` to retain the manuscript’s `p = ‖|D⁻¹| |A|‖∞`. For the scalar recurrence, absorb the correction norm term directly using `η < 1`. The archived scalar algebra already implements this step.

## Evidence

The full build compiled `Research.Projects.BlockJacobi` through the root `Research` target and reported `Verification passed: build succeeds with no proof placeholders or custom axioms.` The manuscript derives the assembly equation immediately after the residual analysis. [Manuscript proof](../../exp-033-block-jacobi-proof-packets-2026-11-06/original/main.tex#L819) · [Prior batch run record](jobs.md)

## Remaining limitations

The new theorem consumes per-block equations. Match the Cholesky solve proof to the exact primitive rounding model and accumulation order of the final candidate and derive those equations from its actual executions. Then combine the assembled equation with the residual, conversion, and update bounds to prove the one-step inequality. Run the full gate and semantic review on the composed result.

## Metrics

Three post-edit compiler attempts, including two full gate invocations. No Aristotle calls. Total wall-clock time, token usage, and cost are unknown. The new lemma was checked against the manuscript’s assembly step. The final theorem has no new semantic verdict.
