# Full mixed-precision block Jacobi proof

```text
artifact_id: 2026-12-03-full-block-jacobi-proof
date: 2026-12-03
project: mixed-precision-block-jacobi
status: verified
memory_mode: retrieved
retrieved_artifacts: 2026-11-25-block-jacobi-review-preflight; exp-034 batch report, jobs and scorecard; exp-034 trial-001 run records identified below
verification: bash pipeline/verify.sh passed; all 30 target declarations passed the transitive axiom audit
experiment_id: exp-036-block-jacobi-review-2026-11-25
task_id: whole-manuscript-integration
starting_commit: cebea0f72d8808dfdc12211b942737b89b3c9022
verification_command: bash pipeline/verify.sh
success: true
```

## Request

“the goal of this should be to solve and formally verify this proof.” Organize the lemmas and identify both proved results and errors.

## Target

The ten active labeled results of the supplied manuscript, together with the deterministic rounding bound, the componentwise and scalar Jacobi estimates, and the exact-arithmetic limit. [Source and proof map](../manuscript/README.md)

## Result

Lean verified all ten results in one build. Starting from a successful sequence of rounded operations on the specified inputs, the new proof establishes the one-step error inequality when η < 1. When α < 1 it also establishes the finite-step estimate and the limsup bound β/(1−α). Twenty supporting declarations are individually audited, including the Neumann inverse estimate, componentwise bounds, vanishing-precision limit, tile-size calculations and a counterexample to the informal observation about vanishing corrections. [Declaration ledger](../manuscript/verification.md)

## Decisions and reasoning

The exp-036 preflight identified a checked global block assembly lemma. The exp-034 job records identified the unresolved one-step estimate and the nine compiling kernel and exact-iteration candidates. This was ordinary proof integration using retrieved work. No memory condition was assigned or compared.

The canonical modules reuse exp-034 pass 001 stateless candidates for the first nine named targets except triangular update, which uses the retrieved candidate. The earlier mixed-precision retrieved pass 002 supplied the coefficient definitions, norm lemmas and scalar recurrence consequences. The new execution trace connects the actual tiled matvec and Cholesky solve kernels by the converted residual and the original coordinate layout. The paper's α and β are retained. [Archived job IDs and results](../../exp-034-block-jacobi-roundtrip-2026-11-06/artifacts/jobs.md) · [Assembly preflight](2026-11-25-block-jacobi-review-preflight.md)

Exp-034 uses date/condition IDs scoped to each `<task>-trial-001-<condition>` job. The reused stateless runs have ID `2026-11-06-stateless`, the triangular-update retrieved run has ID `2026-11-06-retrieved`, and the mixed-precision retrieved run has ID `2026-11-08-retrieved`. Historical error classification also uses the batch's `2026-11-06-retrieved` and `2026-11-08-retrieved` records in the job contexts below. [Batch scorecard](../../exp-034-block-jacobi-roundtrip-2026-11-06/scorecard.json)

## What worked

Splitting the converted residual into an error on the right-hand side and two perturbations acting on vectors preserves the combined matrix norm p. Keeping the signed correction identity until the iterate update preserves q. The componentwise proof separately establishes positivity of the Neumann inverse. The exact-precision limit permits computed factors to vary along the sequence of successful factorizations.

## What failed

**The informal assertion that computed corrections tend to zero fails under the relative-error model.** The scalar identity system has an admissible run with a constant exact iterate, η < 1, α < 1 and correction −1/1024 forever. This affects the sentence introducing the final theorem. The theorem itself bounds the forward error and passes verification. [Counterexample and arithmetic](../manuscript/README.md#two-observations-around-the-theorems)

The following are the original exp-034 outcomes, before integration. All ten rows now compile in the canonical build. “Handoff” means Lean compiled the candidate and the review pipeline rejected the kind of a declared construction. [Archived results and diagnostics](../../exp-034-block-jacobi-roundtrip-2026-11-06/REPORT.md)

| Manuscript result | Stateless trial | Retrieved trial |
| --- | --- | --- |
| Binary tree | Accepted | Critic timeout |
| Tree block dot | Handoff on RoundingErrors | Handoff on RoundingErrors |
| Sequential block dot | Handoff on RoundingTrace | Handoff on RoundingTrace |
| Block matvec | Handoff on RoundingTrace | Handoff on Roundoff |
| Triangular update | Handoff on ErrorTrace | Accepted |
| Triangular solve | Accepted | Handoff on Direction |
| Cholesky factorization | Handoff on FloatingPoint | Handoff on DotTail |
| Cholesky solve | Handoff on DotTrace | Handoff on CholeskyRun |
| Exact Jacobi | Accepted | Accepted |
| Mixed-precision Jacobi | One-step proof unfinished | One-step proof unfinished |

Both final candidates emitted `Verification failed: unresolved proof placeholder found.` The missing step was the estimate for the actual next iterate. The new `mixed_step` derives it from the kernel traces. [Stateless verification log](../../exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-stateless/stateless/passes/pass-002/stateless/evaluation/verification.log) · [Retrieved verification log](../../exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-retrieved/retrieved/passes/pass-002/retrieved/evaluation/verification.log)

| Integration lemma | Diagnostic during this run | Repair |
| --- | --- | --- |
| `propagated_matrix_bound` | `Type mismatch` at the sum comparison and an unsolved equality between two row sums | Unfold matrix multiplication and commute the scalar inside each summand. |
| `assembled_det_unit` | `Unknown constant \`IsUnit.prod\`` | Use nonzero determinants of SPD blocks and the nonzero finite-product lemma. |
| `mixed_step` | `unsolved goals` in the final coefficient equality | Normalize the named norms and reassociate the scalar products. |
| `exact_coefficients` | `unsolved goals` containing `Finset.univ.sup fun i => 0` | Prove that the supremum of zero nonnegative reals is zero, including in dimension zero. |
| `mulVec_mono` | `Type mismatch` between a finite sum and `Matrix.mulVec` | Expose the dot product before applying sum monotonicity. |
| `converted_componentwise`, `componentwise_step` | `linarith failed to find a contradiction` | Give the bounds the same pointwise vector expressions and compose the triangle inequalities directly. |
| `precision_limit` | `Invalid argument name \`h\` for function \`squeeze_zero'\`` | Supply the bounding sequence as `g`, then combine named limits for the numerator and denominator. |

## Reusable observations

An operation trace can connect independently verified kernels if it passes the same computed values between them. Auditing a named theorem's transitive axioms detects hidden assumptions even if a source scan misses one. A failed module must be rebuilt successfully before reading its compiled declarations.

## Evidence

The full build and the placeholder and custom-axiom scans passed. Lean reported only `propext`, `Classical.choice` and `Quot.sound` across the audited targets. The Python pipeline suite passed 93 tests, including regression checks for attribution of compiler errors, blocked siblings, missing declarations and unapproved axioms. [Reproduction command](../manuscript/README.md) · [Verification and source fingerprint](../manuscript/verification.md)

## Remaining limitations

The formal result covers the manuscript's abstract relative-error model, including a rounded square root and successful factorization. It does not establish that a particular machine implementation satisfies those hypotheses. The source-to-statement comparison for this integration was performed locally. No new independent expert or automated semantic-review verdict was collected.

## Metrics

Ten named results and twenty supporting targets passed. One informal assertion has a verified counterexample. Zero unresolved Lean proof failures. Zero Aristotle calls. Total wall-clock time, token usage and cost are unknown.
