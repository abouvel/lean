# Block Jacobi rerun outcome

```text
artifact_id: 2026-12-08-rerun-outcome
date: 2026-12-08
project: mixed-precision-block-jacobi
status: failed
memory_mode: retrieved
retrieved_artifacts: 2026-12-05-stateless, 2026-12-05-retrieved
verification: stateless 0 of 3 formal gates passed, retrieved 0 formal gates reached
experiment_id: exp-041-block-jacobi-budget-retry-2026-12-05-b
condition: stateless and retrieved, recorded separately in the condition reports
task_id: mixed-precision-block-jacobi
model: gpt-6.1-sol
reasoning_effort: medium
starting_commit: cebea0f72d8808dfdc12211b942737b89b3c9022
artifact_snapshot: ../frozen-manifest.json
time_limit: 1800 seconds per prover pass, maximum three passes per condition
verification_command: bash pipeline/verify.sh
success: false
```

## Request

Run a fresh proof-agent experiment with the larger Block Jacobi prover budget and report whether it succeeded.

## Target

Prove the forward-error recurrence for the specified rounded iteration, its finite-iterate bound, and its limiting error estimate.

## Result

The stateless condition exhausted all three passes. Each candidate compiled and failed the placeholder scan. In the retrieved condition, the model service stopped the first prover pass when the account reached its usage limit. Neither condition reached semantic review.

## Decisions and reasoning

The first startup attempt exceeded the 120-second Docker smoke-build deadline. The retry used a 600-second smoke-build deadline and passed startup. The proof budgets and frozen mathematical inputs stayed fixed. The condition records distinguished a proof failure from an infrastructure error. The retrieved condition recorded no opened artifact IDs.

## What worked

The final stateless candidate compiled the supporting modules. `correction_absorption` rearranges the scalar correction inequality. `error_recurrence_consequences` proves the finite-iterate and limit bounds once the recurrence is given. `not_all_spd_factorizations_succeed` gives a counterexample to unconditional success of rounded Cholesky under the local arithmetic model. [Scalar helpers](../stateless/passes/pass-003/stateless/workspace/Research/ErrorRecurrence.lean) · [Cholesky counterexample](../stateless/passes/pass-003/stateless/workspace/Research/SourceAudit.lean)

## What failed

| Condition and pass | Diagnostic |
| --- | --- |
| Stateless 1 | `Verification failed: unresolved proof placeholder found.` The main theorem retained `sorry` at `Research/Submission.lean:225`. |
| Stateless 2 | The same declaration retained `sorry` at line 228. |
| Stateless 3 | The same declaration retained `sorry` at line 34. |
| Retrieved 1 | The prover exited with code 1 after the service reported an account usage limit. The service reported December 10 at 2:09 p.m. as its retry time. |

## Reusable observations

Proving consequences of an assumed scalar recurrence leaves the operation-level estimate for the actual next iterate open. A compiled module containing a placeholder cannot establish the full theorem.

## Evidence

[Machine comparison](../comparison.json) · [Stateless condition](2026-12-05-stateless.md) · [Retrieved condition](2026-12-05-retrieved.md) · [Final stateless verification log](../stateless/passes/pass-003/stateless/evaluation/verification.log)

## Remaining limitations

The retrieved condition stopped before verification, so the pair cannot support an inference about retrieval. The separate integrated manuscript proof has already passed the repository gate and its transitive axiom audit. [Integrated proof ledger](../../exp-036-block-jacobi-review-2026-11-25/manuscript/verification.md)

## Metrics

Stateless prover wall times were 357.315, 290.965, and 133.107 seconds. Retrieved prover wall time was 943.106 seconds before the usage-limit failure. No prover hit the configured per-pass deadline. Cost is unknown. Per-role token and time records are available in the machine comparison.
