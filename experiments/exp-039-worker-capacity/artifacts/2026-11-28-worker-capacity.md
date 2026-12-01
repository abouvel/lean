# Worker allocation verification

```yaml
artifact_id: worker-capacity-20261128
date: 2026-11-28
project: WorkerCapacity
status: verified
memory_mode: retrieved
retrieved_artifacts: []
verification: full default build, source scans and transitive axiom audit passed
experiment_id: exp-039-worker-capacity
condition: retrieved
task_id: worker-capacity-demo
model: GPT-6 (Codex)
reasoning_effort: unknown
starting_commit: 51b5e8a2190a4b7a54e3cc700c9c33f5b6320004
artifact_snapshot: initially empty local index and validated directory
time_limit: unknown
verification_command: bash pipeline/verify.sh
success: true
```

## Request

Make formal verification and the role of the pipeline intuitive for a busy founder.

## Target

For nonnegative integer jobs and positive integer capacity, reserve enough workers for a single batch, using the smallest sufficient number.

## Result

Lean checks that integer division rounding down violates the specification, and rounding up satisfies the same specification for every allowed input. [Interactive example](../demo.html)

## Decisions and reasoning

Use the same specification for both rules and reuse Mathlib's ceiling-division bound for minimality and sufficiency. The initial local index had no prior records. This is an ordinary demonstration with no memory comparison.

## What worked

Ten jobs at four slots per worker give a concrete refutation of the first rule. The standard library characterization of ceiling division gives a short proof for the second.

## What failed

The round-down implementation reserves two workers, leaving two jobs without a slot. Its formal refutation compiled on the first full build.

## Reusable observations

A checked counterexample establishes that a universal claim is false. Failing to find a proof alone would not establish that.

## Evidence

[Proof](../../../lean/Research/Projects/WorkerCapacity.lean) · [Gate](../verification.log) · [Axiom output](../axioms.log) · [Audit](../Audit.lean)

## Remaining limitations

Assumes identical jobs and workers, all jobs must run in one batch, and natural-number arithmetic. Specification review was manual. The UI replays recorded verdicts. No blind semantic review or comparison against a plain AI-plus-Lean baseline was run.

## Metrics

One full build and one audit invocation. Zero failed proof strategies and zero Aristotle calls. Total time, tokens and cost are unknown.

