# Block Jacobi semantic review preflight

```text
artifact_id: 2026-11-25-block-jacobi-review-preflight
date: 2026-11-25
project: mixed-precision-block-jacobi
status: partial
memory_mode: stateless
retrieved_artifacts: []
verification: offline build, placeholder and axiom scans, and dependency audit passed
experiment_id: exp-036-block-jacobi-review-2026-11-25
condition: stateless
task_id: block-jacobi-assembly
model: gpt-6.1-sol (configured)
reasoning_effort: medium (configured)
starting_commit: 57d891f429c78b96f565c88b6cc70485b46f2b9c
artifact_snapshot: []
time_limit: offline verification 270s, extraction 240s, direct critic 300s, translator 240s, judge 240s
verification_command: bash pipeline/verify.sh
success: false
```

## Request

Run the existing pipeline using both the direct critic and the round-trip judge.

## Target

Test the same fixed Lean proof in two scopes. The assembly specification checks the sublemma on its own. The full manuscript scope checks whether the reviewers detect that this submission lacks the final one-step recurrence and its consequences. Both scopes use the original formal gate and both review paths. [Runner](../run_review.py) · [Offline protocol](../offline-001/protocol.json)

## Result

The assembly candidate passed the isolated verifier and the dependency audit. The audit found zero unapproved axioms and the extractor produced a translation bundle for the assembly theorem and its block-construction definition. Neither live reviewer produced a verdict. [Offline result](../offline-001/offline-result.json)

## Decisions and reasoning

The previous full candidates contain an unfinished proof, so the default formal gate would stop before either reviewer. The pipeline's fixed-candidate control accepts a verified partial submission for a semantic completeness test. The same proof can serve as a complete assembly submission and an incomplete submission for the manuscript's full result.

## What worked

The experiment-specific runner reuses the pipeline's fixed-candidate control rather than copying the critic or judge logic. The offline run froze the candidate and the standalone specification and used network-disabled containers. The standalone PDF contains the same assembly specification as the text input.

## What failed

The initial wrapped assembly run was stopped during offline verification before it reached review. Its setup included the manuscript PDF. The subsequent live requests were blocked by automatic approval review because the configured OpenAI service would receive private proof material and, for the full scope, the manuscript. The revised assembly fixture contains only the standalone specification and Lean lemma.

The local suite found that the earlier direct import changed the historical `lean/Research.lean` bytes. The module remains in the default Lake build through an explicit module entry. After restoring the original root source, all 89 unit tests and the root verification gate passed.

## Reusable observations

The offline extraction check validates that the reviewers can be given a well-formed bundle for a compiling candidate. It does not supply a semantic verdict. For a completeness test, evaluate the same proof against the full source using an explicit fixed-candidate control.

## Evidence

[Isolated verification log](../offline-001/candidate/evaluation/verification.log) · [Dependency audit](../offline-001/candidate/formal-audit/final/audit.json) · [Frozen manifest](../offline-001/frozen-manifest.json)

## Remaining limitations

The live reviews await authorization for the materials sent to the configured external model service. The final mixed-precision theorem remains unverified.

## Metrics

The offline run recorded about 41.84 seconds. Zero live critic, translator, judge, and Aristotle calls. Local unit tests passed 89 of 89. Model token use and cost are unknown.
