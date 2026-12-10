# Block Jacobi evidence packet

```text
artifact_id: 2026-12-10-block-jacobi-evidence-packet
date: 2026-12-10
project: mixed-precision-block-jacobi
status: verified
memory_mode: retrieved
retrieved_artifacts: 2026-12-03-full-block-jacobi-proof, 2026-12-04-block-jacobi-review-handoff, 2026-12-08-rerun-outcome
verification: bash pipeline/verify.sh and the 30-declaration audit passed in the repository and a fresh standalone extraction
```

## Request

Provide the files a professor would need to verify Block Jacobi and a walkthrough for reviewing them.

## Target

Package the exact current Lean sources and manuscript, demonstrate compilation and transitive axiom results, and preserve the diagnostic evidence for the earlier blocked attempts.

## Result

Both verification commands exited zero. The full repository and fresh standalone build marked all 10 named results and 20 supporting declarations proved, with the same proof fingerprint. The archive contains the build logs, declaration ledgers, sources, scripts, checksums, and selected archived run records.

## Decisions and reasoning

The December 3 record mapped the integrated proof to the original failures. The December 4 handoff identified the standalone reproducibility path. The December 8 record identified the later provider usage-limit failure and its evidence. The bundle preserves the original manuscript bytes and the current Lean files. Its standalone root module imports the full Block Jacobi development.

## What worked

The extracted proof builds with the existing pinned Mathlib cache. The checker reproduces the repository fingerprint and all declaration statuses. The ZIP passes its integrity check, every packaged byte matches its source in the folder, and every walkthrough link resolves.

## What failed

The original stateless and retrieved proofs left the same one-step estimate as `sorry`. The December regeneration had three stateless placeholder failures and one retrieved provider usage-limit failure. The packet includes their distinct diagnostics and preserves the role-level retrieval logs missing from the interrupted run's aggregate.

## Reusable observations

A reviewer can trace each manuscript label to its Lean declaration, verify that it compiles with allowed axioms, and reproduce the audit on the same files. A standalone module can provide a minimal entry point while preserving the integrated proof source and fingerprint.

## Evidence

[Complete evidence archive](../review-handoff/Block-Jacobi-Evidence.zip) · [Walkthrough](../review-handoff/Block-Jacobi-Evidence/START-HERE.md) · [Provenance](../review-handoff/Block-Jacobi-Evidence/verification/provenance.json)

## Remaining limitations

The integrated proof has a local source-to-statement comparison. Independent expert and automated semantic verdicts are pending. Reproduction on a fresh machine requires the pinned Lean toolchain and Mathlib dependencies.

## Metrics

Repository build completed 8,061 Lake jobs. Standalone build completed 8,048 Lake jobs. Both checked 30 declarations. Archive contains 78 files. Wall time, token usage and cost are unknown. No model calls were run for this handoff.
