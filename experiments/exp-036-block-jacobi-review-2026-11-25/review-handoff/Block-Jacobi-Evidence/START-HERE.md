# Block Jacobi proof and verification evidence

The current integrated Lean proof covers the manuscript's **10 named results**, together with **20 supporting declarations** selected for the axiom audit. The packet includes the manuscript as supplied, the complete Block Jacobi Lean source tree, the verification runner, full build logs, declaration ledgers, and the archived evidence for the earlier stopped attempts.

## 1. Open the manuscript and look up a claim

- [Manuscript PDF](experiments/exp-033-block-jacobi-proof-packets-2026-11-06/original/manuscript.pdf)
- [Exact LaTeX source](experiments/exp-033-block-jacobi-proof-packets-2026-11-06/original/main.tex), [bibliography](experiments/exp-033-block-jacobi-proof-packets-2026-11-06/original/references.bib), and [original source ZIP](experiments/exp-033-block-jacobi-proof-packets-2026-11-06/original/proofs.zip)
- [Label-to-declaration map](experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/targets.tsv)
- [Manuscript walkthrough and modeling choices](experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/README.md)

Use the LaTeX labels in the first column of the map to locate the claims. The checker compares the active theorem, lemma, and corollary labels in the TeX with this map. The TeX SHA-256 is `6e61d2a17d4ffe5ca618a4db312c205ae83bf4902f02aa6b85c880d01bcc4bb1`.

## 2. Read the Lean verification evidence

1. Open the [standalone declaration ledger](experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/verified-standalone.md). The first table covers the ten manuscript results. The second covers the twenty selected supporting declarations. Each row gives a Lean name, a source link, proof status, and its transitive axioms.
2. Check the [standalone build log](verification/standalone-build.log) for `Build completed successfully` and `Verification passed`. The checker exits nonzero for a failed build, a failed source scan, a missing theorem, or an unapproved axiom on a listed declaration.
3. Compare the [repository declaration ledger](experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/verified-repository.md) and [repository build log](verification/repository-build.log). The standalone and repository checks reproduce the same manuscript hash and proof fingerprint. The standalone project imports the Block Jacobi modules through its own [root Lean file](lean/Research.lean).

## 3. Follow the final proof

The [Manuscript module](lean/Research/Projects/BlockJacobi/Manuscript.lean) imports every part of the development. In [MixedIteration.lean](lean/Research/Projects/BlockJacobi/MixedIteration.lean), read these declarations in order:

1. **`Step`** describes one successful rounded iteration. The block solves receive the converted residual from the same tiled matrix–vector computation. The rounded update uses the correction produced by those solves.
2. **`step_backward_error`** assembles the block solve errors into a single perturbed system in the original coordinates.
3. **`mixed_step`** connects the residual and solve estimates to the actual next iterate. The signed correction identity preserves the matrix splitting term. The hypothesis `η < 1` lets the proof absorb the correction error and derive the one-step recurrence with the manuscript's coefficients.
4. **`mixed_precision_update_form_block_jacobi_in_floating_point_arithmetic`** applies that recurrence to every step. When `α < 1`, the [recurrence lemmas in Bounds.lean](lean/Research/Projects/BlockJacobi/Bounds.lean) give the finite-iterate bound and the limsup error floor `β / (1 − α)`.

The theorem is conditional on successful rounded steps and the stated smallness hypotheses. Separately, [CorrectionExample.lean](lean/Research/Projects/BlockJacobi/CorrectionExample.lean) gives a checked scalar counterexample to the informal claim that computed corrections must vanish. The final forward-error theorem remains valid under its stated hypotheses.

## 4. See what changed from the earlier attempts

| Attempt | Evidence | Outcome |
| --- | --- | --- |
| November stateless | [Lean candidate](experiments/exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-stateless/stateless/passes/pass-002/stateless/workspace/Research/Submission.lean) · [Verifier log](experiments/exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-stateless/stateless/passes/pass-002/stateless/evaluation/verification.log) | Compiled with `sorry` at line 923 in the one-step estimate. |
| November with retrieval | [Lean candidate](experiments/exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-retrieved/retrieved/passes/pass-002/retrieved/workspace/Research/Submission.lean) · [Verifier log](experiments/exp-034-block-jacobi-roundtrip-2026-11-06/runs/mixed-precision-block-jacobi-trial-001-retrieved/retrieved/passes/pass-002/retrieved/evaluation/verification.log) | Compiled with `sorry` at line 978 in the same estimate. |
| Integrated proof | [Integration record](experiments/exp-036-block-jacobi-review-2026-11-25/artifacts/2026-12-03-full-block-jacobi-proof.md) · [Final Lean theorem](lean/Research/Projects/BlockJacobi/MixedIteration.lean) | The new `mixed_step` proves the missing estimate. The full build, both source scans, and the 30-declaration audit passed. |
| December regeneration test | [Run outcome](experiments/exp-041-block-jacobi-budget-retry-2026-12-05-b/artifacts/2026-12-08-rerun-outcome.md) · [Comparison JSON](experiments/exp-041-block-jacobi-budget-retry-2026-12-05-b/comparison.json) | The stateless arm left the main theorem unfinished in three passes. The retrieval arm hit a service usage limit before the verifier. |

The December comparison's empty retrieval list is a reporting gap. The [planner](experiments/exp-041-block-jacobi-budget-retry-2026-12-05-b/retrieved/passes/pass-001/retrieved/roles/planner/retrieval.json) and [formalizer](experiments/exp-041-block-jacobi-budget-retry-2026-12-05-b/retrieved/passes/pass-001/retrieved/roles/formalizer/retrieval.json) records both show the proof note they opened before the prover stopped. The historical files are preserved as recorded.

The [November batch report](experiments/exp-034-block-jacobi-roundtrip-2026-11-06/REPORT.md) and [review replay report](experiments/exp-035-block-jacobi-handoff-replay-2026-11-08/REPORT.md) document the broader pipeline experiments. Their reviewer outcomes apply to the archived candidates from those experiments. The integrated proof has formal verification evidence and a local comparison with the manuscript. Independent expert and automated semantic verdicts for the integrated proof are pending.

## 5. Reproduce the verification

Open a WSL/Linux shell in the extracted `Block-Jacobi-Evidence` directory. Use Python 3 and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). With Elan and the pinned Mathlib dependencies available, run:

```bash
sha256sum -c SHA256SUMS
lake exe cache get
python3 experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/check.py
```

`lake exe cache get` populates the pinned dependency cache on a fresh machine. Skip it when a matching cache is already installed. The checker invokes [pipeline/verify.sh](pipeline/verify.sh) itself and prints its ledger to standard output. Expect an exit status of zero, a passing repository gate, and 30 rows marked `proved`. If you prefer the quick build and source scans alone, run `bash pipeline/verify.sh`.

The included logs come from a full repository check and a check of a fresh archive extraction using the local pinned Mathlib cache. [Checksums](SHA256SUMS) cover the included evidence files. The [provenance record](verification/provenance.json) identifies the toolchain, Mathlib revision, and proof fingerprint.
