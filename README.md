# Verifying AI-generated proofs with Lean

Did the AI prove what you asked for? This pipeline checks the math in Lean, then compares the proved statement with the original brief. It saves the proof, the build and axiom audit, and both review decisions so you can see why a submission passed or failed.

## Try the demo

**The Fifth GPU.** Three teams share four GPUs. Add one GPU and the original scheduler takes Team C’s only GPU away. Replay the same upgrade with a proved fix and Team C keeps its GPU. The walkthrough then shows how the pipeline caught a proof that missed the customer guarantee.

![The Fifth GPU demo showing Team C lose its only GPU as the pool grows from four to five](demo-versions/fifth-gpu-preview.png)

Download the standalone HTML and open it in a browser. [Download the demo](https://github.com/abouvel/lean/raw/refs/heads/main/demo-versions/12-the-fifth-gpu.html) · [Read the run report](experiments/exp-040-gpu-allocation/artifacts/2026-11-30-gpu-release.md)

| What the submission proved | Lean build and axiom audit | Code review | Round-trip review |
| --- | --- | --- | --- |
| Every GPU is assigned, and adding capacity never takes a GPU away | Passed | Accepted | Accepted |
| Every GPU is assigned | Passed | Rejected | Rejected |

In the second submission, the proof that every GPU was assigned stayed valid. Both reviewers identified the missing per-team guarantee. This was a controlled test using three teams, fixed weights, and identical GPUs. [Original brief](experiments/exp-040-gpu-allocation/source.txt) · [Checked rollout](lean/Research/Projects/GPURollout.lean)

## How the pipeline works

1. **Produce a candidate.** Separate AI sessions plan the work, formalize the claim, and write the proof. The pipeline checks that the prover preserves the formalized statement and definitions.
2. **Check the math.** An offline Lean build verifies the proof. The pipeline scans for placeholders and checks which axioms the result depends on.
3. **Check the claim.** One reviewer reads the candidate and the brief directly. A separate translator reads the formal result alone, then a judge compares its plain-English translation with the brief.
4. **Record the decision.** In calibration mode, both reviewers must accept for the run to pass. Agreement on a rejection can trigger a repair within the run budget. Disagreements and uncertain judgments go to human review.

The semantic judgments come from AI reviewers. The Lean build provides the formal proof check. [Round-trip design and verdict rules](pipeline/ROUNDTRIP.md)

## Verify and reproduce

With the Lean toolchain installed, run from the repository root.

```bash
lake exe cache get
bash pipeline/verify.sh
python3 experiments/exp-040-gpu-allocation/build_demo.py --check
```

The last command replays the allocations in Lean and checks the HTML’s embedded evidence against the archived run. Fresh agent runs use Docker and require model access. [Run the pipeline](pipeline/REPRODUCE.md)

| Where to look | What’s there |
| --- | --- |
| [`pipeline/`](pipeline/README.md) | Agent orchestration, verification, reviewers, and batch runs |
| [`experiments/`](experiments/README.md) | Task briefs, checked candidates, and run evidence |
| [`lean/Research/`](lean/Research) | Reusable Lean proofs, including floating-point error analysis |
| [`demo-versions/`](demo-versions/README.md) | The current walkthrough and earlier demos |

The original research compares agents working with and without a frozen collection of proof lessons. In the first matched binary-tree reduction trial, both succeeded, and the run with retrieval took 17.2% longer to build its proof. [Binary-tree study](experiments/exp-001-binary-tree/REPORT.md)
