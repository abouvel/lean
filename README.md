# Verifying AI-generated proofs with Lean

The pipeline takes a mathematical brief, produces a proof in Lean, and checks that the theorem answers the original request. It saves the candidate, the formal verification results, and both semantic reviews so each decision can be inspected.

## Pipeline architecture

![A math brief goes through separate proof-writing sessions and an offline Lean gate, then through direct and round-trip review. The controller uses both verdicts to accept, request a repair, or send the result to human review.](pipeline/architecture.png)

[Editable draw.io diagram](pipeline/architecture.drawio) · [Round-trip design and verdict rules](pipeline/ROUNDTRIP.md)

1. **Produce a candidate.** Separate AI sessions plan the work, formalize the claim, and write the proof. The pipeline checks that the prover preserves the formalized statement and definitions.
2. **Check the math.** An offline Lean build verifies the proof. The pipeline scans for placeholders and checks which axioms the result depends on.
3. **Check the claim.** One reviewer reads the candidate and the brief directly. A separate translator reads the formal result alone, then a judge compares its plain-English translation with the brief.
4. **Record the decision.** In calibration mode, both reviewers must accept for the run to pass. Agreement on a rejection can trigger a repair within the run budget. Disagreements and uncertain judgments go to human review.

The semantic judgments come from AI reviewers. The Lean build provides the formal proof check.

## Verify and reproduce

With the Lean toolchain installed, run from the repository root.

```bash
lake exe cache get
bash pipeline/verify.sh
python3 -m unittest discover -s pipeline/tests
```

Lean and Mathlib are pinned to v4.28.0. Fresh agent runs use Docker and require model access. [Reproduce a recorded run or start a new one](pipeline/REPRODUCE.md)

| Where to look | What’s there |
| --- | --- |
| [`pipeline/`](pipeline/README.md) | Agent orchestration, verification, reviewers, and batch runs |
| [`experiments/`](experiments/README.md) | Task briefs, checked candidates, and run evidence |
| [`lean/Research/`](lean/Research) | Reusable Lean proofs, including floating-point error analysis |

The original research compares agents working with and without a frozen collection of proof lessons. In the first matched binary-tree reduction trial, both succeeded, and the run with retrieval took 17.2% longer to build its proof. [Binary-tree study](experiments/exp-001-binary-tree/REPORT.md)
