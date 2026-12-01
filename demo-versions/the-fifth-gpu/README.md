# The Fifth GPU

Three teams share four GPUs. Add one GPU and the original scheduler takes Team C’s only GPU away. Replay the same upgrade with a proved fix and Team C keeps its GPU.

![The Fifth GPU demo showing Team C lose its only GPU as the pool grows from four to five](preview.png)

Download the standalone HTML and open it in a browser. [Download the demo](https://github.com/abouvel/lean/raw/refs/heads/main/demo-versions/the-fifth-gpu/index.html) · [HTML source](index.html)

## What the pipeline checked

| What the submission proved | Lean build and axiom audit | Code review | Round-trip review |
| --- | --- | --- | --- |
| Every GPU is assigned, and adding capacity preserves every team’s allocation | Passed | Accepted | Accepted |
| Every GPU is assigned | Passed | Rejected | Rejected |

Both reviewers identified the missing per-team guarantee in the second submission. This was a controlled test with three teams, fixed weights, and identical GPUs. The walkthrough includes the proof and both review decisions. [Original brief](../../experiments/exp-040-gpu-allocation/source.txt) · [Run report](../../experiments/exp-040-gpu-allocation/artifacts/2026-11-30-gpu-release.md) · [Checked rollout](../../lean/Research/Projects/GPURollout.lean)

## Verify the replay

With the Lean toolchain and Mathlib cache available, run this from the repository root. It executes the [Lean export](Export.lean) and checks the HTML against the saved proof and review evidence.

```bash
python3 demo-versions/the-fifth-gpu/build_demo.py --check
```
