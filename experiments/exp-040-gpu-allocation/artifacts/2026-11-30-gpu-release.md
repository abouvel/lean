# A fifth GPU can take a customer offline

```text
artifact_id: 040-gpu-release
date: 2026-11-30
project: GPU allocation
experiment_id: exp-040-gpu-allocation
task_id: three-customer-gpu-allocation
condition: stateless
memory_mode: stateless
retrieved_artifacts: []
artifact_snapshot: [] (no research memory)
model: gpt-6.1-sol
reasoning_effort: medium
starting_commit: 49e10ea5e821ca3d6d95dda76e7b6d36313601a7
time_limit: maximum 2 passes; planner 120s, formalizer 300s, prover 300s, direct critic 240s, blind translator 240s, judge 180s per pass
verification_command: bash pipeline/verify.sh
verification: full library and both isolated candidates passed their build and scans; both candidate axiom audits passed
status: verified
success: true
```

## Request

Build a founder-facing demo that shows what the proof pipeline contributes. Use a new task with a result the audience can see immediately. [Interactive demo](../../../demo-versions/the-fifth-gpu/README.md)

## Target

Three teams have fixed positive weights and share a pool of identical GPUs. Exhibit a tie-free loss of C’s only GPU as the pool grows from four to five under largest-remainder rounding. Implement sequential weighted priority and prove exact allocation and per-customer monotonicity for every pool size. The English task supplied the two algorithms and the shape of the failure. The workers received no weights, worked example or Lean solution. [Frozen task](../source.txt) · [Predeclared protocol](../protocol.json) · [Input hashes](../run-001/frozen-manifest.json)

## Result

The workers found weights 5, 3 and 1. At four GPUs the split is (2, 1, 1). At five it is (3, 2, 0). The executable priority rule gives one team one additional GPU at each step. Lean proves its exact total and all three no-loss inequalities for every capacity. The first submission passed both semantic reviews. The copied library source is byte-identical to that submission. [Reviewed source](../run-001/stateless/passes/pass-001/stateless/evaluation-workspace/Research/Submission.lean) · [Production record](../run-001/comparison.json)

| Submission | Clean Lean build and audit | Direct critic | Blind round-trip judgment |
| --- | --- | --- | --- |
| Full proof | Pass | Pass | Pass |
| Deliberate accounting-only control | Pass | Fail | Fail |

The control kept the allocation algorithms, the counterexample, the priority selector proof and the all-capacity accounting proof. We removed the two theorems that established per-customer preservation. The code still implements the repaired rule. Both review paths identified the missing formal guarantee. [Control protocol](../control-001/protocol.json) · [Direct finding](../control-001/candidate/review/checkpoint.json) · [Blind finding](../control-001/candidate/roundtrip-summary.json)

## Decisions and reasoning

The live replay starts the replacement from the *same four assignments* as the original. Running the priority algorithm from an empty pool at these weights makes different early assignments. The generated one-step theorem holds for any incumbent. A separate, locally checked induction uses it to prove exact capacity and preservation after every future grant, starting from any allocation. The resulting five-GPU allocation is (3, 1, 1). The automatic reviewers evaluated the original submission. Lean separately checked the live-rollout extension. [Rollout proof](../../../lean/Research/Projects/GPURollout.lean)

## What worked

The planner found a witness. The formalizer made the rounding and tie orders executable, and the prover established the requested inequalities on those implementations. The trusted audit found no protected declaration changes and no unapproved axioms. A blind translator received the elaborated result, and a separate judge compared the translation with the original brief. [Planner handoff](../run-001/stateless/passes/pass-001/stateless/roles/planner/plan.json) · [Formal audit](../run-001/stateless/passes/pass-001/stateless/formal-audit/final/audit.json) · [Judgment](../run-001/stateless/passes/pass-001/stateless/roundtrip-summary.json)

## What failed

The first implementation of the selector proof produced `Research/Submission.lean:115:18: error: simp_all made no progress`. The prover split the three priority comparisons before simplifying the chosen customer. The deliberate total-only proof failed the delivery requirement in both reviews. [Prover transcript](../run-001/stateless/passes/pass-001/stateless/roles/prover/events.jsonl) · [Control scorecard](../control-001/scorecard.json)

## Reusable observations

Exact accounting and customer-level preservation are separate promises. A useful control keeps the executable policy intact and drops one required proof. For a live rollout, start both paths from the same incumbent allocation.

## Evidence

The standalone HTML includes the executable replay data, both candidate sources, both direct decisions, both blind translations and judgments, the English brief, and the library verification log. The browser shows the four-to-five replay from the Lean export, which records both rules for capacities 4 through 16. [Lean export](../../../demo-versions/the-fifth-gpu/Export.lean) · [Library gate](../library-verification.log)

From the repository root, verify the shipped file offline with the installed toolchain and cache.

```bash
python3 demo-versions/the-fifth-gpu/build_demo.py --check
```

The original run and the review control can be launched again into fresh directories. The control uses the frozen pass-one candidate from run-001.

```bash
python3 experiments/exp-040-gpu-allocation/run.py run-002
python3 experiments/exp-040-gpu-allocation/control.py control-002
```

## Remaining limitations

This is a modeled scheduler and a deliberately weakened proof. No production outage, GPU cost savings, workload performance, long-run fairness, or general evaluator accuracy was measured. This single stateless run does not compare memory conditions. The demo uses a known apportionment effect. [U.S. Census Bureau history](https://www.census.gov/topics/public-sector/congressional-apportionment/about/historical-perspective.html)

## Metrics

The full condition took 505.082 s after preflight and connectivity, with six role sessions, nine production compiler-command events, one pass, zero Aristotle calls and 174 Lean source lines. The control took 213.389 s, invoked three review sessions and verified a 156-line submission. These separate elapsed times overlap. The complete run records per-role tokens, including cached input. Total monetary cost and the count of distinct failed strategies are `unknown`. The generated proof emits linter warnings for an unused simplification argument and unused positivity hypotheses. [Production metrics](../run-001/comparison.json) · [Control metrics](../control-001/scorecard.json)
