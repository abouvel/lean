# Four-site flow at prime 13

```yaml
artifact_id: four-site-13-exact-20261128
date: 2026-11-28
project: FourSiteFlow
status: verified
memory_mode: retrieved
retrieved_artifacts: []
verification: default library build and source scans passed, both theorem axiom lists checked
experiment_id: exp-038-four-site-flow
condition: retrieved
task_id: four-site-13-exact
model: GPT-6 (Codex)
reasoning_effort: unknown
starting_commit: 51b5e8a2190a4b7a54e3cc700c9c33f5b6320004
artifact_snapshot: empty experiment-local index and validated directory at start
time_limit: unknown
verification_command: bash pipeline/verify.sh
success: true
```

## Request

Create demonstrable evidence for startup outreach around the proposed RH-related shortcut.

## Target

At prime 13 and orbit length four, prove that the optimum equals the seven-price minimum for every nonnegative real capacity vector. Exhibit an input where dropping a price gives the wrong optimum.

## Result

Lean accepted both the maximum and the counterexample. The counterexample gives 4 with seven prices and 16 when the unrotated mixed price is removed. [Case study](../README.md)

## Decisions and reasoning

Fixed prime 13 because the guide exhibits a four-site orbit there. Modeled the published primal constraints, so the result covers attainability and the upper bound. The earlier conversation supplied the candidate prices. Ordinary proof development used an initially empty local artifact index. No artifact IDs influenced the proof. This was a single demonstration with no memory comparison.

## What worked

Split by the cheapest price, construct a feasible optimum for each of three price families, and use rotation for the remaining cases. Each price also bounds every feasible flow by a linear inequality.

## What failed

The first compilation reported `error: unsolved goals` with conjunctions still present and vector lookups such as `![...] 2` unreduced. Grouped the conjunction splitting explicitly and changed the price selector to match the finite index value before running the arithmetic tactic.

## Reusable observations

A fastest-looking formula can still omit an essential price. A concrete counterexample complements the all-input correctness theorem.

## Evidence

[Lean proof](../../../lean/Research/Projects/FourSiteFlow.lean) · [Full verification](../verification.log) · [Transitive axiom check](../axioms.log) · [Source, §III.5, equation (III.95)](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf)

## Remaining limitations

The source comparison is a manual transcription. No formal bridge to the upstream development, independent expert review, blind critic verdict, runtime comparison, all-primes proof or originality determination was obtained.

## Metrics

Two direct Lean compilations and one full verification run. One additional Lean invocation printed theorem types and axioms. Zero Aristotle calls. The transcript reports 42 seconds for building the new module in this cached build. Total wall-clock time, token usage and cost are unknown. Semantic review consisted of manually checking the four cyclic constraints, step costs, incoming flows, nonnegativity and objective against the displayed source problem.
