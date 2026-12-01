# Seven calculations for a four-site problem in the Riemann hypothesis proof literature

An optimization problem in Michael Rubinstein’s guide asks how much flow four sites can support. At prime 13, seven weighted sums of the four capacities suffice. We formalized this rule in Lean and proved it returns the exact maximum for **every nonnegative real capacity vector**. Prime 13 is an explicit four-site example in the guide. [Rubinstein’s guide, version 2, §III.5, equation (III.95), and the worked example at prime 13](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf)

## A one-minute demo

Give the four sites capacities of **2211, 1, 13 and 15**. The seven calculations return **160, 16, 2224, 4, 184, 172 and 2200**. The smallest is 4. Remove the fourth calculation and the answer jumps to 16. Lean certifies that 4 units can actually be routed and that any attempt to route more exceeds a capacity. The same theorem covers ties, zero capacities and arbitrarily large capacities. [Theorem and counterexample](../../lean/Research/Projects/FourSiteFlow.lean)

## What the verifier checks

Each unit leaving a site consumes either 13 units of local capacity for a one-step move or 2197 for a three-step move. Its destination also spends one unit. Each of the seven prices bounds every feasible flow from above. For whichever price is lowest, the proof constructs a feasible flow that reaches it. These two facts give exact equality with the original optimization problem at the chosen prime.

The proof was written with Codex and checked by the repository’s Lean verification gate. Its connection to the publication comes from transcribing the displayed optimization problem. The source comparison was manual. The demo measures correctness and makes no claim about originality or runtime savings. The formula for other primes remains a conjecture in this project.

## Reproduce

From the repository root with its pinned Lean toolchain and Mathlib dependencies installed, run these commands.

```bash
bash pipeline/verify.sh
lake env lean experiments/exp-038-four-site-flow/Audit.lean
```

The first command compiles the default library including the demo and scans its Lean sources. The second prints the two theorem statements and their transitive axioms. [Verification output](verification.log) · [Axiom audit](axioms.log) · [Run record](artifacts/2026-11-28-four-site-flow.md)
