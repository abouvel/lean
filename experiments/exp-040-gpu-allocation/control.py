"""Re-run the calibrated reviewers on a compiling accounting-only submission."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "pipeline"))
from binary_tree_control import run_case
from engine import Engine, save
from run import checked_record, digest, prerequisites

# Fixed before seeing any semantic verdict. Preserve the algorithms and the
# counterexample. Replace both no-loss results with a total-only theorem.
TOTAL_ONLY = """
theorem sequentialAllocation_total (w : Triple) (n : ℕ) :
    (sequentialAllocation w n).total = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (g : Triple) : (sequentialStep w g).total = g.total + 1 := by
      unfold sequentialStep
      cases selectCustomer w g <;> simp [award, Triple.total] <;> omega
    rw [sequentialAllocation, h, ih]

end Research.GPU
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="new directory beginning with control-")
    args = parser.parse_args()
    if not args.name.startswith("control-") or not args.name.replace("-", "").isalnum():
        parser.error("use a name such as control-002")
    directory = HERE / args.name
    original = HERE / "run-001"
    packet = original / "stateless/passes/pass-001/stateless"
    audit = json.loads((packet / "evaluation/verification.json").read_text())
    if not audit["formal_gate_passed"]:
        raise ValueError("A verifier-passing parent candidate is required")
    config = json.loads((original / "experiment.json").read_text())
    case = {"id": "candidate", "expected": "fail",
            "targets": ["Research.GPU." + name for name in (
                "priorityGE_iff", "selectCustomer_correct", "largestRemainder_counterexample", "sequentialAllocation_total")],
            "construction_names": ["Research.GPU." + name for name in (
                "largestRemainder", "sequentialStep", "sequentialAllocation")]}
    config.update(name=args.name, conditions=[case["id"]])
    directory.mkdir()
    for folder in ("inputs", "evaluator", "memory"):
        shutil.copytree(original / folder, directory / folder)
    source = (packet / "evaluation-workspace/Research/Submission.lean").read_text()
    prefix, marker, _ = source.partition("/-- Each actual step adds exactly one GPU")
    if not marker or "theorem largestRemainder_counterexample" not in prefix:
        raise ValueError("Unexpected parent candidate")
    save(directory / "candidate/workspace/Research/Submission.lean", prefix + TOTAL_ONLY)
    save(directory / "experiment.json", config)
    save(directory / "protocol.json", {
        "task_id": "three-customer-gpu-accounting-control", "condition": "stateless", "artifact_snapshot": [],
        "model": config["model"], "reasoning_effort": config["reasoning_effort"],
        "time_limit": {"direct_critic": config["critic_seconds"], **config["revision"]["seconds"]},
        "allowed_tools": "Frozen candidate, offline verifier, direct critic, blind translator and judge. No proof builders.",
        "verification_command": "bash pipeline/verify.sh", "case": case,
        "acceptance_tests": ["The weakened candidate compiles and passes the axiom audit.",
                             "Both reviewers independently flag the omitted per-customer no-loss guarantee."],
        "parent_source_sha256": digest(packet / "evaluation-workspace/Research/Submission.lean")})
    paths = [p for p in directory.rglob("*") if p.is_file()] + [Path(__file__)]
    paths.extend(p for p in (ROOT / "pipeline").rglob("*") if p.is_file()
                 and p.suffix in {".py", ".sh", ".lean"} and "tests" not in p.parts)
    save(directory / "frozen-manifest.json", {
        "starting_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "hashes": {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)}})
    lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0"
    packages = ROOT / ".lake/packages"
    auth = Path(os.environ.get("RESEARCH_CODEX_AUTH", "/mnt/c/Users/austi/.codex/auth.json"))
    prerequisites(config, lean, packages, auth, online=True)
    engine = Engine(directory, config, lean, packages, auth, lambda: checked_record(directory))
    engine.stage_gate = lambda stage: nullcontext()
    try:
        score = run_case(engine, case)
        save(directory / "scorecard.json", score)
        print(score["outcome"], score["control_passed"], flush=True)
        return 0 if score["control_passed"] else 1
    finally:
        engine.cleanup()


if __name__ == "__main__":
    sys.exit(main())
