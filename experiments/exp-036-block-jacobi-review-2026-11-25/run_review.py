"""Use the pipeline's fixed-candidate control on two Block Jacobi review scopes."""

import argparse
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

EXPERIMENT = Path(__file__).resolve().parent
ROOT = EXPERIMENT.parents[1]
sys.path.insert(0, str(ROOT / "pipeline"))

from binary_tree_control import read, run_case
from engine import CONFIG_FILES, Engine, ownership, save
from formal_context import extract, translation_bundle
from run import checked_record, prerequisites, validate_name

PACKET = ROOT / "experiments/exp-033-block-jacobi-proof-packets-2026-11-06/tasks/mixed-precision-block-jacobi"
SUBMISSION = ROOT / "lean/Research/Projects/BlockJacobi.lean"
CASE = "candidate"


def render_assembly_source(inputs):
    with TemporaryDirectory() as folder:
        work = Path(folder)
        shutil.copyfile(inputs / "source.txt", work / "source.txt")
        (work / "source.tex").write_text(r"""\documentclass[11pt]{article}
\usepackage[margin=0.7in]{geometry}
\usepackage{verbatim}
\pagestyle{empty}
\begin{document}
\small
\verbatiminput{source.txt}
\end{document}
""")
        subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                        "-interaction=batchmode", "source.tex"], cwd=work,
                       check=True, capture_output=True, timeout=30)
        shutil.copyfile(work / "source.pdf", inputs / "source.pdf")


def freeze(directory, scope, model):
    config = read(PACKET / "experiment.json")
    config.update(name=directory.name, task_id="block-jacobi-" + scope,
                  conditions=[CASE], model=model, max_passes=1)
    case = {
        "id": CASE,
        "expected": "pass" if scope == "assembly" else "fail",
        "targets": ["Research.BlockJacobi.correction_backward_error"],
        "construction_names": ["Research.BlockJacobi.assembleBlocks"],
    }
    directory.mkdir()
    shutil.copytree(PACKET / "evaluator", directory / "evaluator")
    shutil.copyfile(ROOT / "pipeline/verify.sh", directory / "evaluator/verify.sh")
    inputs = directory / "inputs"
    inputs.mkdir()
    if scope == "assembly":
        shutil.copyfile(EXPERIMENT / "assembly-source.txt", inputs / "source.txt")
        render_assembly_source(inputs)
        shutil.copyfile(EXPERIMENT / "assembly-requirements.json", directory / "evaluator/requirements.json")
        config["revision"]["construction_policy"] = (
            "Assemble the original blocks using the supplied layout and prove the global equation "
            "and exact bound from the local equations. The selected result is the assembly sublemma."
        )
    else:
        shutil.copyfile(PACKET / "inputs/source.txt", inputs / "source.txt")
        shutil.copyfile(PACKET / "inputs/source.pdf", inputs / "source.pdf")

    work = directory / CASE / "workspace"
    (work / "Research").mkdir(parents=True)
    (work / ".lake").mkdir()
    for filename in CONFIG_FILES:
        shutil.copyfile(directory / "evaluator" / filename, work / filename)
    shutil.copyfile(SUBMISSION, work / "Research/Submission.lean")
    (work / "Research.lean").write_text("import Research.Submission\n")
    (directory / CASE / "output").mkdir()
    ownership(work)
    ownership(directory / CASE / "output")

    save(directory / "experiment.json", config)
    save(directory / "protocol.json", {
        "task": scope,
        "acceptance_tests": ["The frozen candidate passes the formal gate and axiom audit.",
                             "Both reviewers return the predeclared verdict for the selected source."],
        "allowed_tools": "Isolated Lean, direct critic, and blind translator and judge. No prover.",
        "model": config["model"], "reasoning_effort": config["reasoning_effort"],
        "time_limits_seconds": {"critic": config["critic_seconds"], **{
            role: config["revision"]["seconds"][role] for role in ("translator", "judge")}},
        "experiment_kind": "fixed-candidate semantic evaluation",
        "memory_snapshot": [],
        "verification_command": "bash pipeline/verify.sh",
        "case": case,
    })
    files = [path for path in directory.rglob("*") if path.is_file()]
    shutil.copyfile(Path(__file__).resolve(), directory / "runtime-driver.py")
    files.append(directory / "runtime-driver.py")
    files.extend(path for path in (ROOT / "pipeline").rglob("*") if path.is_file()
                 and (path.suffix in {".py", ".sh", ".lean"} or path.name.startswith("Dockerfile"))
                 and "tests" not in path.parts)
    save(directory / "frozen-manifest.json", {
        "starting_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "hashes": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in sorted(files)},
    })
    return config, case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("assembly", "full"))
    parser.add_argument("--run", required=True)
    parser.add_argument("--model", default=read(PACKET / "experiment.json")["model"])
    parser.add_argument("--offline", action="store_true", help="Build and extract the bundle without model calls.")
    args = parser.parse_args()
    validate_name(args.run)
    directory = EXPERIMENT / args.run
    config, case = freeze(directory, args.scope, args.model)
    lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0"
    packages = ROOT / ".lake/packages"
    auth = Path(os.environ.get("RESEARCH_CODEX_AUTH", "/mnt/c/Users/austi/.codex/auth.json"))
    prerequisites(config, lean, packages, auth, online=not args.offline)
    engine = Engine(directory, config, lean, packages, auth, lambda: checked_record(directory))
    engine.stage_gate = lambda stage: nullcontext()
    started = time.monotonic()
    try:
        print("RUN", args.scope, args.run, flush=True)
        if args.offline:
            engine.evaluate()
            verification = read(directory / CASE / "evaluation/verification.json")
            if not verification["formal_gate_passed"]:
                raise RuntimeError("Offline candidate failed Lean verification.")
            context, audit = extract(engine, CASE, "final", evaluation=True)
            if not audit["passed"]:
                raise RuntimeError("Offline candidate failed its dependency audit.")
            bundle = translation_bundle(context, case)
            save(directory / "formal-bundle.json", bundle)
            save(directory / "offline-result.json", {
                "formal_gate_passed": True, "audit": audit,
                "candidate_hash": bundle["candidate_hash"],
                "direct_critic": "not_run", "roundtrip": "not_run",
                "wall_time_seconds": time.monotonic() - started,
            })
            print("OFFLINE PASS", bundle["candidate_hash"], flush=True)
            return 0
        score = run_case(engine, case)
        save(directory / "scorecard.json", {"schema_version": 1, "jobs": [score]})
        print("RESULT", score["lean_verification"], score["direct_critic"], score["roundtrip"],
              "expected", case["expected"], "met", score["control_passed"], flush=True)
    except Exception as error:
        save(directory / "run-error.json", {
            "error": str(error), "wall_time_seconds": time.monotonic() - started,
        })
        raise
    finally:
        if not args.offline:
            engine.cleanup()
    return 0 if score["control_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
