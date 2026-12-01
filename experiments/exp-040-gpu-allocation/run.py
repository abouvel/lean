"""Run the allocation packet through the repository's isolated single-job API."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import textwrap

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[1]
sys.path.insert(0, str(ROOT / "pipeline"))

from engine import CONFIG_FILES, Engine, ownership, save
from passes import run_condition
from run import checked_record, digest, prerequisites


def write_pdf(source, output):
    # The direct reviewer accepts paired text and PDF specifications.
    lines = [line for paragraph in source.splitlines()
             for line in (textwrap.wrap(paragraph, 84) or [""])]
    page = ["/Courier findfont 9 scalefont setfont", "42 790 moveto"]
    for line in lines:
        escaped = line.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
        page.append(f"({escaped}) show currentpoint exch pop 13 sub 42 exch moveto")
    subprocess.run(["ps2pdf", "-sPAPERSIZE=a4", "-", str(output)],
                   input="\n".join(page + ["showpage"]), text=True, check=True)


def prepare(directory, protocol):
    limits = protocol["time_limit"]
    config = {
        "name": directory.name, "task_id": protocol["task_id"], "conditions": ["stateless"],
        "model": protocol["model"], "reasoning_effort": protocol["reasoning_effort"],
        "image": "research-proof-pilot-ready:2026-10-19", "inputs": "inputs", "memory": "memory",
        "evaluator": "evaluator", "max_passes": limits["max_passes"], "builder_seconds": limits["prover"],
        "critic_seconds": limits["direct_critic"], "aristotle_enabled": False,
        "resources": {"cpus": 2, "memory": "12g", "pids": 256},
        "revision": {"mode": "calibration", "schema_version": 1,
                     "seconds": {k: limits[k] for k in ("planner", "formalizer", "prover", "translator", "judge")},
                     "construction_policy": "Implement both specified rules for arbitrary positive weight triples."},
    }
    directory.mkdir()
    inputs, evaluator = directory / "inputs", directory / "evaluator"
    inputs.mkdir()
    evaluator.mkdir()
    (directory / "memory").mkdir()
    source = (PACKET / "source.txt").read_text()
    save(inputs / "source.txt", source)
    write_pdf(source, inputs / "source.pdf")
    save(inputs / "PROMPT.txt", "Formalize /spec/source.txt in Research/Submission.lean. Use kernel-checkable proofs.\n")
    save(evaluator / "REVIEWER.txt", "Audit /spec/source.txt against the candidate. Inspect rounding, ties, the witness and the unrestricted theorems on the actual priority allocation.\n")
    save(evaluator / "requirements.json", {"schema_version": 1, "requirements": [
        {"id": name, "description": desc} for name, desc in zip(
            ("counterexample", "construction", "guarantee"), protocol["acceptance_tests"][:3])],
        "defect_categories": [{"id": "missing-obligation", "description": "Missing or weakened target."},
                              {"id": "incorrect-policy", "description": "Different allocation rule."}]})
    for name in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(ROOT / name, evaluator / name)
    # Isolated candidates live directly under Research/ in the build workspace.
    library = (ROOT / "lakefile.toml").read_text().splitlines()
    save(evaluator / "lakefile.toml", "\n".join(line for line in library
         if not line.startswith(("srcDir =", "globs ="))) + "\n")
    save(evaluator / "Research.lean", "import Research.Submission\n")
    shutil.copyfile(ROOT / "pipeline/verify.sh", evaluator / "verify.sh")
    work = directory / "stateless/workspace"
    for name in ("Research", ".lake/packages"):
        (work / name).mkdir(parents=True)
    for name in CONFIG_FILES:
        shutil.copyfile(evaluator / name, work / name)
    save(work / "Research/Submission.lean", "import Mathlib\n")
    output = directory / "stateless/output"
    output.mkdir()
    ownership(output)
    ownership(work)
    save(directory / "experiment.json", config)
    files = [p for p in directory.rglob("*") if p.is_file()]
    files += [PACKET / name for name in ("protocol.json", "source.txt", "run.py")]
    files += [p for p in (ROOT / "pipeline").rglob("*") if p.is_file() and
              (p.suffix in {".py", ".sh", ".lean"} or p.name.startswith("Dockerfile")) and "tests" not in p.parts]
    save(directory / "frozen-manifest.json", {
        "starting_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "hashes": {str(p.relative_to(ROOT)): digest(p) for p in sorted(files)}})
    return config


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="fresh experiment-local run directory, e.g. run-002")
    args = parser.parse_args()
    if not args.name.startswith("run-") or not args.name.replace("-", "").isalnum():
        parser.error("expected a run name such as run-002")
    directory = PACKET / args.name
    config = prepare(directory, json.loads((PACKET / "protocol.json").read_text()))
    lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0"
    packages = ROOT / ".lake/packages"
    auth = Path(os.environ.get("RESEARCH_CODEX_AUTH", "/mnt/c/Users/austi/.codex/auth.json"))
    prerequisites(config, lean, packages, auth, online=True)
    save(directory / "runtime.json", {"image_id": subprocess.check_output(
        ["docker", "image", "inspect", "--format", "{{.Id}}", config["image"]], text=True).strip()})
    engine = Engine(directory, config, lean, packages, auth, lambda: checked_record(directory))
    try:
        engine.preflight()
        engine.connectivity()
        result = run_condition(engine, "stateless")
        print(result["outcome"], flush=True)
        return 0 if result["success"] else 1
    finally:
        engine.cleanup()


if __name__ == "__main__":
    sys.exit(main())
