"""Rebuild the standalone HTML receipt from the recorded runs and executable Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HTML = HERE / "index.html"
EXPERIMENT = ROOT / "experiments/exp-040-gpu-allocation"
RUN = EXPERIMENT / "run-001"
CONTROL = EXPERIMENT / "control-001"
STEP = RUN / "stateless/passes/pass-001/stateless"
STANDARD = ROOT / "lean/Research/Projects/GPUAllocation.lean"
ROLLOUT = ROOT / "lean/Research/Projects/GPURollout.lean"
TAG = r'(<script type="application/json" id="data">).*?(</script>)'


def read(path):
    return json.loads(path.read_text())


def evidence():
    record = read(RUN / "comparison.json")["conditions"]["stateless"]
    original = record["passes"][0]
    control = read(CONTROL / "candidate/result.json")["record"]["passes"][0]
    if not record["success"] or len(record["passes"]) != 1 or not read(CONTROL / "scorecard.json")["control_passed"]:
        raise ValueError("The two frozen demo acceptance tests did not pass")
    if STANDARD.read_bytes() != (STEP / "evaluation-workspace/Research/Submission.lean").read_bytes():
        raise ValueError("Library proof differs from the reviewed candidate")
    build = subprocess.run(["bash", "pipeline/verify.sh"], cwd=ROOT, capture_output=True, text=True, check=True)
    if "Verification passed:" not in build.stdout:
        raise ValueError("Full library verification did not report success")
    table = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "--run", str(HERE / "Export.lean")], cwd=ROOT, text=True))
    rows = table["rows"]
    if [r["capacity"] for r in rows] != list(range(4, 17)) or table["weights"] != [5, 3, 1]:
        raise ValueError("Unexpected witness or export range")
    values = {rule: {r["capacity"]: r[rule] for r in rows} for rule in ("old", "fixed")}
    if ([values["old"][n] for n in (4, 5)] != [[2, 1, 1], [3, 2, 0]] or
            [values["fixed"][n] for n in (4, 5)] != [[2, 1, 1], [3, 1, 1]]):
        raise ValueError("Replay no longer matches the narrated result")
    for i, row in enumerate(rows):
        if any(sum(row[rule]) != row["capacity"] for rule in values):
            raise ValueError("Displayed capacity mismatch")
        if i and any(a > b for a, b in zip(rows[i-1]["fixed"], row["fixed"])):
            raise ValueError("Displayed rollout revoked a GPU")

    reviews, reports = [], {}
    for label, attempt, root in (("Full proof", original, STEP),
                                 ("Accounting only", control, CONTROL / "candidate")):
        verification = attempt["verification"]
        direct, blind = attempt["direct_report"], attempt["roundtrip"]
        if not verification["formal_gate_passed"] or not verification["formal_audit"]["passed"]:
            raise ValueError("Unverified candidate")
        words = {"pass": "Accepted", "fail": "Rejected"}
        reviews.append([label, "Passed", words[direct["overall_verdict"]], words[blind["overall_verdict"]]])
        reports[label] = {
            "verification": verification, "direct_review": direct, "roundtrip_judgment": blind,
            "blind_translation": read(root / "roles/translator/translation.json"),
            "candidate_source": (root / "evaluation-workspace/Research/Submission.lean").read_text()}
    receipt = {
        "experiment": EXPERIMENT.name, "protocol": read(EXPERIMENT / "protocol.json"),
        "original_english_brief": (EXPERIMENT / "source.txt").read_text(),
        "control_protocol": read(CONTROL / "protocol.json"), "measured_run_metrics": record["metrics"],
        "production_sha256": hashlib.sha256(STANDARD.read_bytes()).hexdigest(), "reports": reports,
        "rollout_extension": ROLLOUT.read_text(), "lean_replay": table,
        "library_gate": (EXPERIMENT / "library-verification.log").read_text()}
    minutes, seconds = divmod(round(record["metrics"]["wall_time_seconds"]), 60)
    return {**values, "weights": table["weights"], "fifthWinner": "A", "reviews": reviews,
            "duration": f"{minutes} min {seconds} sec",
            "rounding": "At four GPUs, C has the largest leftover fraction (4/9). At five, A and B have 7/9 and 6/9. They take both extras. C’s 5/9 buys it nothing.",
            "credit": "The run started with an English brief and an empty Lean submission. The brief supplied both rules and the 4-to-5 challenge. The pipeline found weights 5, 3 and 1, implemented the rules and proved the result on its first pass.",
            "scope": "Three teams, fixed positive integer weights, identical GPUs. The run proved the sequential rule from an empty pool and proved that one step preserves any incumbent split. The demo adds a checked rollout from the live four-GPU allocation. Runtime, utilization and proportional fairness are outside the proved claim.",
            "checks": [
                "Both submissions passed a clean Lean build, source scans and an axiom-dependency audit.",
                "A direct reviewer read the code and brief. A blind translator saw the formal result alone. A separate judge compared that translation with the brief.",
                "Both review paths accepted the full proof and rejected the deliberately weakened submission. This is one controlled comparison."],
            "proof": STANDARD.read_text() + "\n\n-- Demo rollout extension\n" + ROLLOUT.read_text(),
            "provenance": "This rounding effect is the Alabama paradox. The GPU scenario is a model of an allocation decision. Every split shown here was exported by Lean.",
            "links": [["Apportionment history · U.S. Census Bureau", "https://www.census.gov/topics/public-sector/congressional-apportionment/about/historical-perspective.html"]],
            "receipt": receipt}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the existing embedded receipt")
    args = parser.parse_args()
    data = json.dumps(evidence(), ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    current = HTML.read_text()
    updated, count = re.subn(TAG, lambda match: match[1] + data + match[2], current, flags=re.S)
    if count != 1:
        raise ValueError("Expected one embedded receipt")
    if args.check:
        if updated != current:
            raise SystemExit("Stale demo receipt")
    else:
        HTML.write_text(updated)
    print("Checked two reviewed candidates and 26 Lean allocation outputs.")


if __name__ == "__main__":
    main()
