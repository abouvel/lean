"""Local summaries of proof-pipeline failures. Raw logs remain the evidence."""

from contextlib import contextmanager
from pathlib import Path
import re
import subprocess


REVISED = ("planner", "formalizer", "formal_context", "prover", "verification",
           "formal_audit", "direct_critic", "translation_bundle", "translator", "judge")
LEGACY = ("builder", "verification", "direct_critic")
SCAN_FAILURES = {
    "unresolved proof placeholder found": ("placeholder_scan", r"\b(?:sorry|admit)\b"),
    "project-defined axiom found": ("axiom_scan", r"^\s*axiom\s"),
    "source scan could not complete": ("source_scan", None),
    "Lean source directory is missing": ("source_layout", None),
}
LOCATION = re.compile(r"^(?:(?:error|warning):\s+)?([\w./-]+\.lean:\d+(?::\d+)?):\s*(.*)$")


class StageTracker:
    def __init__(self, gate):
        self._gate = gate
        self.failed = None

    @contextmanager
    def gate(self, name):
        try:
            with self._gate(name):
                yield
        except Exception:
            if self.failed is None:
                self.failed = "direct_critic" if name == "critic" else name
            raise


def error_summary(error):
    if isinstance(error, subprocess.TimeoutExpired):
        return f"Process timed out after {error.timeout} seconds."
    if isinstance(error, subprocess.CalledProcessError):
        return f"Process exited with status {error.returncode}."
    if isinstance(error, OSError) and error.filename:
        return f"{error.strerror}: {Path(error.filename).name}"
    return str(error).split("\n", 1)[0][:300] or type(error).__name__


def failure(stage, message, evidence, *, code=None, location=None, skipped=()):
    result = {"stage": stage, "message": message, "evidence": str(evidence),
              "skipped_stages": list(skipped)}
    if code:
        result["code"] = code
    if location:
        result["location"] = location
    return result


def verification_failure(work, verification):
    log_path = work / "evaluation/verification.log"
    try:
        log = log_path.read_text(errors="replace").splitlines()
    except OSError:
        log = []
    location = next((match[1] for line in log if line.startswith("error:") and
                     (match := LOCATION.match(line))), None)
    if verification.get("stage") == "formalizer":
        return ("formal_context", "formalizer_audit",
                "The formalizer's Lean declarations failed to elaborate or pass the audit.", location)
    audit = verification.get("formal_audit", {})
    if audit.get("passed") is False:
        issues = [label for key, label in (
            ("unapproved_axioms", "unapproved axioms"),
            ("protected_source_failures", "changed prerequisite sources"),
            ("changed_declarations", "changed formalizer declarations"))
            if audit.get(key)]
        return ("formal_audit", "declaration_audit",
                "Trusted declaration audit failed" + (": " + ", ".join(issues) if issues else "") + ".", None)
    for reason, (code, pattern) in SCAN_FAILURES.items():
        message = f"Verification failed: {reason}."
        if message not in log:
            continue
        location = None
        if pattern:
            location = next((match[1] for line in reversed(log) if (match := LOCATION.match(line))
                             and not line.startswith("warning:") and re.search(pattern, match[2])), None)
        return "verification", code, message, location
    if verification.get("nontrivial_submission") is False and verification.get("build_and_scans_exit_code") == 0:
        return "verification", "empty_submission", "No nontrivial Lean submission was found.", None
    if verification.get("build_and_scans_exit_code") not in (None, 0):
        return "verification", "lean_build", "Lean build failed. See the verification log for compiler errors.", location
    return "verification", "formal_gate", "The formal verification gate failed.", location


def pass_diagnostic(result, job_root, condition, revised, failed_stage=None):
    status = result["status"]
    if status == "accepted":
        return None
    order = REVISED if revised else LEGACY
    base = Path(result.get("evidence", ".")) / condition
    work = (job_root / base).resolve()
    if not work.is_relative_to(job_root.resolve()):
        return None
    location = code = None
    if status == "formal_failed":
        stage, code, message, location = verification_failure(work, result.get("verification", {}))
        log = "evaluation/verification.log"
    elif status in ("critic_failed", "needs_human"):
        stage = "semantic_review" if revised else "direct_critic"
        report = result.get("report", {})
        direct = result.get("direct_report", {}).get("overall_verdict", "unknown") if revised else report.get("overall_verdict", "unknown")
        message = f"Direct critic: {direct}."
        if revised:
            judge = result.get("roundtrip", {}).get("overall_verdict", "unknown")
            message += f" Round-trip judge: {judge}."
        log = None
    else:
        original = result.get("error", "")
        stage = failed_stage or archived_stage(original)
        message = error_summary(original) if original else "Pipeline infrastructure failed."
        metrics = result.get("critic", {}) if stage == "direct_critic" else result.get("roles", {}).get(stage, {})
        if metrics.get("timed_out") is True or result.get("verification", {}).get("build_and_scans_exit_code") == 124:
            code = "timeout"
            if metrics.get("timed_out") is True:
                message = "The reviewer or agent exceeded its time limit."
        log = {
            "builder": "container.log", "verification": "evaluation/container.log",
            "formal_context": "formal-audit/formalizer/compiler.log",
            "formal_audit": "formal-audit/final/compiler.log", "direct_critic": "review/container.log",
            **{role: f"roles/{role}/container.log"
               for role in ("planner", "formalizer", "prover", "translator", "judge")},
        }.get(stage)
    skipped = order[order.index(stage) + 1:] if stage in order else ()
    evidence = base / log if log else base.parent / "pass.json"
    if not (job_root / evidence).is_file():
        evidence = base.parent / "pass.json"
    return failure(stage, message, evidence, code=code, location=location, skipped=skipped)


def archived_stage(message):
    if message.startswith("Critic service/process failed"):
        return "direct_critic"
    if message.startswith("Construction is absent"):
        return "translation_bundle"
    if message.startswith("Verification infrastructure"):
        return "verification"
    stage = message.removeprefix("Role service failed or timed out: ")
    return stage if stage in REVISED else "unknown"


def job_diagnostic(result, job_root):
    if result.get("diagnostic"):
        return result["diagnostic"]
    record = result.get("record", {})
    passes = record.get("passes", [])
    if passes:
        last = {"status": result["outcome"], **passes[-1]}
        revised = bool(record.get("time_limit", {}).get("revision") or last.get("roundtrip"))
        return last.get("diagnostic") or pass_diagnostic(
            last, job_root, result["condition"], revised)
    if result.get("error"):
        return failure("unknown", error_summary(result["error"]), "worker.log")
    return None


def describe(diagnostic):
    if not diagnostic:
        return ""
    stage = diagnostic["stage"]
    if diagnostic.get("code"):
        stage += "/" + diagnostic["code"]
    location = f" at {diagnostic['location']}" if diagnostic.get("location") else ""
    skipped = ", ".join(diagnostic["skipped_stages"])
    suffix = f" | skipped={skipped}" if skipped else ""
    return f" stage={stage}{location}: {diagnostic['message']}{suffix}"
