"""Print a Markdown proof ledger. Send compiler logs to stderr; fail closed."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = ROOT / "experiments/exp-033-block-jacobi-proof-packets-2026-11-06/original/main.tex"
SHA256 = "6e61d2a17d4ffe5ca618a4db312c205ae83bf4902f02aa6b85c880d01bcc4bb1"
PREFIX = "Research.Projects.BlockJacobi"
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def run(args, source=None):
    return subprocess.run(args, cwd=ROOT, input=source, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)


def audit(module, names):
    # Inspect transitive proof dependencies and require an actual theorem declaration.
    source = f"""import {module}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for s in ({json.dumps(names, ensure_ascii=False)} : List String) do
    let n := s.toName
    let some (.thmInfo _) := env.find? n | continue
    let (_, st) := (CollectAxioms.collect n |>.run env).run {{}}
    liftIO <| IO.println ("AUDIT " ++ (toJson (s, st.axioms.map Name.toString)).compress)
"""
    proc = run(["lake", "env", "lean", "--stdin"], source)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        return {name: ("audit error", "") for name in names}
    records = dict(json.loads(line[6:]) for line in proc.stdout.splitlines() if line.startswith("AUDIT "))
    results = {}
    for name in names:
        if name not in records:
            results[name] = ("missing theorem", "")
        else:
            deps = set(records[name])
            results[name] = ("unapproved axioms" if deps - STANDARD else "proved", ", ".join(sorted(deps)))
    return results


def compiler_errors(output):
    """Attribute Lean diagnostic locations to declarations, including dependencies."""
    errors = []
    for path, line, column, message in re.findall(
        r"^error: (lean/[^\n]+?\.lean):(\d+):(\d+): (.+)$", output, re.M
    ):
        prefix = (ROOT / path).read_text(encoding="utf-8").splitlines()[:int(line)]
        decls = re.findall(
            r"^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|def|structure|inductive) ([^\s(:]+)",
            "\n".join(prefix), re.M,
        )
        decl = decls[-1] if decls else "<module>"
        errors.append((path, decl, f"{decl} at {path}:{line}:{column} — {message}"))
    return errors


def main():
    with (HERE / "targets.tsv").open(encoding="utf-8", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    tex = SOURCE.read_bytes()
    active = re.sub(r"\\begin\{comment\}.*?\\end\{comment\}", "", tex.decode(), flags=re.S)
    active = re.sub(r"(?<!\\)%[^\n]*", "", active)
    labels = re.findall(r"\\label\{((?:theorem|lemma|corollary):[^}]+)\}", active)
    if hashlib.sha256(tex).hexdigest() != SHA256 or labels != [r["Source"] for r in rows if ":" in r["Source"]]:
        sys.exit("Manuscript or claim list changed. Reconcile the ledger with the source.")
    gate = run(["bash", "pipeline/verify.sh"])
    print(gate.stdout, file=sys.stderr)
    if gate.returncode == 0:
        results = audit(PREFIX + ".Manuscript", [r["Declaration"] for r in rows])
    else:
        # An old .olean can survive a failed build. Rebuild each module before
        # inspecting it, and retain the diagnostic for every blocked target.
        results = {}
        for suffix in dict.fromkeys(r["Module"] for r in rows):
            module = ".".join(filter(None, (PREFIX, suffix)))
            names = [r["Declaration"] for r in rows if r["Module"] == suffix]
            build = run(["lake", "build", module])
            if build.returncode:
                print(build.stdout, file=sys.stderr)
                errors = compiler_errors(build.stdout)
                for name in names:
                    direct = [msg for path, decl, msg in errors
                              if path == "lean/" + module.replace(".", "/") + ".lean"
                              and decl == name.rsplit(".", 1)[-1]]
                    messages = direct or [msg for _, _, msg in errors]
                    results[name] = ("proof error" if direct else "build blocked",
                                     "<br>".join(dict.fromkeys(messages)) or "see compiler log")
            else:
                results.update(audit(module, names))
    print("# Manuscript verification\n")
    print(f"Manuscript SHA-256 `{SHA256}`\n")
    files = [ROOT / "lean-toolchain", ROOT / "lake-manifest.json", ROOT / "lakefile.toml",
             ROOT / "lean/Research/Projects/BlockJacobi.lean", HERE / "targets.tsv",
             *sorted((ROOT / "lean/Research/Projects/BlockJacobi").glob("*.lean"))]
    hashes = [(p.relative_to(ROOT).as_posix(), hashlib.sha256(p.read_bytes()).hexdigest()) for p in files]
    fingerprint = hashlib.sha256(json.dumps(hashes).encode()).hexdigest()
    print(f"Proof sources, target list and Lake configuration SHA-256 `{fingerprint}`\n")
    print("Repository gate **" + ("failed" if gate.returncode else "passed") + "**.\n")
    for heading, named in [("Named results", True), ("Supporting lemmas", False)]:
        print(f"## {heading}\n\n| Source or obligation | Lean declaration | Status | Axioms or diagnostic |")
        print("| --- | --- | --- | --- |")
        for row in rows:
            label, suffix, name = row["Source"], row["Module"], row["Declaration"]
            if (":" in label) != named:
                continue
            state, detail = results[name]
            source = ROOT / "lean/Research/Projects/BlockJacobi"
            path = (source / suffix if suffix else source).with_suffix(".lean")
            relative = Path(os.path.relpath(path, HERE)).as_posix()
            detail = detail.replace("|", "\\|")
            print(f"| {label} | [{name}]({relative}) | {state} | {detail} |")
        print()
    return int(bool(gate.returncode) or any(state != "proved" for state, _ in results.values()))


if __name__ == "__main__":
    sys.exit(main())
