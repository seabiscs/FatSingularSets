"""Check source coverage, packaging invariants and the independent statement fixture."""
from pathlib import Path
import csv
import json
import re
import sys

project = Path(__file__).resolve().parents[1]
def read(p):
    return (project / p).read_text(encoding="utf-8")

def require(condition, message):
    if not condition:
        sys.exit(message)

def module(p):
    return ".".join(p.with_suffix("").parts)

def imports(text):
    return set(re.findall(r"^(?:(?:public|private|meta) )*import\s+(?:all\s+)?([\w.]+)", text, re.M))

owned = {module(p.relative_to(project)) for p in (project/"FatSingularSets").rglob("*.lean")}
exported = imports(read("FatSingularSets.lean"))
require(owned == exported, f"Umbrella import mismatch {owned ^ exported}")
candidate = (project / "comparator.json").is_file()
if candidate:
    config = json.loads(read("comparator.json"))
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "Wrong comparison modules")
    require(set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected Comparator trust configuration")
    require(len(config["theorem_names"]) == 2, "Expected two root statements")
    require(imports(read("Solution.lean")) == {"FatSingularSets.Frozen.Theorem11",
                                             "FatSingularSets.Frozen.Corollary12"},
            "Unexpected Solution imports")
    require(all(i.startswith("Mathlib.") for i in imports(read("Challenge.lean"))),
            "Challenge must import only Mathlib directly")
    require(len(read("Challenge.lean").splitlines()) <= 1000 and
            (project / "Challenge.lean").stat().st_size <= 102400, "Oversized Challenge")

def lean_files(folder):
    for p in folder.iterdir():
        if p.name in {".lake", ".git"}:
            continue
        if p.is_dir():
            require(not p.is_symlink(), f"Unexpected directory symlink at {p}")
            yield from lean_files(p)
        elif p.suffix == ".lean":
            require(not p.is_symlink(), f"Lean source symlink at {p}")
            yield p.relative_to(project)

# This lexical check is deliberately conservative. Lean checks the transitive proof dependencies.
forbidden = re.compile(r"\b(?:sorry|sorryAx|native_decide|unsafe|implemented_by|ofReduceBool)\b")
files = sorted(lean_files(project))
for p in files:
    text = read(p)
    require(p.name == "lakefile.lean" or text.startswith("module\n"), f"Module header missing in {p}")
    require(len(text.splitlines()) <= 10000, f"Source too long in {p}")
    slots = candidate and p == Path("Challenge.lean")
    if not slots:
        require("Challenge" not in imports(text), f"Challenge imported by {p}")
    tokens = forbidden.findall(text)
    # Exclude documentation and diagnostics for the two common English words.
    code = re.sub(r'/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"', ' ', text, flags=re.S)
    tokens.extend(re.findall(r"\b(?:axiom|admit)\b", code))
    require(tokens == (["sorry", "sorry"] if slots else []), f"Review {p} for {tokens}")

with (project / "audit/source-map.tsv").open(encoding="utf-8") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
audit = read("scripts/CheckProofAxioms.lean")
expected = {f"l.{i}" for i in range(1,17)} | {f"p.{i}" for i in range(1,8)}
expected |= {f"r.{i}" for i in range(1,6)} | {"t.1", "c.1", "d.1", "pointwise sharpness", "(4.15)₃"}
require(expected <= {r["label_or_topic"] for r in rows}, "Incomplete manuscript index")
for row in rows:
    p, name = Path(row["source_file"]), row["lean_theorem"]
    decl = read(p).splitlines()[int(row["lean_line"]) - 1]
    require(decl.startswith("theorem ") and decl.split()[1].split(".")[-1] == name.split(".")[-1],
            f"Stale index for {name}")
    require("(" + chr(96) + name + ", " + chr(96) + module(p) + ")" in audit,
            f"Missing export guard for {name}")
print(f"PASS {len(owned)+1} project modules, {len(rows)} manuscript index entries, "
      f"{len(files)} Lean source files, zero proof placeholders.")
if candidate:
    print("Independent Challenge only: two unproved statement slots.")
