"""Verify the Lean release against a local copy of the exact manuscript."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
META = ROOT / "audit" / "manuscript.json"


def verify(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_sources(meta):
    for name, digest in meta["lean_files"].items():
        verify(sha256((ROOT / name).read_bytes()).hexdigest() == digest,
               f"Lean file changed: {name}")
    with (ROOT / "audit" / "source-map.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = {row["lean_theorem"] for row in rows}
    verify(len(names) == len(rows) == meta["indexed_theorems"], "Wrong source index")
    for item in meta["items"]:
        matching = [r["lean_theorem"] for r in rows if int(r["manuscript_line"]) == item["first"]]
        verify(matching and matching == item["index"], f"Check {item['number']}")
    verify(meta["display"]["theorem"] in names, "Missing derivative estimates")
    print(f"PASS {len(meta['items'])} numbered items, {len(names)} indexed theorems, "
          f"{len(meta['lean_files'])} pinned Lean files.")


def verify_tex(meta, path):
    raw = path.read_bytes()
    verify(sha256(raw).hexdigest() == meta["sha256"], "Different manuscript SHA-256.")
    lines = raw.decode("utf-8").splitlines()
    for item in meta["items"] + [meta["display"]]:
        block = "\n".join(lines[item["first"] - 1:item["last"]])
        verify(sha256(block.encode()).hexdigest() == item["sha256"],
               f"Source range changed for {item['number']}.")
    keys = set(re.findall(r"\\bibitem(?:\[[^\]]+\])?\{([^{}]+)\}", raw.decode("utf-8")))
    used = {key.strip() for group in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^{}]+)\}",
                                                raw.decode("utf-8")) for key in group.split(",")}
    verify(used <= keys, f"Unresolved keys: {sorted(used - keys)}")
    print(f"PASS Exact source, all numbered ranges, (4.15) and {len(used)} cited keys.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", nargs="?", type=Path, help="Local manuscript for optional source check")
    args = parser.parse_args()
    metadata = json.loads(META.read_text(encoding="utf-8"))
    verify_sources(metadata)
    if args.tex is not None:
        verify_tex(metadata, args.tex)
