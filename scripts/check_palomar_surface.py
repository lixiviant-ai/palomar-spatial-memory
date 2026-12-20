"""Audit Lean source consistency and the kernel dependencies of all compared theorems."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from generate_challenge import ROOT, NS, records, generate
from generate_solution import ALLOWED, comparator

FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by|extern|run_tac|sorryAx)\b")
IMPORT = re.compile(r"^(?:public +)?import +(.+)$", re.M)


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL: " + message)


def read(path):
    return path.read_text(encoding="utf-8")


def code(text):
    """Ignore nested block and line comments (ordinary Lean source)."""
    pos = depth = 0
    out = []
    while pos < len(text):
        tag = text[pos:pos+2]
        if tag == "/-":
            depth += 1
            pos += 2
        elif depth and tag == "-/":
            depth -= 1
            pos += 2
            out.append(" ")
        elif not depth and tag == "--":
            pos = text.find("\n", pos)
            if pos < 0:
                break
        else:
            if not depth:
                out.append(text[pos])
            pos += 1
    require(not depth, "Unclosed block comment")
    return "".join(out)


def check_sources():
    c, s = [read(ROOT / (name + ".lean")) for name in ("Challenge", "Solution")]
    require(c == generate(), "Challenge is stale")
    require(s == generate(True), "Solution is stale")
    require(IMPORT.findall(c) == ["Mathlib"], "Challenge imports")
    require(IMPORT.findall(s) == ["Mathlib", "SpatialMemory"], "Solution imports")
    require(len(c.encode()) <= 102400 and len(c.splitlines()) <= 1000, "Challenge size")
    print(f"Challenge: {len(c.splitlines())} lines, {len(c.encode())} bytes")
    cs, ss = list(records(c)), list(records(s))
    require([(name, sig, doc) for name, sig, _, doc in cs] ==
            [(name, sig, doc) for name, sig, _, doc in ss], "Wrapper mismatch")
    require(all(c[a:b].strip() == "sorry" for _, _, (a, b), _ in cs), "Unexpected Challenge proof")
    names = [NS + "." + it[0] for it in cs]
    require(json.loads(read(ROOT / "comparator.json")) == comparator(c), "Comparator mismatch")
    print(len(names), "identical theorem statements in comparator order")
    files = sorted(f for lib in ("SpatialMemory", "R4") for f in (ROOT / lib).rglob("*.lean"))
    expected = sorted(".".join(f.relative_to(ROOT).with_suffix("").parts) for f in files)
    actual = IMPORT.findall(read(ROOT / "SpatialMemory.lean"))
    require(sorted(actual) == expected, "Library imports differ: " + str(set(actual) ^ set(expected)))
    for f in files + [ROOT / (x + ".lean") for x in ("Challenge", "Solution", "SpatialMemory")]:
        text = read(f)
        if f.name == "Challenge.lean":
            text = text.replace("  sorry\n", "")
        hit = FORBIDDEN.search(code(text))
        if hit:
            raise SystemExit(f"FAIL: {f.name}: {hit.group()}")
        require(all(line == line.rstrip() for line in text.splitlines()), "Trailing whitespace in " + f.name)
    print(len(files), "proof modules scanned, root covers every library source")
    return names


def audit(names, log):
    body = "import Solution\n" + "".join("#print axioms " + x + "\n" for x in names)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Audit.lean"
        src.write_text(body, encoding="utf-8", newline="\n")
        proc = subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", str(src)],
                              cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    report = proc.stdout + proc.stderr
    if log:
        log.write_text(report, encoding="utf-8")
    require(proc.returncode == 0, report)
    found = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report))
    for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
        found[name] = ""
    require(set(found) == set(names), "Incomplete axiom report: " + str(set(names) ^ set(found)))
    for name, body in found.items():
        extras = set(body.replace(",", " ").split()) - set(ALLOWED)
        require(not extras, f"{name}: {extras}")
    print(len(names), "theorems checked for standard axioms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--no-axioms", action="store_true")
    parser.add_argument("--axiom-log", type=Path)
    args = parser.parse_args()
    selected = check_sources()
    if args.no_axioms:
        print("Source checks complete. Axioms not checked.")
    else:
        audit(selected, args.axiom_log)
        print("PASS")
