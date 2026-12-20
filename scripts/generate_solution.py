"""Generate the checked wrappers and ordered comparator from the public source."""
import json
from generate_challenge import NS, ROOT, generate, records, write

ALLOWED = ["propext", "Quot.sound", "Classical.choice"]


def comparator(challenge):
    return dict(challenge_module="Challenge", solution_module="Solution",
                theorem_names=[NS + "." + name for name, *_ in records(challenge)],
                permitted_axioms=ALLOWED)


if __name__ == "__main__":
    src = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    if src != generate():
        raise SystemExit("Regenerate Challenge.lean first")
    write("Solution.lean", generate(True))
    data = comparator(src)
    write("comparator.json", json.dumps(data, indent=2) + "\n")
    print(f"Solution and comparator: {len(data['theorem_names'])} statements")
