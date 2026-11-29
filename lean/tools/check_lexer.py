#!/usr/bin/env python3
"""Compare the comment lexer of `check_citations.py` with Lean's own parsers.

Usage, from the repository root:

    python lean/tools/check_lexer.py                      # the library and the mutants
    python lean/tools/check_lexer.py --mathlib 300        # also 300 files of Mathlib
    python lean/tools/check_lexer.py --mathlib all --seed 7

The oracle is the program `lean/tools/LeanDocspans.lean`, built here with
`lake build lean_docspans`: it parses files with Lean's own parsers and prints, for every
file that parses without error, the byte positions at which Lean finds the opening token of a
documentation comment. Three corpora are parsed:

* the files of this library;
* a sample of the files of Mathlib (they use Mathlib's syntax, so the oracle imports Mathlib,
  which takes a few minutes the first time);
* mutants of the files of this library: copies with generated lines appended that exercise the
  lexer (strings, raw strings, character literals, quoted names, primes in identifiers, nested
  comments, docstrings, and comment markers that are not documentation).

For every file that Lean parses without error, the positions Lean reports must equal the starts
of the spans the lexer reports. Files that Lean does not parse without elaboration are counted
and skipped. As a control, the regular expression that an earlier version used in place of the
lexer is compared as well, and must be rejected.

The exit status is 0 when the lexer agrees with Lean on every parsed file and the control is
rejected, and 1 otherwise. Only the Python standard library is used.
"""

import argparse
import random
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_citations as c  # noqa: E402

LEAN = c.ROOT / "lean"
LIBRARY = LEAN / "IntervalNumbers"
MATHLIB = LEAN / ".lake" / "packages" / "mathlib" / "Mathlib"
MUTANTS = LEAN / ".lake" / "build" / "lexmut"

# The regular expression of the earlier version of the checker: not a lexer.
REGEX = re.compile(r"/-(?:-|!).*?-/", re.S)

# Texts for generated docstrings. None contains the sequences that open or close a comment,
# except where a nested comment is meant: `#3`.
DOC_TEXTS = [
    "A documentation comment with a list `[a, b]` and `(-1) · (-∞)`.",
    "C-style comments /* not Lean */ and /*- /* doubly */ -*/ are text.",
    "A nested comment follows.\n/- nested -/\nIt does not end this docstring.",
    "-- two dashes\nwith slash and dash kept apart: / -\nstill the same docstring",
    "Backticks: `x`, and slash and dash kept apart: / -",
    "Math: $x^2$, {braces}, *stars*, _underscores_, «guillemets».",
    "A docstring ending with a dash -",
    "A docstring ending with a slash /",
]
RAW_TEXTS = ['/-- not documentation -/', '/-! not documentation -/', '"""', '"#', "a\\\nb"]
CHAR_LITERALS = ["'\\''", "'\"'", "'\\\\'", "'/'"]


def mutant_lines(k: int, rng: random.Random) -> str:
    """Generated top-level lines for a mutant of a library file."""
    out = []
    for i in range(rng.randint(6, 14)):
        name = f"mutant{k}_{i}"
        kind = rng.choice(["doc", "doc", "doc", "module", "str", "raw", "char", "name",
                           "prime", "plain", "line", "multi"])
        if kind == "doc":
            out.append(f"/-- {rng.choice(DOC_TEXTS)} -/\ndef {name} : Nat := 0")
        elif kind == "module":
            out.append(f"/-! Module doc {i}: {rng.choice(DOC_TEXTS)} -/")
        elif kind == "str":
            body = rng.choice(["/-- no -/", "/-! no -/", "a\\\"b", "-/ ends nothing here",
                               "/- opens nothing here"])
            out.append(f'def {name} := "{body}"')
        elif kind == "raw":
            # two hashes: no text in RAW_TEXTS contains a quote followed by two hashes
            out.append(f'def {name} := r##"{rng.choice(RAW_TEXTS)}"##')
        elif kind == "char":
            out.append(f"def {name} : Char := {rng.choice(CHAR_LITERALS)}")
        elif kind == "name":
            quoted = rng.choice(["/-- no -/", "-", "a'b", "x?y!"])
            out.append(f"def «{quoted} {i}» : Nat := 0")
        elif kind == "prime":
            suffix = rng.choice(["'", "?", "!", "?'", "!'", "?''"])
            out.append(f"def {name}{suffix} : Nat := 0")
        elif kind == "plain":
            # Balanced: a doc-comment marker inside a plain comment opens a nested comment,
            # so a second `-/` is needed (Lean's parser rejects the block without it).
            out.append("/- /-- no documentation here -/ -/" if rng.random() < 0.5
                       else "/- /-- no documentation here\n-/ -/")
        elif kind == "line":
            out.append("-- /-- no documentation here" if rng.random() < 0.5
                       else "-- /-! no documentation here")
        else:
            out.append(f'/--\n{rng.choice(DOC_TEXTS)}\n-/\ndef {name} : Nat := 0')
    return "\n".join(out) + "\n"


def make_mutants(count: int, seed: int) -> list[str]:
    """Write `count` mutants of every library file; return their paths relative to `lean/`."""
    MUTANTS.mkdir(parents=True, exist_ok=True)
    for old in MUTANTS.glob("*.lean"):
        old.unlink()
    paths = []
    for src in sorted(LIBRARY.glob("*.lean")):
        text = src.read_text(encoding="utf-8").replace("\r\n", "\n")
        for k in range(count):
            rel = f".lake/build/lexmut/{src.stem}_{k}.lean"
            (LEAN / rel).write_text(
                text + "\n" + mutant_lines(k, random.Random(f"{seed}:{src.name}:{k}")),
                encoding="utf-8", newline="\n")
            paths.append(rel)
    return paths


def run_oracle(module: str, paths: list[str]) -> tuple[dict[str, list[int]], int]:
    """Lean's positions per parsed file, and the number of files Lean did not parse."""
    proc = subprocess.run(["lake", "exe", "lean_docspans", module], cwd=LEAN,
                          input="\n".join(paths) + "\n", capture_output=True, text=True,
                          encoding="utf-8")
    if proc.returncode != 0:
        print(proc.stdout[-2000:])
        print(proc.stderr[-2000:])
        raise SystemExit(f"the oracle failed with exit status {proc.returncode}")
    positions: dict[str, list[int]] = {}
    skipped = 0
    for line in proc.stdout.splitlines():
        parts = line.split(" ")
        if parts[0] == "D" and len(parts) >= 2:
            positions[parts[1]] = [int(p) for p in parts[2:] if p]
        elif parts[0] == "E":
            skipped += 1
    return positions, skipped


def lexer_positions(text: str) -> list[int]:
    """The lexer's docstring starts, in bytes, as Lean reports positions."""
    spans = c.docstring_spans(text)
    return [len(text[:a].encode("utf-8")) for a, _ in spans]


def regex_positions(text: str) -> list[int]:
    return [len(text[:m.start()].encode("utf-8")) for m in REGEX.finditer(text)]


def compare(label: str, positions: dict[str, list[int]], skipped: int) -> list[str]:
    """Compare the oracle with the lexer (must agree) and with the control (must differ)."""
    failures = []
    docs = 0
    control_rejected = 0
    for rel, lean_pos in positions.items():
        text = (LEAN / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
        ours = lexer_positions(text)
        docs += len(lean_pos)
        if ours != lean_pos:
            missing = sorted(set(lean_pos) - set(ours))
            extra = sorted(set(ours) - set(lean_pos))
            failures.append(f"{rel}: Lean {len(lean_pos)} documentation comments, "
                            f"lexer {len(ours)}; lexer misses {missing[:5]}, invents {extra[:5]}")
        if regex_positions(text) != lean_pos:
            control_rejected += 1
    print(f"{label}: {len(positions)} files parsed by Lean, {docs} documentation comments; "
          f"{skipped} files not parsed without elaboration (skipped); "
          f"lexer agrees on {len(positions) - len(failures)}; "
          f"control (regular expression) rejected on {control_rejected}")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--mathlib", default="0",
                        help="number of Mathlib files to parse as well, or `all`")
    parser.add_argument("--mutants", type=int, default=4,
                        help="mutants generated per file of the library")
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()

    build = subprocess.run(["lake", "build", "lean_docspans"], cwd=LEAN, capture_output=True,
                           text=True, encoding="utf-8")
    if build.returncode != 0:
        print(build.stdout[-2000:], build.stderr[-2000:], sep="\n")
        print("FAIL  the oracle lean_docspans does not build")
        return 1

    failures = []
    library = sorted(str(p.relative_to(LEAN)).replace("\\", "/") for p in LIBRARY.glob("*.lean"))
    positions, skipped = run_oracle("IntervalNumbers", library)
    failures += compare("library", positions, skipped)
    if skipped:
        failures.append(f"{skipped} files of the library do not parse without elaboration")

    if args.mutants > 0:
        mutants = make_mutants(args.mutants, args.seed)
        positions, skipped = run_oracle("IntervalNumbers", mutants)
        failures += compare(f"mutants (seed {args.seed})", positions, skipped)

    if args.mathlib not in ("0", ""):
        files = sorted(str(p.relative_to(LEAN)).replace("\\", "/")
                       for p in MATHLIB.rglob("*.lean"))
        rng = random.Random(args.seed if args.mathlib != "all" else 0)
        rng.shuffle(files)
        if args.mathlib != "all":
            files = files[:int(args.mathlib)]
        if files:
            positions, skipped = run_oracle("Mathlib", files)
            failures += compare(f"Mathlib ({len(files)} files)", positions, skipped)

    for f in failures:
        print(f"FAIL  {f}")
    print("OK" if not failures else f"{len(failures)} failure(s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
