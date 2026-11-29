#!/usr/bin/env python3
"""Check that the paper, the formalization and the tests refer to each other exactly.

Usage, from the repository root (the script locates the repository from its
own path):

    python3 lean/tools/check_citations.py

The exit status is 0 when every check passes and 1 otherwise. The checks are:

1. Numbered results. Every numbered item of the paper with a label of the form
   ``def:``, ``prop:``, ``thm:`` or ``rem:`` (numbers read from ``paper.aux``,
   so build the paper first) is named in a Lean docstring with its kind, for
   instance ``Prop. 4.8``, ``Theorem 5.1`` or ``Def. 4.7``.
2. Citations. Every Lean file and every Lean declaration that the paper cites in
   ``\\texttt{...}`` exists in ``lean/IntervalNumbers``.
3. Tests. Every test that the paper cites by name exists in
   ``test/src/main.cpp``; a cited name ending in an underscore names the family
   of tests with that prefix.
4. Test count. Every number of tests that the paper states equals the number of
   ``TEST(...)`` definitions.

Only the Python standard library is used.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER_TEX = ROOT / "paper.tex"
PAPER_AUX = ROOT / "paper.aux"
LEAN_DIR = ROOT / "lean" / "IntervalNumbers"
TEST_MAIN = ROOT / "test" / "src" / "main.cpp"

# Kind of a numbered item, by the prefix of its label, and the words that name
# it in the formalization.
KINDS = {
    "def": r"Definition|Def\.",
    "prop": r"Proposition|Prop\.",
    "thm": r"Theorem|Thm\.",
    "rem": r"Remark|Rem\.",
}
# Names the paper cites that are neither a declaration of the library nor a file.
OUTSIDE = {"propext", "Classical.choice", "Quot.sound", "lake", "sorry", "none", "mathlib4"}
# The documentation comments of Lean: docstrings `/-- ... -/` and module docstrings `/-! ... -/`.
DOCSTRING = re.compile(r"/-(?:-|!).*?-/", re.S)


def docstrings(text: str) -> str:
    """The documentation comments of a Lean source, without code and other comments."""
    return "\n".join(m.group(0) for m in DOCSTRING.finditer(text))


def un_tex(s: str) -> str:
    """Turn the content of a ``\\texttt{...}`` into the plain identifier."""
    s = s.replace(r"\_", "_")
    s = re.sub(r"\\ab\s*", "", s)
    return s.strip()


def main() -> int:
    failures = []

    if not PAPER_AUX.exists():
        print("paper.aux is missing: build the paper first (latexmk -pdf paper.tex)")
        return 1
    tex = PAPER_TEX.read_text(encoding="utf-8")
    aux = PAPER_AUX.read_text(encoding="utf-8")
    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    sources = [p.read_text(encoding="utf-8") for p in lean_files]
    lean = "\n".join(sources)
    documentation = "\n".join(docstrings(s) for s in sources)
    cpp = TEST_MAIN.read_text(encoding="utf-8")

    # 1. Numbered results are named in the formalization.
    items = re.findall(r"\\newlabel\{(def|prop|thm|rem):[^}]+\}\{\{([0-9.]+)\}", aux)
    missing = []
    for kind, number in items:
        pattern = rf"(?:{KINDS[kind]})\s*~?\s*{re.escape(number)}(?![0-9])"
        if not re.search(pattern, documentation):
            missing.append(f"{kind} {number}")
    print(f"1. numbered items of the paper: {len(items)}; "
          f"named in a Lean docstring: {len(items) - len(missing)}")
    failures += [f"numbered item not named in any Lean docstring: {m}" for m in missing]

    # 2. and 3. Citations.
    tests = re.findall(r"^TEST\(\s*\w+\s*,\s*(\w+)\s*\)", cpp, flags=re.M)
    cited = sorted({un_tex(c) for c in re.findall(r"\\texttt\{([^{}]*)\}", tex)})
    checked = 0
    for name in cited:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_./]*", name) or name in OUTSIDE:
            continue
        if name.endswith("/"):  # a directory, such as `lean/`
            continue
        if "/" in name:  # a path: its last component is the file
            name = name.rsplit("/", 1)[-1]
        checked += 1
        if "." in name:  # a file
            if name == "README.md":
                ok = (ROOT / "lean" / "README.md").exists()
            else:
                ok = name in {p.name for p in lean_files}
            if not ok:
                failures.append(f"cited file does not exist: {name}")
            continue
        word = rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])"
        if re.search(word, lean):
            continue  # a declaration of the library
        if name.endswith("_"):
            ok = any(t.startswith(name) for t in tests)
        else:
            ok = name in tests
        if not ok:
            failures.append(f"cited name is neither a Lean declaration nor a test: {name}")
    print(f"2. cited Lean files, Lean declarations and tests: {checked}; all exist: "
          f"{checked - len([f for f in failures if f.startswith('cited')])}")

    # 4. The number of tests stated in the paper.
    stated = sorted({int(n) for n in re.findall(r"(\d+) tests", tex)})
    print(f"3. tests in the suite: {len(tests)}; numbers of tests stated in the paper: {stated}")
    for n in stated:
        if n != len(tests):
            failures.append(f"the paper states {n} tests, the suite has {len(tests)}")

    for f in failures:
        print(f"FAIL  {f}")
    print("OK" if not failures else f"{len(failures)} failure(s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
