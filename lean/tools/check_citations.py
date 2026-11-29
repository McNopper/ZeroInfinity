#!/usr/bin/env python3
"""Check that the paper, the formalization and the tests refer to each other exactly.

Usage, from the repository root (the script locates the repository from its
own path):

    python3 lean/tools/check_citations.py

The exit status is 0 when every check passes and 1 otherwise. The checks are:

1. Numbered results. Every numbered item of the paper with a label of the form
   ``def:``, ``prop:``, ``thm:`` or ``rem:`` (numbers read from ``paper.aux``,
   so build the paper first) is named in a Lean docstring with its kind, for
   instance ``Prop. 4.8``, ``Theorem 5.1`` or ``Def. 4.7``. Only the
   documentation comments of Lean count: docstrings ``/-- ... -/`` and module
   docstrings ``/-! ... -/``. Line comments, plain block comments and the
   contents of string literals do not.
2. Citations. Every Lean file and every Lean declaration that the paper cites in
   ``\\texttt{...}`` exists in ``lean/IntervalNumbers``; every test that the
   paper cites by name exists in ``test/src/main.cpp`` (a cited name ending in
   an underscore names the family of tests with that prefix).
3. Test count. Every number of tests that the paper states equals the number of
   ``TEST(...)`` definitions.
4. Bibliography. Every entry of the bibliography is cited, every citation has
   an entry, and no entry appears twice.

The comment lexer is tested on its own:

    python3 lean/tools/check_citations.py --selftest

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


## The comment lexer of Lean, as far as the checks need it.

def _identifier_char(c: str) -> bool:
    """A character of a Lean identifier: a letter or digit, `_`, `'`, `?` or `!`."""
    return c.isalnum() or c in "_'?!"


def _skip_string(text: str, i: int) -> int:
    """Index just past the string literal whose opening quote is at `i`."""
    j = i + 1
    while j < len(text):
        if text[j] == "\\":
            j += 2
        elif text[j] == '"':
            return j + 1
        else:
            j += 1
    return j


def _skip_raw_string(text: str, i: int) -> int:
    """Index just past the raw string literal ``r#...#"`` whose `r` is at `i`; `i + 1` if this
    is not a raw string after all."""
    j = i + 1
    while j < len(text) and text[j] == "#":
        j += 1
    hashes = j - i - 1
    if not text.startswith('"', j):
        return i + 1
    j += 1  # the opening quote
    while j < len(text):
        if text[j] == '"' and text[j + 1 : j + 1 + hashes] == "#" * hashes:
            return j + 1 + hashes
        j += 1
    return j


def _skip_char(text: str, i: int) -> int | None:
    """Index just past the character literal whose opening quote is at `i`; `none` if this is not a
    character literal. A literal is one character, or one escape, between quotes, on one line;
    an apostrophe that does not begin one is an ordinary character (it may belong to a token
    such as `∑'`)."""
    j = i + 1
    if j >= len(text):
        return None
    if text[j] == "\\":
        j += 1
        if j >= len(text):
            return None
        if text[j] == "x":  # \x41
            k = j + 1
            while k < len(text) and text[k] in "0123456789abcdefABCDEF":
                k += 1
            if k == j + 1:
                return None
            j = k
        elif text[j] == "u":  # \u{1234}
            k = j + 1
            if k >= len(text) or text[k] != "{":
                return None
            k += 1
            while k < len(text) and text[k] in "0123456789abcdefABCDEF":
                k += 1
            if k >= len(text) or text[k] != "}":
                return None
            j = k + 1
        else:
            j += 1
    elif text[j] in "'\n":
        return None
    else:
        j += 1
    if j < len(text) and text[j] == "'":
        return j + 1
    return None


def _block_comment_end(text: str, i: int) -> int:
    """Index just past the block comment whose opener ``/-`` is at `i`. Block comments
    nest as in Lean: every ``/-`` inside opens one, every ``-/`` closes one."""
    depth = 1
    j = i + 2
    while j < len(text):
        if text.startswith("-/", j):
            depth -= 1
            if depth == 0:
                return j + 2
            j += 2
        elif text.startswith("/-", j):
            depth += 1
            j += 2
        else:
            j += 1
    return j


def docstring_spans(text: str) -> list[tuple[int, int]]:
    """The spans `(start, end)` in characters of the documentation comments of a Lean source.

    These are the docstrings ``/-- ... -/`` and the module docstrings ``/-! ... -/``.
    A small lexer skips line comments, plain block comments, string literals, raw
    string literals, character literals and quoted names ``«...»``, so that their
    contents do not count; block comments nest as in Lean. The lexer knows the
    constructs listed in ``selftest``; it is not a complete Lean parser.
    """
    spans = []
    i = 0
    while i < len(text):
        c = text[i]
        if text.startswith("/--", i) or text.startswith("/-!", i):
            end = _block_comment_end(text, i)
            spans.append((i, end))
            i = end
        elif text.startswith("/-", i):
            i = _block_comment_end(text, i)
        elif text.startswith("--", i):
            newline = text.find("\n", i)
            i = len(text) if newline < 0 else newline + 1
        elif c == '"':
            i = _skip_string(text, i)
        elif c == "«":  # a quoted name; anything may stand between the guillemets
            end = text.find("»", i + 1)
            i = len(text) if end < 0 else end + 1
        elif c == "r" and (text.startswith('r"', i) or text.startswith("r#", i)):
            if i > 0 and _identifier_char(text[i - 1]):
                i += 1  # the `r` belongs to an identifier
            else:
                i = _skip_raw_string(text, i)
        elif c == "'" and not (i > 0 and _identifier_char(text[i - 1])):
            end = _skip_char(text, i)
            # a character literal; `x'`, `x?'` are identifiers, and `∑'` is a token
            i = end if end is not None else i + 1
        else:
            i += 1
    return spans


def docstrings(text: str) -> str:
    """The documentation comments of a Lean source, without code and other comments."""
    return "\n".join(text[a:b] for a, b in docstring_spans(text))


def selftest() -> int:
    """Check the comment lexer on cases with a known outcome."""
    cases = [
        # documentation comments count
        ("/-- Proposition 5.11 -/\n", True, "inline docstring"),
        ("/-! Module.\nProposition 5.11\n-/\n", True, "module docstring"),
        ("/--\nProposition 5.11\n-/\n", True, "multiline docstring"),
        ("/--\n/- nested -/\nProposition 5.11\n-/\n", True, "nested comment in a docstring"),
        ("/- text -/ /-- Proposition 5.11 -/\n", True, "docstring after a block comment"),
        ("-- text\n/-- Proposition 5.11 -/\n", True, "docstring after a line comment"),
        ('def s := "text"\n/-- Proposition 5.11 -/\n', True, "docstring after a string"),
        ("/-- Mentioned in passing: -- not a comment\nProposition 5.11\n-/\n", True,
         "two dashes inside a docstring do not end it"),
        # other comments and literals do not count
        ("-- Proposition 5.11\n", False, "line comment only"),
        ("/- Proposition 5.11 -/\n", False, "plain block comment only"),
        ("/-\n/-- Proposition 5.11\n-/\n", False, "docstring marker inside a plain comment"),
        ("/-! Module.\n-/\n/-- Proposition 5.11\n-/\n/-- After.\n-/\n", True,
         "several documentation comments"),
        ('def fake := "/-- Proposition 5.11 -/"\n', False, "docstring marker in a string"),
        ('def fake := "/-! Proposition 5.11 -/"\n', False, "module marker in a string"),
        ('def raw := r#"/-- Proposition 5.11 -/"#\n', False, "docstring marker in a raw string"),
        ('def fake := "-- Proposition 5.11"\n', False, "line-comment marker in a string"),
        ('def c := \'"\'\n/-- Proposition 5.11 -/\n', True, "a quote inside a character literal"),
        ("theorem h' : True := trivial\n/-- Proposition 5.11 -/\n", True,
         "a prime in an identifier is not a character literal"),
        ("def h? : True := trivial\n/-- Proposition 5.11 -/\n", True,
         "a question mark in an identifier"),
        ("def h!' : True := trivial\n/-- Proposition 5.11 -/\n", True,
         "a prime after an exclamation mark in an identifier"),
        ("theorem h?'' : True := trivial\n/-- Proposition 5.11 -/\n", True,
         "primes after a question mark in an identifier"),
        ("open BigOperators in\nexample (f : ℕ → ℝ) : ℝ := ∑' x, f x\n/-- Proposition 5.11 -/\n",
         True, "a prime that belongs to a token: ∑'"),
        ("example (d : ℕ) : ℕ := d⟦1⟧' + 0\n/-- Proposition 5.11 -/\n", True,
         "a lone apostrophe after a symbol"),
        ("def a : Char := '\\n'\ndef b : Char := '\\x41'\ndef c : Char := '\\u{41}'\n/-- Proposition 5.11 -/\n",
         True, "escaped character literals"),
        ("def a : Char := 'a'\n/-- Proposition 5.11 -/\n", True, "a plain character literal"),
        ("let r# := 1\n/-- Proposition 5.11 -/\n", True, "letter r followed by a hash"),
        # quoted names «...» are skipped like literals
        ("def «/-- Proposition 5.11 -/» : True := trivial\n", False,
         "docstring marker inside a quoted name"),
        ("def «/-! Proposition 5.11 -/» : True := trivial\n", False,
         "module marker inside a quoted name"),
        ('def «"» : True := trivial\n/-- Proposition 5.11 -/\n', True,
         "a quote inside a quoted name"),
        ("def «'» : True := trivial\n/-- Proposition 5.11 -/\n", True,
         "a prime inside a quoted name"),
        # further controls on strings and comments
        ('def raw := r##"/-- Proposition 5.11 -/"##\n', False,
         "docstring marker in a raw string with two hashes"),
        ('def s := "/- not a comment"\n/-- Proposition 5.11 -/\n', True,
         "block-comment opener inside a string"),
        ('def s := "escaped \\" quote"\n/-- Proposition 5.11 -/\n', True,
         "an escaped quote inside a string"),
        ("/- -- Proposition 5.11\n-/\n", False,
         "line-comment marker inside a plain block comment"),
        ("/- text\n/-- Proposition 5.11\n", False, "unterminated plain block comment"),
        ("/-- Proposition 5.11\n", True, "unterminated docstring at the end of a file"),
    ]
    failures = []
    for text, expected, name in cases:
        found = "Proposition 5.11" in docstrings(text)
        if found != expected:
            failures.append(f"{name}: {'found' if found else 'not found'}, "
                            f"expected {'found' if expected else 'not found'}")
    for f in failures:
        print(f"FAIL  {f}")
    print(f"selftest: {len(cases) - len(failures)} of {len(cases)} cases pass")
    return 0 if not failures else 1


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
    cited_failures = 0
    for name in cited:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_./]*", name) or name in OUTSIDE:
            continue
        if name.endswith("/"):  # a directory, such as `lean/`
            continue
        if "/" in name:  # a path: its last component is the file
            name = name.rsplit("/", 1)[-1]
        checked += 1
        before = len(failures)
        if "." in name:  # a file
            if name == "README.md":
                ok = (ROOT / "lean" / "README.md").exists()
            else:
                ok = name in {p.name for p in lean_files}
            if not ok:
                failures.append(f"cited file does not exist: {name}")
        else:
            word = rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])"
            if not re.search(word, lean):  # not a declaration: a test, or wrong
                ok = (any(t.startswith(name) for t in tests) if name.endswith("_")
                      else name in tests)
                if not ok:
                    failures.append(
                        f"cited name is neither a Lean declaration nor a test: {name}")
        cited_failures += len(failures) - before
    print(f"2. cited Lean files, Lean declarations and tests: {checked}; "
          f"all exist: {checked - cited_failures}")

    # 4. The number of tests stated in the paper.
    stated = sorted({int(n) for n in re.findall(r"(\d+) tests", tex)})
    print(f"3. tests in the suite: {len(tests)}; numbers of tests stated in the paper: {stated}")
    for n in stated:
        if n != len(tests):
            failures.append(f"the paper states {n} tests, the suite has {len(tests)}")

    # 5. The bibliography: every entry is cited once at least, every citation has an entry.
    entries = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    cited_keys = [k.strip() for group in re.findall(r"\\cite\{([^}]*)\}", tex)
                  for k in group.split(",")]
    duplicated = sorted({e for e in entries if entries.count(e) > 1})
    never_cited = [e for e in entries if e not in cited_keys]
    without_entry = sorted({k for k in cited_keys if k not in entries})
    print(f"4. bibliography entries: {len(entries)}; cited: {len(entries) - len(never_cited)}; "
          f"citation keys without an entry: {len(without_entry)}")
    failures += [f"bibliography entry appears twice: {e}" for e in duplicated]
    failures += [f"bibliography entry never cited: {e}" for e in never_cited]
    failures += [f"cited, but there is no bibliography entry: {k}" for k in without_entry]

    for f in failures:
        print(f"FAIL  {f}")
    print("OK" if not failures else f"{len(failures)} failure(s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(selftest() if sys.argv[1:] == ["--selftest"] else main())
