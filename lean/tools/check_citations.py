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
2. Citations. Every Lean file that the paper cites in ``\\texttt{...}`` exists,
   every Lean declaration that it cites is declared in ``lean/IntervalNumbers``
   (declared in code: a mention in a comment does not count), and every test
   that it cites by name exists in ``test/src/main.cpp`` (a cited name ending
   in an underscore names the family of tests with that prefix).
3. Test count. Every number of tests that the paper states equals the number of
   ``TEST(...)`` definitions.
4. Bibliography. Every entry of the bibliography is cited, every citation has
   an entry, and no entry appears twice. A citation may carry an optional
   argument, as in ``\\cite[Theorem~5.1]{Moore2009}``.
5. Quoted names. Every name that the documentation comments of the library, the
   two README files and the sources of the tests quote in backticks exists, if
   it is a qualified name of the library (``IntervalNumber.x``), a Lean file
   (``X.lean``) or a name in snake case (``a_b``): as a declaration of the
   library, a file, or a test.
6. No duplicates. No name is declared twice in the library. Lean accepts a
   theorem that two files declare with the same statement; the count of
   theorems would count it twice.
7. References to the paper. Every numbered item and every section of the paper
   that the Lean sources (their comments included), the two README files and
   the sources of the tests name exists in the paper, the item with the kind
   it is given: ``Prop. 5.11`` is an error if 5.11 is a theorem, or if there
   is no item 5.11.
8. Counts in the README files. Every number of tests and every number of
   theorems that the README files state is the number of tests in the suite,
   respectively of theorems in the library.

The comment lexer and the functions of checks 4 to 8 are tested on their own:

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
TOOLS_DIR = ROOT / "lean" / "tools"
TEST_MAIN = ROOT / "test" / "src" / "main.cpp"
# The files, other than the library, whose backticked names are checked (check 5).
QUOTING_FILES = [ROOT / "README.md", ROOT / "lean" / "README.md", TEST_MAIN,
                 ROOT / "test" / "src" / "IntervalNumber.hpp",
                 ROOT / "test" / "src" / "SecondTranslationUnit.cpp"]

# Kind of a numbered item, by the prefix of its label, and the words that name
# it in the formalization.
KINDS = {
    "def": r"Definition|Def\.",
    "prop": r"Proposition|Prop\.",
    "thm": r"Theorem|Thm\.",
    "rem": r"Remark|Rem\.",
}
# Names the paper cites that are neither a declaration of the library nor a file: the axioms
# and keywords of Lean, the build tool, and two classes of Mathlib.
OUTSIDE = {"propext", "Classical.choice", "Quot.sound", "lake", "sorry", "none", "mathlib4",
           "CommMonoid", "AddCommMonoid"}
# Names in snake case that the documentation quotes and that are not declarations of the
# library: none at present. A name of Mathlib quoted without its namespace would go here.
QUOTED_OUTSIDE: frozenset[str] = frozenset()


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


def _scan(text: str) -> list[tuple[str, int, int]]:
    """The regions `(kind, start, end)` of a Lean source that are not code, in order.

    The kinds are ``doc`` (docstrings ``/-- ... -/`` and module docstrings ``/-! ... -/``),
    ``comment`` (line comments and plain block comments), ``string`` (string literals and raw
    string literals), ``char`` (character literals) and ``name`` (quoted names ``«...»``).
    Block comments nest as in Lean. The lexer knows the constructs listed in ``selftest``;
    it is not a complete Lean parser.
    """
    regions = []
    i = 0
    while i < len(text):
        c = text[i]
        if text.startswith("/--", i) or text.startswith("/-!", i):
            end = _block_comment_end(text, i)
            regions.append(("doc", i, end))
            i = end
        elif text.startswith("/-", i):
            end = _block_comment_end(text, i)
            regions.append(("comment", i, end))
            i = end
        elif text.startswith("--", i):
            newline = text.find("\n", i)
            end = len(text) if newline < 0 else newline + 1
            regions.append(("comment", i, end))
            i = end
        elif c == '"':
            end = _skip_string(text, i)
            regions.append(("string", i, end))
            i = end
        elif c == "«":  # a quoted name; anything may stand between the guillemets
            close = text.find("»", i + 1)
            end = len(text) if close < 0 else close + 1
            regions.append(("name", i, end))
            i = end
        elif c == "r" and (text.startswith('r"', i) or text.startswith("r#", i)):
            if i > 0 and _identifier_char(text[i - 1]):
                i += 1  # the `r` belongs to an identifier
            else:
                end = _skip_raw_string(text, i)
                if end > i + 1:
                    regions.append(("string", i, end))
                i = end
        elif c == "'" and not (i > 0 and _identifier_char(text[i - 1])):
            end = _skip_char(text, i)
            # a character literal; `x'`, `x?'` are identifiers, and `∑'` is a token
            if end is not None:
                regions.append(("char", i, end))
            i = end if end is not None else i + 1
        else:
            i += 1
    return regions


def docstring_spans(text: str) -> list[tuple[int, int]]:
    """The spans `(start, end)` in characters of the documentation comments of a Lean source.

    These are the docstrings ``/-- ... -/`` and the module docstrings ``/-! ... -/``.
    A small lexer skips line comments, plain block comments, string literals, raw
    string literals, character literals and quoted names ``«...»``, so that their
    contents do not count; block comments nest as in Lean. The lexer knows the
    constructs listed in ``selftest``; it is not a complete Lean parser.
    """
    return [(a, b) for kind, a, b in _scan(text) if kind == "doc"]


def docstrings(text: str) -> str:
    """The documentation comments of a Lean source, without code and other comments."""
    return "\n".join(text[a:b] for a, b in docstring_spans(text))


def code(text: str) -> str:
    """The code of a Lean source: comments, documentation comments, literals and quoted names
    are replaced by blanks, so that a word in one of them is not taken for code. Line breaks
    are kept."""
    out = []
    last = 0
    for _, a, b in _scan(text):
        out.append(text[last:a])
        out.append("".join("\n" if ch == "\n" else " " for ch in text[a:b]))
        last = b
    out.append(text[last:])
    return "".join(out)


## Declarations of the library, and the names that the documentation quotes.

# A declaration with a name: the keyword at the start of a line, after attributes and modifiers.
_DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)[ \t]+"
    r"([A-Za-z_][A-Za-z0-9_'.!?]*)", re.M)
# A field of a structure or a constructor of an inductive type, on its own line.
_FIELD = re.compile(r"^[ \t]+(?:\|[ \t]*)?([A-Za-z_][A-Za-z0-9_']*)[ \t]*:", re.M)
_QUOTED = re.compile(r"`([A-Za-z_][A-Za-z0-9_'.]*)`")
NAMESPACE = "IntervalNumber."


def declarations(text: str) -> list[tuple[str, str]]:
    """The named declarations `(kind, name)` of a Lean source, in order. Only code counts: a
    declaration that is mentioned in a comment or quoted in a string is not one. The fields of
    a structure and the constructors of an inductive type are listed with the kind ``field``."""
    source = code(text)
    found = [(m.start(), m.group(1), m.group(2)) for m in _DECLARATION.finditer(source)]
    result = []
    for index, (start, kind, name) in enumerate(found):
        result.append((kind, name))
        if kind in ("structure", "inductive", "class"):
            end = found[index + 1][0] if index + 1 < len(found) else len(source)
            # the fields or constructors: the indented lines that follow the header
            for line in source[start:end].split("\n")[1:]:
                if line.strip() and not line[0].isspace():
                    break
                field = _FIELD.match(line)
                if field:
                    result.append(("field", field.group(1)))
                    result.append(("field", f"{name}.{field.group(1)}"))
    return result


def quoted_names(text: str) -> list[str]:
    """The identifiers quoted in backticks in a text that name something checkable: a qualified
    name of the library (``IntervalNumber.x``), a Lean file (``X.lean``), or a name in snake case
    (``a_b``). Names qualified by another namespace (``EReal.coe_mul``) belong to Mathlib or to
    Lean and are left out, and so are plain words (variables such as ``x`` or ``I``)."""
    names = []
    for name in _QUOTED.findall(text):
        if name.startswith(NAMESPACE) or name.endswith(".lean"):
            names.append(name)
        elif "." in name:
            continue  # a name of another namespace, or a file that is not a Lean file
        elif "_" in name:
            names.append(name)
    return names


def unresolved(names, declared, files, tests, outside=frozenset()) -> list[str]:
    """Those of the quoted `names` that are neither a declaration of the library (`declared`),
    nor a Lean file (`files`), nor a test (`tests`), nor listed in `outside`."""
    missing = []
    for name in names:
        if name in outside:
            continue
        if name.endswith(".lean"):
            ok = name in files
        elif name.startswith(NAMESPACE):
            ok = name[len(NAMESPACE):] in declared
        else:
            ok = name in declared or name in tests
        if not ok:
            missing.append(name)
    return missing


## References to the paper in the texts other than the paper, and the counts they state.

# The words that name the kind of a numbered item, with the kind: the prefix of the item's label
# in the paper, and ``example`` for an example that the paper numbers by hand (it has none at
# present, so that a reference to a numbered example is reported).
_KIND_OF_WORD = {
    "Theorem": "thm", "Theorems": "thm", "Thm": "thm",
    "Proposition": "prop", "Propositions": "prop", "Prop": "prop", "Props": "prop",
    "Definition": "def", "Definitions": "def", "Def": "def", "Defs": "def",
    "Remark": "rem", "Remarks": "rem", "Rem": "rem",
    "Example": "example", "Examples": "example",
}
KIND_NAMES = {"thm": "Theorem", "prop": "Proposition", "def": "Definition", "rem": "Remark",
              "example": "Example", "section": "Section"}
# One number, or several: `5.11 and 5.12`, `3.2, 3.3`, or the range `4.1–4.6`. A hyphen is a
# range sign only without blanks around it, so that a minus sign in a formula is not one.
_SEPARATOR = r"(?:\s*,\s*|\s+and\s+|\s*–\s*|-)"
_ITEM_REFERENCE = re.compile(
    r"\b(" + "|".join(sorted(_KIND_OF_WORD, key=len, reverse=True)) + r")\b\.?\s+("
    r"\d+\.\d+(?:" + _SEPARATOR + r"\d+\.\d+)*)(?![0-9])")
# After the first section, a further one is written with its sign or has a subsection number,
# so that `§4.7, 274 pairs` names one section.
_SECTION_REFERENCE = re.compile(
    r"(?:§\s*|\bSections?\s+)("
    r"\d+(?:\.\d+)?(?:" + _SEPARATOR + r"(?:§\s*\d+(?:\.\d+)?|\d+\.\d+))*)(?![0-9])")


def _expand(numbers: str) -> list[str]:
    """The numbers of a list such as ``5.11 and 5.12`` and of a range such as ``4.1–4.6``."""
    result: list[str] = []
    dash = False
    for token in re.findall(r"\d+(?:\.\d+)?|–|-", numbers):
        if token in ("–", "-"):
            dash = True
            continue
        if dash and result:
            first, last = result[-1].split("."), token.split(".")
            if len(first) == len(last) and first[:-1] == last[:-1]:
                result += [".".join(first[:-1] + [str(k)])
                           for k in range(int(first[-1]) + 1, int(last[-1]))]
        result.append(token)
        dash = False
    return result


def paper_references(text: str) -> list[tuple[str, str]]:
    """The references to the paper in a text, as pairs `(kind, number)` in the order of the
    kinds: first the numbered items (kind ``thm``, ``prop``, ``def``, ``rem`` or ``example``),
    then the sections (kind ``section``, written ``§5.4`` or ``Section 5.4``). A reference may
    continue on the next line, also on the next line of a comment of C++."""
    text = re.sub(r"\n[ \t]*//+[ \t]*", " ", text)
    found = []
    for m in _ITEM_REFERENCE.finditer(text):
        found += [(_KIND_OF_WORD[m.group(1)], number) for number in _expand(m.group(2))]
    for m in _SECTION_REFERENCE.finditer(text):
        found += [("section", number) for number in _expand(m.group(1))]
    return found


def missing_references(references, items, sections, examples) -> list[tuple[str, str]]:
    """Those of the `references` that the paper does not have: `items` maps the number of a
    numbered item to its kind, `sections` and `examples` are the numbers of the sections and of
    the examples."""
    missing = []
    for kind, number in references:
        if kind == "section":
            ok = number in sections
        elif kind == "example":
            ok = number in examples
        else:
            ok = items.get(number) == kind
        if not ok:
            missing.append((kind, number))
    return missing


def stated_counts(text: str) -> dict[str, list[int]]:
    """The numbers of tests and of theorems that a README file states: ``145 tests``,
    ``643 in total`` or ``643 different theorems``, and the numbers that begin the lines of the
    list of axioms (``642 [propext, ...]``), which add up to the number of theorems."""
    return {
        "tests": [int(n) for n in
                  re.findall(r"(\d+)\s+(?:Google\s+Test\s+unit\s+tests|tests)\b", text)],
        "theorems": [int(n) for n in
                     re.findall(r"(\d+)\s+(?:in\s+total|different\s+theorems)\b", text)],
        "axiom lines": [int(n) for n in
                        re.findall(r"^[ \t]*(\d+) \[[^\]\n]*\][ \t]*$", text, flags=re.M)],
    }


def citation_keys(tex: str) -> list[str]:
    """The keys that the paper cites (check 4): the arguments of ``\\cite``, with or without an
    optional argument, as in ``\\cite[Theorem~5.1]{Moore2009}``."""
    return [key.strip()
            for group in re.findall(r"\\cite\s*(?:\[[^\]]*\]\s*)*\{([^}]*)\}", tex)
            for key in group.split(",")]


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

    # The declarations of a source (checks 2, 5 and 6): `(source, expected names, case)`.
    declaration_cases = [
        ("theorem foo : True := trivial\n", ["foo"], "a theorem"),
        ("@[simp] theorem foo_bar (x : Nat) : x = x := rfl\n", ["foo_bar"],
         "an attribute on the same line"),
        ("@[simp]\ntheorem foo : True := trivial\n", ["foo"], "an attribute on the line before"),
        ("open Classical in\ndef f (x : Nat) : Nat := x\n", ["f"], "a definition after `open ... in`"),
        ("noncomputable def g : Nat := 0\nprivate theorem h' : True := trivial\n", ["g", "h'"],
         "modifiers, and a prime in the name"),
        ("instance instFoo : Inhabited Nat := ⟨0⟩\ninstance : Inhabited Nat := ⟨0⟩\n",
         ["instFoo"], "a named instance counts, an anonymous one has no name"),
        ("-- theorem ghost : True := trivial\n", [], "a declaration in a line comment"),
        ("/- theorem ghost : True := trivial -/\n", [], "a declaration in a block comment"),
        ("/-- Use `ghost`:\ntheorem ghost : True := trivial\n-/\ntheorem real : True := trivial\n",
         ["real"], "a declaration inside a docstring"),
        ('def s := "\ntheorem ghost : True := trivial\n"\n', ["s"], "a declaration in a string"),
        ("structure P where\n  /-- The first. -/\n  lo : Nat\n  hi : Nat\n\ndef q : Nat := 0\n",
         ["P", "lo", "P.lo", "hi", "P.hi", "q"], "the fields of a structure"),
        ("inductive E where\n  | leaf : Nat → E\n  | add : E → E → E\n\ntheorem t : True := trivial\n",
         ["E", "leaf", "E.leaf", "add", "E.add", "t"], "the constructors of an inductive type"),
        ("theorem a : True := by\n  have b : True := trivial\n  exact b\n", ["a"],
         "a `have` inside a proof is not a field"),
    ]
    for text, expected, name in declaration_cases:
        got = [n for _, n in declarations(text)]
        if got != expected:
            failures.append(f"declarations, {name}: {got}, expected {expected}")

    # The names quoted in backticks that are checked (check 5).
    quoted_cases = [
        ("See `IntervalNumber.foo` and `IntervalNumber.bar_baz`.",
         ["IntervalNumber.foo", "IntervalNumber.bar_baz"], "qualified names of the library"),
        ("In `Pow.lean`, by `pow_eq_none_iff`.", ["Pow.lean", "pow_eq_none_iff"],
         "a Lean file and a name in snake case"),
        ("Variables `x`, `I`, the type `EReal`, the word `none`.", [], "plain words"),
        ("Mathlib's `EReal.coe_mul` and `Classical.choice`; the file `paper.aux`.", [],
         "names of other namespaces and other files"),
        ("An expression `I[0, ∞]`, a formula `x₀ ≤ x₁`, a command `lake build`.", [],
         "backticked text that is not an identifier"),
    ]
    for text, expected, name in quoted_cases:
        got = quoted_names(text)
        if got != expected:
            failures.append(f"quoted names, {name}: {got}, expected {expected}")

    # Resolving quoted names: the negative controls of check 5.
    declared = {"foo": [], "bar_baz": [], "P.lo": []}
    files = {"Pow.lean"}
    tests = {"Suite_Case"}
    resolve_cases = [
        (["IntervalNumber.foo", "bar_baz", "Pow.lean", "Suite_Case", "IntervalNumber.P.lo"], [],
         "declarations, a file and a test resolve"),
        (["IntervalNumber.missing"], ["IntervalNumber.missing"], "a missing qualified name"),
        (["missing_name"], ["missing_name"], "a missing name in snake case"),
        (["Missing.lean"], ["Missing.lean"], "a missing Lean file"),
        (["IntervalNumber.Suite_Case"], ["IntervalNumber.Suite_Case"],
         "a test is not a declaration of the library"),
    ]
    for names, expected, name in resolve_cases:
        got = unresolved(names, declared, files, tests)
        if got != expected:
            failures.append(f"unresolved, {name}: {got}, expected {expected}")
    if unresolved(["missing_name"], declared, files, tests, frozenset({"missing_name"})):
        failures.append("unresolved: a name listed as outside is reported")

    # The references to the paper that a text contains (check 7).
    reference_cases = [
        ("Prop. 5.11 and Thm. 6.1.", [("prop", "5.11"), ("thm", "6.1")], "abbreviated kinds"),
        ("Propositions 5.11 and 5.12", [("prop", "5.11"), ("prop", "5.12")], "a list with `and`"),
        ("Def. 3.2, 3.3 (interval numbers)", [("def", "3.2"), ("def", "3.3")], "a list with a comma"),
        ("Def. 4.1–4.6 and Def. 4.6-4.7", [("def", f"4.{k}") for k in (1, 2, 3, 4, 5, 6, 6, 7)],
         "ranges, with a dash and with a hyphen"),
        ("Theorem 5.9 and Proposition 5.10", [("thm", "5.9"), ("prop", "5.10")],
         "two kinds joined by `and`"),
        ("**Proposition 5.12**, the counterexample of Proposition\n  5.5;",
         [("prop", "5.12"), ("prop", "5.5")], "emphasis, and a number on the next line"),
        ("    // the counterexample of Proposition\n    // 5.5 (paper §5.2)\n",
         [("prop", "5.5"), ("section", "5.2")], "a number on the next line of a C++ comment"),
        ("paper §4.7, Section 5.3, Sections 5.3 and 5.4, §4.5, §4.6", [("section", n) for n in
         ("4.7", "5.3", "5.3", "5.4", "4.5", "4.6")], "sections"),
        ("Section 7 of the paper (§4.7, 274 pairs)", [("section", "7"), ("section", "4.7")],
         "a section without a subsection, and a number that is not a section"),
        ("Examples 6.1, 6.2 and Remark 5.4", [("example", "6.1"), ("example", "6.2"), ("rem", "5.4")],
         "examples and a remark"),
        ("Lean 4 (v4.36.0), 20000 runs, the value 5.11, Def. 4.4 - 1.0 / y",
         [("def", "4.4")], "numbers that are not references, and a minus sign"),
        ("Proposition numbering, Theorems below, a Definition.", [], "kind words without a number"),
    ]
    for text, expected, name in reference_cases:
        got = paper_references(text)
        if got != expected:
            failures.append(f"references, {name}: {got}, expected {expected}")

    # Resolving references: the negative controls of check 7.
    items = {"5.11": "prop", "6.1": "thm"}
    sections = {"5", "5.4"}
    examples = {"6.1"}
    missing_cases = [
        ([("prop", "5.11"), ("thm", "6.1"), ("section", "5.4"), ("section", "5"), ("example", "6.1")],
         [], "items, sections and an example of the paper"),
        ([("thm", "5.11")], [("thm", "5.11")], "an item of another kind"),
        ([("prop", "5.13")], [("prop", "5.13")], "an item the paper does not have"),
        ([("section", "5.9")], [("section", "5.9")], "a section the paper does not have"),
        ([("example", "6.3")], [("example", "6.3")], "an example the paper does not have"),
        ([("prop", "6.1")], [("prop", "6.1")], "the number of an example is not that of an item"),
    ]
    for references, expected, name in missing_cases:
        got = missing_references(references, items, sections, examples)
        if got != expected:
            failures.append(f"missing references, {name}: {got}, expected {expected}")

    # The counts that a README file states (check 8).
    count_cases = [
        ("a Google Test suite (145 tests); 145 Google Test unit tests",
         {"tests": [145, 145], "theorems": [], "axiom lines": []}, "numbers of tests"),
        ("one line per theorem, 643 in total:\n\n```text\n    642 [propext, Classical.choice, "
         "Quot.sound]\n      1 [propext, Quot.sound]\n```\n\nthe lines are 643 different theorems.",
         {"tests": [], "theorems": [643, 643], "axiom lines": [642, 1]},
         "numbers of theorems and the list of axioms"),
        ("20000 random interval numbers, 28 interval numbers, the number of tests, [0, 1]",
         {"tests": [], "theorems": [], "axiom lines": []}, "numbers that are not counts"),
    ]
    for text, expected, name in count_cases:
        got = stated_counts(text)
        if got != expected:
            failures.append(f"stated counts, {name}: {got}, expected {expected}")

    # The keys that the paper cites (check 4).
    citation_cases = [
        (r"see~\cite{A1966}.", ["A1966"], "one key"),
        (r"\cite{A1966,B2009} and \cite{ C2004 , D1998 }", ["A1966", "B2009", "C2004", "D1998"],
         "lists of keys, with spaces"),
        (r"range~\cite[Theorem~5.1]{B2009}; sets~\cite[Section~4.8.4]{C2004,D1998}",
         ["B2009", "C2004", "D1998"], "an optional argument"),
        (r"\cite[see][p.~7]{A1966}", ["A1966"], "two optional arguments"),
        (r"\bibitem{A1966} A.~Author. \texttt{cite} is a word; \citation{B2009} is not a citation.",
         [], "no citation"),
    ]
    for text, expected, name in citation_cases:
        got = citation_keys(text)
        if got != expected:
            failures.append(f"citation keys, {name}: {got}, expected {expected}")

    total = (len(cases) + len(declaration_cases) + len(quoted_cases) + len(resolve_cases) + 1
             + len(reference_cases) + len(missing_cases) + len(count_cases) + len(citation_cases))
    for f in failures:
        print(f"FAIL  {f}")
    print(f"selftest: {total - len(failures)} of {total} cases pass")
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
    documentation = "\n".join(docstrings(s) for s in sources)
    cpp = TEST_MAIN.read_text(encoding="utf-8")
    file_names = {p.name for p in lean_files} | {p.name for p in TOOLS_DIR.glob("*.lean")}

    # The declarations of the library, with the files that declare them.
    declared: dict[str, list[tuple[str, str]]] = {}
    for path, source in zip(lean_files, sources):
        for kind, name in declarations(source):
            declared.setdefault(name, []).append((path.name, kind))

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

    # 2. Citations of the paper: a file, a declaration of the library, or a test.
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
                ok = name in file_names
            if not ok:
                failures.append(f"cited file does not exist: {name}")
        elif name not in declared:  # not a declaration: a test, or wrong
            ok = (any(t.startswith(name) for t in tests) if name.endswith("_")
                  else name in tests)
            if not ok:
                failures.append(
                    f"cited name is neither a Lean declaration nor a test: {name}")
        cited_failures += len(failures) - before
    print(f"2. cited Lean files, Lean declarations and tests: {checked}; "
          f"all exist: {checked - cited_failures}")

    # 3. The number of tests stated in the paper.
    stated = sorted({int(n) for n in re.findall(r"(\d+) tests", tex)})
    print(f"3. tests in the suite: {len(tests)}; numbers of tests stated in the paper: {stated}")
    for n in stated:
        if n != len(tests):
            failures.append(f"the paper states {n} tests, the suite has {len(tests)}")

    # 4. The bibliography: every entry is cited once at least, every citation has an entry.
    entries = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    cited_keys = citation_keys(tex)
    duplicated = sorted({e for e in entries if entries.count(e) > 1})
    never_cited = [e for e in entries if e not in cited_keys]
    without_entry = sorted({k for k in cited_keys if k not in entries})
    print(f"4. bibliography entries: {len(entries)}; cited: {len(entries) - len(never_cited)}; "
          f"citation keys without an entry: {len(without_entry)}")
    failures += [f"bibliography entry appears twice: {e}" for e in duplicated]
    failures += [f"bibliography entry never cited: {e}" for e in never_cited]
    failures += [f"cited, but there is no bibliography entry: {k}" for k in without_entry]

    # 5. Names quoted outside the paper: the documentation comments of the library, the two
    #    README files and the sources of the tests quote declarations, files and tests.
    quoted_in = [(f"lean/IntervalNumbers/{p.name}", docstrings(s))
                 for p, s in zip(lean_files, sources)]
    quoted_in += [(str(p.relative_to(ROOT)).replace("\\", "/"), p.read_text(encoding="utf-8"))
                  for p in QUOTING_FILES]
    quoted_total = 0
    quoted_failures = 0
    for where, text in quoted_in:
        names = sorted(set(quoted_names(text)))
        quoted_total += len(names)
        for name in unresolved(names, declared, file_names, set(tests), QUOTED_OUTSIDE):
            failures.append(f"{where} quotes `{name}`, which is neither a declaration of the "
                            f"library, nor a Lean file, nor a test")
            quoted_failures += 1
    print(f"5. names quoted in the Lean documentation, the README files and the tests: "
          f"{quoted_total}; all exist: {quoted_total - quoted_failures}")

    # 6. No name is declared twice: Lean accepts a theorem that two files declare with the same
    #    statement, and the count of theorems would count it twice.
    named = {n: w for n, w in declared.items() if any(kind != "field" for _, kind in w)}
    twice = {n: w for n, w in named.items() if len([k for _, k in w if k != "field"]) > 1}
    theorems = sum(1 for w in named.values() if any(k in ("theorem", "lemma") for _, k in w))
    print(f"6. declarations of the library: {len(named)}, of which theorems: {theorems}; "
          f"declared more than once: {len(twice)}")
    for name, where in sorted(twice.items()):
        failures.append(f"declared more than once: {name} "
                        f"({', '.join(f for f, k in where if k != 'field')})")

    # 7. References to the paper outside the paper: the numbered items, with their kind, and the
    #    sections that the Lean sources (comments included), the README files and the test
    #    sources name.
    paper_items = {number: kind for kind, number in items}
    paper_sections = set(re.findall(
        r"\\contentsline \{(?:sub)*section\}\{\\numberline \{([0-9.]+)\}", aux))
    paper_examples = set(re.findall(r"\\paragraph\{Example~([0-9.]+)\.\}", tex))
    referred = 0
    referred_failures = 0
    referring = [(f"lean/IntervalNumbers/{p.name}", s) for p, s in zip(lean_files, sources)]
    referring += quoted_in[len(lean_files):]  # the README files and the sources of the tests
    for where, text in referring:
        references = sorted(set(paper_references(text)))
        referred += len(references)
        for kind, number in missing_references(references, paper_items, paper_sections,
                                               paper_examples):
            actual = paper_items.get(number)
            failures.append(
                f"{where} refers to {KIND_NAMES[kind]} {number}, which the paper does not have"
                + (f" (its item {number} is a {KIND_NAMES[actual].lower()})"
                   if actual and kind not in ("section", "example") else ""))
            referred_failures += 1
    print(f"7. items and sections of the paper named in the Lean sources, the README "
          f"files and the tests: {referred}; all exist: {referred - referred_failures}")

    # 8. The counts that the README files state.
    stated_tests = stated_theorems = 0
    for path in (ROOT / "README.md", ROOT / "lean" / "README.md"):
        where = str(path.relative_to(ROOT)).replace("\\", "/")
        counts = stated_counts(path.read_text(encoding="utf-8"))
        stated_tests += len(counts["tests"])
        stated_theorems += len(counts["theorems"])
        for n in counts["tests"]:
            if n != len(tests):
                failures.append(f"{where} states {n} tests, the suite has {len(tests)}")
        for n in counts["theorems"]:
            if n != theorems:
                failures.append(f"{where} states {n} theorems, the library has {theorems}")
        if counts["axiom lines"] and sum(counts["axiom lines"]) != theorems:
            failures.append(f"{where} lists the axioms of {sum(counts['axiom lines'])} theorems, "
                            f"the library has {theorems}")
    print(f"8. counts stated in the README files: {stated_tests} of tests, "
          f"{stated_theorems} of theorems")
    if not stated_tests or not stated_theorems:
        failures.append("the README files state no number of tests, or no number of theorems: "
                        "check 8 has nothing to compare")

    for f in failures:
        print(f"FAIL  {f}")
    print("OK" if not failures else f"{len(failures)} failure(s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(selftest() if sys.argv[1:] == ["--selftest"] else main())
