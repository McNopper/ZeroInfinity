# Interval Numbers: A Formal Algebraic Framework for Indeterminate Forms

by Norbert Nopper

## Overview

A scientific paper that represents the classical indeterminate forms of
analysis as first-class algebraic objects. The foundation rule

$$0 \cdot \infty \;=\; \Omega \;:=\; [0, \infty]_{\mathrm{in}},$$

with companion $-\Omega := [-\infty, 0]_{\mathrm{in}}$ for $0 \cdot (-\infty)$,
defines closed intervals in the extended real line $\overline{\mathbb{R}}$ as
*interval numbers*. On this basis the paper develops an arithmetic on
the set $\mathcal{I}$ — addition, subtraction, multiplication, division,
reciprocal and absolute value, all total, and exponentiation on a stated
admissible domain — and proves that
$(\mathcal{I}, \cdot)$ is a *commutative* unital magma with identity
$[1,1]_{\mathrm{in}}$: closed under multiplication, but neither associative
(an explicit counterexample is given) nor monoidal. Addition makes
$\mathcal{I}$ a commutative monoid, and multiplication is sub-distributive
over addition; distributivity itself fails. The framework recovers classical
real arithmetic on degenerate intervals while assigning consistent algebraic
meaning to the seven classical indeterminate forms $0 \cdot \infty$,
$\infty - \infty$, $\tfrac{0}{0}$, $\tfrac{\infty}{\infty}$, $0^0$,
$1^\infty$, and $\infty^0$. The foundation rule is a *directional
refinement* of containment-set (cset) arithmetic (Hansen & Walster 2004;
Pryce & Corliss 2006), which assigns the two-sided hull
$[-\infty, \infty]$ to $0 \cdot \infty$; the tighter one-sided
intervals are what give the algebraic-structure analysis its content.

The algebraic results are machine-checked in Lean 4 with Mathlib, and so
is the paper's limit-set theorem: for every classical indeterminate form
(including the sign-reflected quotients $\infty/(-\infty)$ and
$(-\infty)/(-\infty)$, and the signed power variants $1^{-\infty}$ and
$(-\infty)^0$), the assigned interval is exactly the set of limits
of the sequences fitting the form. The reduction formulas for integer
exponents and the admissible domain of exponentiation are proved in Lean
as well, and so are the soundness of every composite expression, the
corner formula of the power, associativity of multiplication on the
interval numbers that do not contain $0$, a criterion that decides the
associativity of every triple by the signs of its endpoints, the
elements that have an inverse, and the extent to which
negation commutes with multiplication: every numbered result of the
paper is machine-checked. A C++ reference implementation (C++23) with a
Google Test suite (150 tests) is provided as a conformance artefact.

## The paper

- 📄 **[paper.pdf](paper.pdf)** — typeset PDF (recommended for reading)
- 📝 **[paper.tex](paper.tex)** — LaTeX source

Rebuild with any modern LaTeX engine (the figures are TikZ/pgfplots
sources inside `paper.tex`, so the packages `pgf` and `pgfplots` are
needed and there are no image files):

```sh
latexmk -pdf paper.tex
```

## Formal verification

The proofs are written in Lean 4 (v4.36.0) with Mathlib (v4.36.0), in the
directory [`lean/`](lean/): for each proved result of the paper there is a
Lean theorem whose documentation names the paper item. This covers the hull
being well defined, the tightness of the foundation intervals, the embedding
of the extended reals, the unital-magma theorem with commutativity, inclusion
monotonicity and its single obstruction, non-associativity, the classical
indeterminate forms, the sign-reflection identity, the commutative-monoid
structure of addition, negation, the join-semilattice structure with its
partial meet, sub-distributivity, and the failure of distributivity. In
addition,

- `ClassicalLimits.lean` proves that for every classical indeterminate form
  ($0/0$, $\infty-\infty$, the four quotients of
  infinite points, $0^0$, $1^{\pm\infty}$, $\infty^0$) and for the signed
  variant $(-\infty)^0$ the set of limits of
  the fitting sequences equals the interval the paper assigns to it (the
  paper's Theorem 6.1); in particular $(-\infty)^0 = [1,1]$, since a real
  power of a negative base has an integer exponent;
- `PowReduction.lean` proves the table of defined powers at real bases and
  the reduction formulas for point integer exponents (the paper's §4.7);
- `Pow.lean` proves that the admissible domain of the paper's Def. 4.7
  consists exactly of the pairs $(I, E)$ on which every point of
  $I \times E$ has a power, and that $I^{E}$ is undefined exactly off it;
- `PowAttainment.lean` proves the corner formula of the paper's Prop. 4.8:
  $I^{E}$ is the hull of the values of its value map at the critical
  pairs, so the endpoints are attained;
- `Soundness.lean` proves the paper's Theorem 6.2, the counterpart of the
  fundamental theorem of interval analysis: for every expression
  built from interval numbers with $+$, $-$, $\cdot$, $\div$, $|\cdot|$ and
  an admissible power, the interval value contains the real value of the
  expression, for every choice of a real number in each occurrence of a
  leaf;
- `Assoc.lean` proves the paper's Propositions 5.11 and 5.12:
  multiplication is associative on interval numbers none of which
  contains $0$, which form a commutative monoid, and also on bounded
  interval numbers, so that it can fail only for a triple with a factor
  containing $0$ and an unbounded factor; and negation commutes
  with multiplication, $(-I) \cdot J = -(I \cdot J)$, when no endpoint
  of $I$ is $0$ or no endpoint of $J$ is infinite. It does not in
  general, as the conformance tests had assumed before they refuted it;
  at point intervals the failure is the counterexample of Proposition
  5.5;
- `AssocSign.lean` proves the paper's Proposition 5.13: the sign of an
  interval number, the interval number of the signs $-\infty, -1, 0, 1,
  +\infty$ of its endpoints, is a homomorphism for the product, and a
  triple is associative exactly when the triple of its signs is. So
  associativity is a question about $15^3 = 3375$ triples of signs, of
  which 326 are not associative, and there are exactly seven maximal
  families on which multiplication is associative; the two counts are
  enumerations in the tests. One of the seven, the interval numbers no
  endpoint of which is $0$, is proved to be a commutative monoid, so a
  triple that is not associative has a factor with an endpoint $0$;
- `Inverses.lean` proves the paper's Proposition 5.14: only the point
  intervals of the nonzero reals have a multiplicative inverse, and only
  those of the reals an additive one;
- `ComplexForm.lean` proves the reason the paper gives for not extending
  the framework to the complex numbers: every complex number is a limit
  of $z_n w_n$ with $z_n \to 0$ and $w_n \to +\infty$.

The build has no gaps (`lake build` reports no `sorry`), and every theorem
depends only on the standard axioms of Lean.

```sh
cd lean
lake exe cache get   # once: downloads the prebuilt Mathlib
lake build
lake lint --linters .unusedVariables,.deprecated   # lint pass; no warning
```

The correspondence between the paper and the formalization is checked by
a script: every numbered item of the paper is named in a Lean docstring,
every Lean file, declaration and test the paper cites exists, the
number of tests the paper states is the number of tests in the suite,
every declaration that the Lean documentation, the README files and the
test sources quote exists and is declared once, every item and section of
the paper that they name exists in the paper, and the numbers of tests and
of theorems that the README files state are the actual ones.

```sh
python lean/tools/check_citations.py
```

The checker reads the Lean sources with a small comment lexer. That lexer
is itself tested against Lean: `python lean/tools/check_lexer.py --mathlib all`
compares it with Lean's own parsers on the files of the library, on
mutants of them and on the files of Mathlib.

See [`lean/README.md`](lean/README.md) for the coverage table and the
findings that changed the paper.

## Reference implementation

The C++ reference implementation lives in [`test/`](test/) and provides an
`IntervalNumber` class plus 150 Google Test unit tests verifying the
operations and identities stated in the paper: exhaustively on the 28
interval numbers with endpoints in $\{-\infty, -2, -1, 0, 1, 2, +\infty\}$,
and on 20000 random interval numbers per family of laws, drawn with a
fixed seed from endpoints on which the arithmetic of `double` is exact.
Every law the tests assert is proved in Lean. Two results of the paper are
enumerations that the tests carry out and Lean does not: the number of
triples of signs that are not associative, and the maximal associative sets
of signs (both after Proposition 5.13). The class is a single header; the
suite is built from two translation units that include it.

```bash
cd test
cmake -S . -B build
cmake --build build --config Release
ctest --test-dir build --output-on-failure -C Release
```

The implementation is a conformance artefact; the mathematical claims of the
paper are stated and justified in the manuscript itself and do not depend on
it.

## Credits

The author gratefully acknowledges:

- Eric Lengyel, for insightful questions during the more recent development
  of this work
- AI assistants, for review, critique, and editorial support during the
  preparation of the manuscript

Personal acknowledgments to the author's parents, Monika Friedel Nopper and
Ernst Christian Nopper; his wife, Iris Karoline Nopper; his family and
friends; and his close colleagues.

## License

Code: MIT. Paper text and figures: CC BY 4.0. See [LICENSE](LICENSE).
