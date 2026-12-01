# Lean formalization

Machine-checked proofs of the results of the paper
[*Interval Numbers: A Formal Algebraic Framework for Indeterminate Forms*](../paper.pdf),
using Lean 4 and Mathlib. The documentation of each theorem that proves a
numbered result of the paper names that result.

## Building

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib
lake build
lake lint --linters .unusedVariables,.deprecated   # lint pass; no warning
```

`lake build` exiting with `0` and no warning about `sorry` means that every
theorem listed below is proved. A plain `lake lint` has nothing to do on an
up-to-date build (it then only reports that no environment linters were
run); the command above re-elaborates every module with the compiler's
linters enabled and reports no warning.

The axioms of every theorem in the library are listed by one command, which
writes a `#print axioms` line for each `theorem` in `IntervalNumbers/` and
runs it:

```sh
pat="^\s*(@\[[^]]*\]\s*)?(theorem|lemma)\s+[A-Za-z0-9_']+"
{ echo 'import IntervalNumbers'
  grep -rhoE "$pat" IntervalNumbers/*.lean \
    | awk '{print "#print axioms IntervalNumber." $NF}'; } > /tmp/Axioms.lean
lake env lean /tmp/Axioms.lean \
  | sed -E 's/.*depends on axioms: //' | sort | uniq -c
```

At the time of writing, the output is one line per theorem, 683 in total:

```text
    682 [propext, Classical.choice, Quot.sound]
      1 [propext, Quot.sound]
```

Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean (one theorem, `not_even_of_odd`,
does not use `Classical.choice` and lists the other two). No name is
declared twice, so the lines are 683 different theorems.

## What is proved

| Paper item | Status | Where |
| --- | --- | --- |
| Def. 3.2, 3.3 (interval numbers, point intervals), §3.1 hull | defined | `Basic.lean` |
| Def. 3.4 (foundation intervals `Ω = I[0, ∞]`, `-Ω = I[-∞, 0]`) | the intervals are `I[0, ∞]` and `I[-∞, 0]` | `Limits.lean`, `ClassicalForms.lean` |
| Def. 4.1–4.6 (·, +, −, reciprocal, ÷ with its signed zero `div_neg_top`, \|·\|) | defined | `Mul.lean` … `Abs.lean` |
| Def. 4.7 (power) and its table of defined powers | defined; the table is proved for real bases (`epow_of_real`, `epow_coe_int`, `epow_coe_nat`) | `Pow.lean`, `PowReduction.lean` |
| Def. 4.7 (admissible domain) | proved: `(I, E)` is admissible exactly when every point of `I × E` has a power (`admissible_iff`), and `I ^ E` is `none` exactly off the domain (`pow_eq_none_iff`) | `Pow.lean` |
| §4.7 reduction formulas for point integer exponents (`pow_zero_exponent`, `pow_mono_nonneg`, `pow_odd`, `pow_even_nonpos`, `pow_even_span`, `pow_zneg_pos`, `pow_zneg_neg_odd`, `pow_zneg_neg_even`), for endpoints in `ℝ ∪ {±∞}` | proved | `PowReduction.lean` |
| Prop. 3.1 (hull well defined) | proved | `Embedding.lean` |
| Prop. 3.5 (tightness of the foundation intervals: `L⁺ = [0, ∞]`, `L⁻ = [-∞, 0]`) | proved | `Limits.lean` |
| Prop. 4.8 (corner formula and attainment: `I ^ E` is the hull of the values of the value map at the critical pairs) | proved (`pow_eq_hullSet_candPow`, `pow_endpoints_mem`) | `PowAttainment.lean` |
| Prop. 5.2 (embedding of the extended reals) | proved | `Embedding.lean` |
| Thm. 5.1 (commutative unital magma: closure, commutativity, identity, uniqueness) | proved | `Mul.lean`, `Algebra.lean` |
| Prop. 5.3 (inclusion monotonicity), for ·, +, −, ^, \|·\|, with its corner lemma (`exists_corner_of_mem_V`, `brackets_add`, `brackets_sub`) | proved | `Monotone.lean` |
| Remark 5.4 (reciprocal and division: only `[0,0]` breaks monotonicity) | proved, with a proof instead of the finite check | `Reciprocal.lean`, `Algebra.lean` |
| Prop. 5.5 (not associative), the counterexample | proved | `ClassicalForms.lean` |
| Prop. 5.6 (addition is a commutative monoid) | proved | `Algebra.lean` |
| Prop. 5.7 (negation: `-(-I) = I`, `-(I + J) = -J + -I`, `I - J = I + (-J)`, `-I = (-1) · I`) | proved | `Algebra.lean` |
| Prop. 5.8 (join-semilattice: join laws, a meet whenever two intervals intersect, absorption) | proved | `Algebra.lean` |
| Thm. 5.9 (**sub-distributivity**: `I · (J + K) ⊆ I · J + I · K`) | proved | `Distrib.lean` |
| Prop. 5.10 (distributivity fails) | proved | `Distrib.lean` |
| Prop. 5.11 (**associativity away from zero**: `(P · Q) · K = P · (Q · K)` when no factor contains `0`; the interval numbers not containing `0` form a `CommMonoid`) | proved (`mul_assoc_of_notMem_zero`, `WithoutZero`) | `Assoc.lean` |
| Prop. 5.12 (**negation and multiplication**: `(-I) · J = -(I · J)` when no endpoint of `I` is `0` or no endpoint of `J` is infinite; not in general: `I[0, 2] · I[-∞, -1]` is a counterexample, and at point intervals the failure is the counterexample of Prop. 5.5) | proved (`neg_mul_eq`, `neg_mul_ne`, `neg_mul_ne_point`) | `Monotone.lean`, `Assoc.lean` |
| Prop. 5.13 (**associativity is decided by signs**: the sign `σ` of an interval number is the interval number of the signs `-∞, -1, 0, 1, ∞` of its endpoints; `σ(I · J) = σ(I) · σ(J)`, and `(P · Q) · K = P · (Q · K)` exactly when the triple of the signs is associative, so whether a triple is associative depends only on its signs) | proved (`sgnI_mul`, `mul_assoc_iff_sgnI`, `mul_assoc_iff_of_sgnI_eq`) | `AssocSign.lean` |
| Prop. 5.14 (**invertible elements**: `I · J = I[1, 1]` only for the point intervals of a real `r ≠ 0` and of `r⁻¹`, and `I + J = I[0, 0]` only for the point intervals of a real `r` and of `-r`) | proved (`mul_eq_point_one_iff`, `add_eq_point_zero_iff`) | `Inverses.lean` |
| Not a numbered item. §4.5, "The reciprocal as an inverse": `1 / (1 / J) = J` and `I ≤ (I ÷ J) · J` for a divisor that avoids `0` and is not an infinite point; §4.6: `\|I · J\| = \|I\| · \|J\|`; and `\|-I\| = \|I\|` | proved (`recip_recip`, `le_div_mul`; `abs_mul`; `abs_neg`) | `Reciprocal.lean`, `AbsoluteValue.lean`, `Algebra.lean` |
| Not a numbered item. §5.4, "Bounded interval numbers": `(P · Q) · K = P · (Q · K)` when `P`, `Q` and `K` have finite endpoints, so that associativity can fail only for a triple with a factor containing `0` and an unbounded factor | proved (`mul_assoc_of_bounded`, with `bounded_mul`; both cases from `mul_assoc_of_cornersDefined`) | `Assoc.lean` |
| Not a numbered item. §5.4, after Prop. 5.13: `(P · Q) · K = P · (Q · K)` when no endpoint of `P`, `Q` and `K` is `0`; these interval numbers are closed under multiplication and form a `CommMonoid` that contains the one of Prop. 5.11, so a triple that is not associative has a factor with an endpoint `0` | proved (`mul_assoc_of_endpointsNeZero`, `endpointsNeZero_mul`, `WithoutZeroEndpoint`; from `mul_assoc_of_cornersDefined`) | `AssocSign.lean` |
| Thm. 6.1 (limit sets of the classical forms: `L(0/0) = L(∞ - ∞) = [-∞, ∞]`, `L(∞/∞) = L((-∞)/(-∞)) = [0, ∞]`, `L(∞/(-∞)) = L((-∞)/∞) = [-∞, 0]`, `L(0⁰) = L(1^±∞) = L(∞⁰) = [0, ∞]`, `L((-∞)⁰) = {1}`; the two products are Prop. 3.5) | proved | `ClassicalLimits.lean` |
| Thm. 6.2 (**soundness of composite expressions**, the counterpart of the fundamental theorem of interval analysis: the interval value of an expression over `+, -, ·, ÷, \|·\|` and an admissible power contains its real value, and the limits of the real values; the real value is chosen per occurrence of a leaf, so two occurrences of one interval number may carry different values; division is not inclusion-monotone, and the proof needs the inclusion only for a point divisor other than `0`) | proved (`Valuation`, `Expr`, `ival`, `rval`, `sound`, `sound_of_tendsto`; `mem_div`) | `Soundness.lean` |
| §6.1 sign-reflection identity, §6.3 table of classical forms | proved | `ClassicalForms.lean` |
| §4.1 reduction to the classical formula, scalar multiplication | proved | `Examples.lean` |
| §6.2, the two worked examples `\|0 / 0\| + ∞ = ∞` and `∞ / ∞ + ∞ = ∞` | proved (`abs_zero_div_zero_add_top`, `top_div_top_add_top`) | `Examples.lean` |
| §7.3, complex numbers: every complex number is a limit of `zₙ wₙ` with `zₙ → 0` and the real `wₙ → +∞` | proved (`tendsto_zero_mul_infty`) | `ComplexForm.lean` |

No item of the paper is left unproved. The paper's inline numerical examples
and the worked limits of its §6.5 are illustrations of the results above.

The tests of the implementation assert laws, and each law they assert is
proved in this library; the comments of the tests name the theorem.

The correspondence between the paper and the formalization is checked by a
script (from the repository root):

```sh
python lean/tools/check_citations.py
```

It checks that every numbered item of the paper (read from `paper.aux`, so
build the paper first) is named in a Lean docstring with its kind, that every
Lean file, Lean declaration and test the paper cites exists, that the
number of tests the paper states is the number of tests in the suite, and
that every bibliography entry is cited. Four checks concern the texts other
than the paper: every declaration, Lean file and test that the documentation
comments of the library, the two README files and the test sources quote in
backticks exists; no name is declared twice in the library; every numbered
item and every section of the paper that the Lean sources, the README files
and the test sources name exists in the paper, the item with the kind it is
given; and the numbers of tests and of theorems that the README files state
are those of the suite and of the library. A cited or quoted declaration
must be declared in code; a mention in a comment does not count. The script
exits with `0` and prints `OK` when everything agrees.

Only the documentation comments of Lean count for the first check, the
docstrings `/-- ... -/` and the module docstrings `/-! ... -/`; line comments,
plain block comments, string literals and quoted names do not. The script
reads the Lean sources with a small lexer for exactly these constructs; it is
not a complete Lean parser, and its self-test lists the cases it handles,
together with the cases of the checks on quoted names, declarations,
references and counts:

```sh
python lean/tools/check_citations.py --selftest
```

The lexer is tested against Lean itself. `lean/tools/check_lexer.py` builds the
program `lean/tools/LeanDocspans.lean`, which parses Lean files with Lean's own
parsers, without elaborating them, and prints where Lean finds the opening
token of every documentation comment. Those positions must equal the ones
the lexer reports, on three corpora: the files of this library; mutants of
them (strings, raw strings, character literals, quoted names, primes in
identifiers, nested comments, docstrings and comment markers that are not
documentation); and the files of Mathlib (the first run imports Mathlib
into the oracle, which takes a few minutes). Files that do not parse
without elaboration are counted and skipped. As a control, the regular
expression that an earlier version of the checker used in place of a lexer
is compared as well, and must be rejected:

```sh
python lean/tools/check_lexer.py --mathlib all
```

It exits with `0` and prints `OK` when the lexer agrees with Lean on every
parsed file and the control is rejected. This is a differential test on
the files it ran on, not a proof that the lexer is correct on all inputs.

The results of Section 5.3 of the paper were obtained while proving its
content: the earlier version characterized `(ℐ, ·)` as a unital magma and
left distributivity open. Asking the proof assistant which laws *do* hold
produced `Algebra.lean` and `Distrib.lean`.

## Findings that changed the paper

The paper lists nine places in which the formalization changed it (its
§5.6). In the paper's order:

1. Remark 5.4 was supported by a finite grid check; `Reciprocal.lean` gives a
   proof, and the paper now gives it too.
2. The proof of Prop. 5.3 uses a lemma the paper did not state
   (`IntervalNumber.exists_corner_of_mem_V`); the paper now states it as the
   corner lemma.
3. Def. 4.7 used "`b ^ e` defined in the extended reals" without defining it;
   `Pow.lean` supplies the table, now in the paper. Formalizing the reduction
   formulas of §4.7 (`PowReduction.lean`) showed that they hold for arbitrary
   endpoints in `ℝ ∪ {±∞}` once `(-∞) ^ k` is read from that table; the paper
   now says so.
4. The results of the paper's §5.3 were obtained by asking the proof assistant
   which laws addition and multiplication do satisfy (`Algebra.lean`,
   `Distrib.lean`); they were not part of the earlier version. In particular
   its limitation "no proven distributivity" is replaced by a theorem and a
   counterexample: sub-distributivity holds, distributivity fails.
5. Formalizing the limit sets (`ClassicalLimits.lean`) showed that under
   `I ÷ J := I · (1 / J)` the sign-reflected quotients `(+∞) / (-∞) = I[0, ∞]`
   and `(-∞) / (-∞) = I[-∞, 0]` do not contain the limits of `n / (-n)` and
   `(-n) / (-n)`. `Div.lean` now implements the signed zero of Def. 4.5,
   `I ÷ I[-∞, -∞] := (-I) · I[0, 0]`, with which all four quotients of
   infinite point intervals are limit hulls (Thm. 6.1).
6. Stating the limit theorem for the signed variant `(-∞) ^ 0` showed
   that the value `I[0, ∞]`, which an earlier version of the paper
   assigned to it by symmetry with `(+∞) ^ 0`, is not the set of limits
   of the form: a real power of a negative base has an integer exponent,
   integer exponents tending to `0` are `0` eventually, and `x ^ 0 = 1` for
   real `x`. The paper now assigns `(-∞) ^ 0 = I[1, 1]`
   (`ClassicalLimits.lean`, `LpowInt_bot_zero_eq`).
7. In Lean the meet of two interval numbers is an optional value
   (`IntervalNumber.meet`): two disjoint interval numbers have none. An
   earlier version of the paper called `ℐ` a lattice; Prop. 5.8 now states
   the exact structure, a join-semilattice whose meet exists whenever two
   intervals intersect.
8. Stating the admissible domain of Def. 4.7 in Lean showed that the earlier
   formal `pow`, the hull of the image set without a guard, still returned a
   value for pairs outside the domain (`I[-∞, -1] ^ I[1, 2]` gave `I[-∞, ∞]`,
   although `(-∞)^y` is undefined for `y = 3/2`). `Pow.lean` now proves that
   the domain consists exactly of the pairs on which every point has a power
   (`admissible_iff`) and guards `pow` with it (`pow_eq_none_iff`), as the C++
   implementation already did; a C++ test pins the agreement.
9. Proving that the hull endpoints of a power are attained gave more than the
   paper asked for: the corner formula of Prop. 4.8, which reduces `I ^ E` to
   the values of the value map at at most nine pairs. The paper states it as
   a proposition, and a C++ test compares the implementation with it.

Further results and changes, which the paper reports after that list or in
the sections named:

- The earlier version of the paper left associativity of multiplication on
  intervals bounded away from zero as future work. `Assoc.lean` proves it,
  and a little more: the interval numbers not containing `0` form a
  commutative monoid (Prop. 5.11).
- Stating the soundness of composite expressions as a theorem about a syntax
  of expressions (`Soundness.lean`, Thm. 6.2) replaced the paper's informal
  statement that the operations are sound one by one. The theorem is the
  counterpart of the fundamental theorem of interval analysis, and the
  paper names it so. The classical proof rests on the inclusion isotonicity
  of every operation; division is not inclusion-monotone here (Rem. 5.4),
  and the proof (`mem_div`) needs the inclusion only for a point divisor
  other than `0`. The interval value is not an enclosure of containment
  sets, as the extended theorem of cset theory is.
- In floating point, `a * (b + c)` and `a * b + a * c` round along different
  paths and can differ by a few ulps; the inclusion laws hold exactly only
  in `ℝ ∪ {±∞}`. The paper documents this, and a C++ test pins the
  example.
- The paper is confined to the real numbers. An earlier version discussed
  an extension to the complex plane informally; `ComplexForm.lean` proves
  the reason why none is offered: every complex number is a limit of
  `zₙ wₙ` with `zₙ → 0` in `ℂ` and `wₙ → +∞`, so no proper interval can be
  the set of limits of the form `0 · ∞`.
- The randomized conformance tests of the C++ implementation were written
  under the assumption that negation commutes with multiplication,
  `(-I) · J = -(I · J)`. They refuted it. `Assoc.lean` proves the law when
  no endpoint of `I` is `0` or no endpoint of `J` is infinite
  (`neg_mul_eq`) and a counterexample (`neg_mul_ne`); since `-I = (-1) · I`,
  the law is the associativity of `(-1)`, `I` and `J`, and at point
  intervals its failure is the counterexample of Prop. 5.5
  (`neg_mul_ne_point`). The paper states both as Proposition 5.12.
- A review found that the randomized tests asserted three more laws that
  no theorem proved: `1 / (1 / J) = J`, `I ≤ (I ÷ J) · J` and `|-I| = |I|`.
  They are proved now (`Reciprocal.lean`, `Algebra.lean`), and the paper
  states the first two in §4.5. A fourth, `|I · J| = |I| · |J|`, is proved
  as well (`AbsoluteValue.lean`), and the paper states it in §4.6.
- A later review compared the paper's proof sketches with the Lean proofs
  step by step. Three sketches contained a step that the Lean proof does not
  take and that is false as stated: in the proof of Prop. 5.6, that an
  indeterminate pair of upper endpoints forces an indeterminate pair of
  lower endpoints (`I[0, ∞] + I[-∞, -∞]` has the first and not the second);
  in the corner lemma of Prop. 5.3, that an indeterminate sum at a point
  of `I × J` makes `I` or `J` a point interval (`I[0, ∞] + I[-∞, 0]`); and
  in the proof of Thm. 5.9, that a defined sum has the sign of one of its
  summands (`1 + (-1)` has the sign of neither). The results are unaffected.
  The paper now gives the steps of the Lean proofs for the first two
  (`add_closed`, `brackets_add`, `brackets_sub`), and for the third a case
  distinction over the factor, as in `Vlo_add_le` and `Vhi_addHi_le`.
- The same review found that a question the paper called open, whether the
  interval numbers not containing `0` are the largest family on which
  multiplication is associative, is answered by classical interval
  arithmetic: multiplication is associative on the bounded interval numbers
  too (`mul_assoc_of_bounded`), the two families are not comparable, and
  their union is not associative (Prop. 5.5). `Assoc.lean` derives both
  cases from one statement, `mul_assoc_of_cornersDefined`: associativity
  holds when no corner of a product that occurs is an indeterminate pair.
  So a triple that is not associative has a factor containing `0` and an
  unbounded factor.
- Enumerations in the review's model of the definitions then suggested that
  whether a triple is associative depends only on the signs of its
  endpoints, the infinities being signs of their own. `AssocSign.lean`
  proves it (Prop. 5.13): the sign is a homomorphism for the product
  (`sgnI_mul`), and a triple is associative exactly when the triple of its
  signs is (`mul_assoc_iff_sgnI`). So associativity is a question about the
  `15³ = 3375` triples of signs, of which 326 are not associative, and a
  family of interval numbers is associative exactly when the set of its
  signs is: there are exactly seven maximal families on which
  multiplication is associative. The two counts are enumerations in C++
  tests, not Lean theorems. For one of the seven, associativity is proved
  in Lean directly: the interval numbers no endpoint of which is `0` are
  closed under multiplication (`endpointsNeZero_mul`) and associative
  (`mul_assoc_of_endpointsNeZero`), a commutative monoid that contains the
  one of Prop. 5.11. So those of Prop. 5.11 are not maximal, and a triple
  that is not associative has a factor with an endpoint `0`.
- The paper's table of limitations said of multiplicative inverses only
  that intervals containing `0` strictly have none, and of additive ones
  that `-I` need not be one. `Inverses.lean` proves the exact statements
  (Prop. 5.14): only the point intervals of the nonzero reals have a
  multiplicative inverse, and only those of the reals an additive one
  (`mul_eq_point_one_iff`, `add_eq_point_zero_iff`).
- The two worked examples of the paper's §6.2 carried the numbers 6.1 and
  6.2, which Theorems 6.1 and 6.2 carry as well. They are not numbered any
  more, and their theorems are named after their statements
  (`abs_zero_div_zero_add_top`, `top_div_top_add_top`).
