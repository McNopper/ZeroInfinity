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

At the time of writing, the output is one line per theorem, 481 in total:

```text
   480 [propext, Classical.choice, Quot.sound]
     1 [propext, Quot.sound]
```

Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean (one theorem needs no description
and lists two of them).

## What is proved

| Paper item | Status | Where |
| --- | --- | --- |
| Def. 3.2, 3.3 (interval numbers, point intervals), §3.1 hull | defined | `Basic.lean` |
| Def. 4.1–4.6 (·, +, −, reciprocal, ÷ with its signed zero `div_neg_top`, \|·\|) | defined | `Mul.lean` … `Abs.lean` |
| Def. 4.7 (power) and its table of defined powers | defined; the table is proved for real bases (`epow_of_real`, `epow_coe_int`, `epow_coe_nat`) | `Pow.lean`, `PowReduction.lean` |
| Def. 4.7 (admissible domain) | proved: `(I, E)` is admissible exactly when every point of `I × E` has a power (`admissible_iff`), and `I ^ E` is `none` exactly off the domain (`pow_eq_none_iff`) | `Pow.lean` |
| §4.7 reduction formulas for point integer exponents (`pow_zero_exponent`, `pow_mono_nonneg`, `pow_odd`, `pow_even_nonpos`, `pow_even_span`, `pow_zneg_pos`, `pow_zneg_neg_odd`, `pow_zneg_neg_even`), for endpoints in `ℝ ∪ {±∞}` | proved | `PowReduction.lean` |
| Prop. 3.1 (hull well defined) | proved | `Embedding.lean` |
| Prop. 3.5 (tightness of the foundation intervals: `L⁺ = [0, ∞]`, `L⁻ = [-∞, 0]`) | proved | `Limits.lean` |
| Prop. 5.2 (embedding of the extended reals) | proved | `Embedding.lean` |
| Thm. 5.1 (commutative unital magma: closure, commutativity, identity, uniqueness) | proved | `Mul.lean`, `Algebra.lean` |
| Prop. 5.3 (inclusion monotonicity), for ·, +, −, ^, \|·\|, with its corner lemma | proved | `Monotone.lean` |
| Remark 5.4 (reciprocal and division: only `[0,0]` breaks monotonicity) | proved, with a proof instead of the finite check | `Reciprocal.lean`, `Algebra.lean` |
| Prop. 5.5 (not associative), the counterexample | proved | `ClassicalForms.lean` |
| Prop. 5.6 (addition is a commutative monoid) | proved | `Algebra.lean` |
| Prop. 5.7 (negation: `-(-I) = I`, `-(I + J) = -J + -I`, `I - J = I + (-J)`, `-I = (-1) · I`) | proved | `Algebra.lean` |
| Prop. 5.8 (join-semilattice: join laws, a meet whenever two intervals intersect, absorption) | proved | `Algebra.lean` |
| Thm. 5.9 (**sub-distributivity**: `I · (J + K) ⊆ I · J + I · K`) | proved | `Distrib.lean` |
| Prop. 5.10 (distributivity fails) | proved | `Distrib.lean` |
| §6.1 sign-reflection identity, §6.3 table of classical forms | proved | `ClassicalForms.lean` |
| Thm. 6.1 (limit sets of the classical forms: `L(0/0) = [-∞, ∞]`, `L(∞/∞) = L((-∞)/(-∞)) = [0, ∞]`, `L(∞/(-∞)) = L((-∞)/∞) = [-∞, 0]`, `L(0⁰) = L(1^±∞) = L(∞⁰) = [0, ∞]`, `L((-∞)⁰) = {1}`) | proved | `ClassicalLimits.lean` |
| §4.1 reduction to the classical formula, scalar multiplication | proved | `Examples.lean` |
| Examples 6.1, 6.2 | proved | `Examples.lean` |

These results were obtained while proving the paper's content: the earlier
version characterized `(ℐ, ·)` as a unital magma and left distributivity
open. Asking the proof assistant which laws *do* hold produced
`Algebra.lean` and `Distrib.lean`, now Section 5.3 of the paper.

## Not yet proved

- The claim of Def. 4.7 that the hull endpoints of a power are attained for a
  general exponent interval (for point integer exponents it follows from the
  reduction formulas in `PowReduction.lean`).

## Findings that changed the paper

- The proof of Prop. 5.3 uses a lemma the paper did not state
  (`IntervalNumber.exists_corner_of_mem_V`); the paper now states it as the
  corner lemma.
- Remark 5.4 was supported by a finite grid check; `Reciprocal.lean` gives a
  proof, and the paper now gives it too.
- Def. 4.7 used "`b ^ e` defined in the extended reals" without defining it;
  `Pow.lean` supplies the table, now in the paper.
- The limitation "no proven distributivity" is replaced by
  `Distrib.lean`: sub-distributivity holds, distributivity fails.
- Formalizing the limit sets (`ClassicalLimits.lean`) showed that under
  `I ÷ J := I · (1 / J)` the sign-reflected quotients `(+∞) / (-∞) = I[0, ∞]`
  and `(-∞) / (-∞) = I[-∞, 0]` do not contain the limits of `n / (-n)` and
  `(-n) / (-n)`. `Div.lean` now implements the signed zero of Def. 4.5,
  `I ÷ I[-∞, -∞] := (-I) · I[0, 0]`, with which all four quotients of
  infinite point intervals are limit hulls (Thm. 6.1).
- Stating the limit theorem for the signed variant `(-∞) ^ 0` showed
  that the value `I[0, ∞]`, which an earlier version of the paper
  assigned to it by symmetry with `(+∞) ^ 0`, is not the set of limits
  of the form: a real power of a negative base has an integer exponent,
  integer exponents tending to `0` are `0` eventually, and `x ^ 0 = 1` for
  real `x`. The paper now assigns `(-∞) ^ 0 = I[1, 1]`
  (`ClassicalLimits.lean`, `LpowInt_bot_zero_eq`).
- Formalizing the reduction formulas of §4.7 (`PowReduction.lean`) showed
  that they hold for arbitrary endpoints in `ℝ ∪ {±∞}` once `(-∞) ^ k` is
  read from the table of defined powers; the paper now says so.
- Stating the admissible domain of Def. 4.7 in Lean showed that the earlier
  formal `pow`, the hull of the image set without a guard, still returned a
  value for pairs outside the domain (`I[-∞, -1] ^ I[1, 2]` gave `I[-∞, ∞]`,
  although `(-∞)^y` is undefined for `y = 3/2`). `Pow.lean` now proves that
  the domain consists exactly of the pairs on which every point has a power
  (`admissible_iff`) and guards `pow` with it (`pow_eq_none_iff`), as the C++
  implementation already did; a C++ test pins the agreement.
- In floating point, `a * (b + c)` and `a * b + a * c` round along different
  paths and can differ by a few ulps; the inclusion laws hold exactly only
  in `ℝ ∪ {±∞}`. The paper documents this, and a C++ test pins the
  example.
