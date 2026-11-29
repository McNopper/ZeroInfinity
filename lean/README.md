# Lean formalization

Machine-checked proofs of the results of the paper
[*Interval Numbers: A Formal Algebraic Framework for Indeterminate Forms*](../paper.pdf),
using Lean 4 and Mathlib. Each theorem names the paper item it proves in its documentation.

## Building

```sh
lake exe cache get   # once: downloads the prebuilt Mathlib
lake build
```

`lake build` exiting with `0` and no warning about `sorry` means that every
theorem listed below is proved. `lake lint` runs the Mathlib style linters.

## What is proved

| Paper item | Status | Where |
| --- | --- | --- |
| Def. 3.1, 3.2 (interval numbers, point intervals), §3.1 hull | defined | `Basic.lean` |
| Def. 4.1–4.6 (·, +, −, reciprocal, ÷, \|·\|), Def. 4.7 (power) | defined | `Mul.lean` … `Pow.lean` |
| Prop. 3.1 (hull well defined) | proved | `Embedding.lean` |
| Prop. 5.2 (embedding of the extended reals) | proved | `Embedding.lean` |
| Thm. 5.1 (unital magma: closure, identity, uniqueness) | proved | `Mul.lean` |
| Prop. 5.3 (inclusion monotonicity), for ·, +, −, ^, \|·\| | proved | `Monotone.lean` |
| Remark 5.4 (reciprocal and division: only `[0,0]` breaks monotonicity) | proved, with a proof instead of the finite check | `Reciprocal.lean` |
| Prop. 5.5 (not associative), the counterexample | proved | `ClassicalForms.lean` |
| §6.1 sign-reflection identity, §6.3 table of classical forms | proved | `ClassicalForms.lean` |
| §4.1 reduction to the classical formula, scalar multiplication | proved | `Examples.lean` |
| Examples 6.1, 6.2 | proved | `Examples.lean` |

Beyond the paper, `Algebra.lean` establishes structure the paper leaves open:

| Result | Status |
| --- | --- |
| Multiplication is commutative (a *commutative* unital magma) | proved |
| Addition is associative and commutative with identity `I[0, 0]`: a commutative monoid | proved (`AddCommMonoid` instance) |
| Negation: `-(-I) = I`, `-I = (-1) · I`, `-(I + J) = -J + -I`, `I - J = I + (-J)` | proved |

## Not yet proved

- Prop. 3.2 and the limit witnesses (§3.7, §4.7, §6.4): these are statements about sequences.
- The admissible domain of Def. 4.7 and the reduction to corner formulas.
- Sub-distributivity `I · (J + K) ⊆ I · J + I · K`: it holds on the grid
  `{-∞, -2, -1, 0, 1, 2, ∞}`, which is evidence, not a proof.

## Findings that affect the paper

- The proof of Prop. 5.3 uses a lemma the paper does not state
  (`IntervalNumber.exists_corner_of_mem_V`).
- Remark 5.4 is supported by a finite grid check; `Reciprocal.lean` gives a proof.
- Def. 4.7 uses "`b ^ e` defined in the extended reals" without defining it; `Pow.lean`
  supplies the table.
- The sign-reflected quotients `(+∞) / (-∞) = I[0, ∞]` and `(-∞) / (-∞) = I[-∞, 0]` do not
  contain the limits of `n / (-n)` and `(-n) / (-n)`.
