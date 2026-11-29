module

public import IntervalNumbers.Pow

@[expose] public section

/-!
# Non-associativity and the classical indeterminate forms (paper §5.2, §6)

## Main declarations

* `IntervalNumber.bracket_a_bc`, `IntervalNumber.bracket_ab_c`: the two bracketings `a · (b · c)`
  and `(a · b) · c` of the counterexample of **Proposition 5.5**;
* `IntervalNumber.not_assoc`: **Proposition 5.5**, multiplication is not associative;
* `IntervalNumber.sign_reflection`: the identity `0 · ∞ = -1 · (0 · (-∞))` of paper §6.1;
* `IntervalNumber.zero_mul_top`, `IntervalNumber.zero_mul_neg_top`, `IntervalNumber.zero_div_zero`,
  `IntervalNumber.top_sub_top`, `IntervalNumber.top_div_top`, `IntervalNumber.zero_pow_zero`,
  `IntervalNumber.one_pow_top`, `IntervalNumber.top_pow_zero`, `IntervalNumber.bot_pow_zero`: the
  table of paper §6.3 and the sign-reflected variant `(-∞) ^ 0 = I[1, 1]`.

The interval numbers are written with point intervals, as in the paper: `point 0 * point ∞` is
`0 · ∞`, `point 0 / point 0` is `0 / 0` and so on.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The classical indeterminate forms (paper §6.3) -/

/-- **Rule I**: `0 · ∞ = I[0, ∞]`. -/
theorem zero_mul_top : point 0 * point ∞ = I[0, ∞] := by simp [mul_def, cand, V, ofPair]

/-- **Rule II**: `0 · (-∞) = I[-∞, 0]`. -/
theorem zero_mul_neg_top : point 0 * point (-∞) = I[-∞, 0] := by simp [mul_def, cand, V, ofPair]

/-- `0 / 0 = I[-∞, ∞]`. -/
theorem zero_div_zero : point 0 / point 0 = I[-∞, ∞] := by
  rw [div_point_zero]
  simp [mul_def, recip, cand, V, ofPair]

/-- `∞ - ∞ = I[-∞, ∞]`. -/
theorem top_sub_top : point ∞ - point ∞ = I[-∞, ∞] := by simp [sub_def, candSub, Vsub, ofPair]

/-- `∞ / ∞ = I[0, ∞]`. -/
theorem top_div_top : point ∞ / point ∞ = I[0, ∞] := by
  rw [div_point_top]
  simp [mul_def, cand, V, ofPair]

theorem point_neg_top_eq_pair_neg_top : (point (-∞) : IntervalNumber) = I[-∞, -∞] :=
  IntervalNumber.ext (by simp) (by simp)

/-- `∞ / (-∞) = I[-∞, 0]`: the divisor's reciprocal is the signed zero `0⁻` of Rule II, so the
result is `-Ω`, not `Ω`. -/
theorem top_div_neg_top : point ∞ / point (-∞) = I[-∞, 0] := by
  rw [point_top_eq_pair_top, point_neg_top_eq_pair_neg_top, div_neg_top]
  simp [mul_def, cand, V, ofPair]

/-- `(-∞) / ∞ = I[-∞, 0]`. -/
theorem neg_top_div_top : point (-∞) / point ∞ = I[-∞, 0] := by
  rw [div_point_top]
  simp [mul_def, cand, V, ofPair]

/-- `(-∞) / (-∞) = I[0, ∞]`: again the signed zero `0⁻` of Rule II. -/
theorem neg_top_div_neg_top : point (-∞) / point (-∞) = I[0, ∞] := by
  rw [point_neg_top_eq_pair_neg_top, div_neg_top]
  simp [mul_def, cand, V, ofPair]

/-- `0 ^ 0 = I[0, ∞]`. -/
theorem zero_pow_zero : pow (point 0) (point 0) = some I[0, ∞] := by
  rw [pow_point_point, Vhat_zero_zero]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hullSet_pair le_top, ofPair_eq le_top]

/-- `1 ^ ∞ = I[0, ∞]`. -/
theorem one_pow_top : pow (point 1) (point ∞) = some I[0, ∞] := by
  rw [pow_point_point, Vhat_one_top]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hullSet_pair le_top, ofPair_eq le_top]

/-- `∞ ^ 0 = I[0, ∞]`. -/
theorem top_pow_zero : pow (point ∞) (point 0) = some I[0, ∞] := by
  rw [pow_point_point, Vhat_top_zero]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hullSet_pair le_top, ofPair_eq le_top]

/-- `(-∞) ^ 0 = I[1, 1]`. Unlike `∞ ^ 0`, this is not an indeterminate form: a real power of a
negative base has an integer exponent, an integer exponent tending to `0` is `0` eventually, and
`x ^ 0 = 1` for a real `x` (paper Theorem 6.1; `LpowInt_bot_zero_eq` in `ClassicalLimits.lean`). -/
theorem bot_pow_zero : pow (point (-∞)) (point 0) = some I[1, 1] := by
  have h : hullSet ({1} : Set EReal) = some I[1, 1] := by
    rw [ofPair_eq (le_refl (1 : EReal))]
    exact hullSet_eq ⟨1, rfl⟩ le_rfl rfl rfl
      (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc).symm)
      (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc))
  rw [pow_point_point, EReal.neg_top, Vhat_bot_zero]
  simp only [Finset.coe_singleton]
  exact h

/-! ### The sign-reflection identity (paper §6.1) -/

/-- `-1 · I[-∞, 0] = I[0, ∞]`: Rule I follows from Rule II by scalar multiplication. -/
theorem neg_one_mul_neg_omega : point ((-1 : ℝ) : EReal) * I[-∞, 0] = I[0, ∞] := by
  simp [mul_def, cand, V, ofPair, one_ne_top, one_ne_bot]

/-- `0 · ∞ = -1 · (0 · (-∞))`, that is, `Ω = -1 · (-Ω)`. -/
theorem sign_reflection :
    point ((-1 : ℝ) : EReal) * (point 0 * point (-∞)) = point 0 * point ∞ := by
  rw [zero_mul_neg_top, neg_one_mul_neg_omega, zero_mul_top]

/-! ### Proposition 5.5: multiplication is not associative -/

/-- **Proposition 5.5**, the bracketing `a · (b · c)`, the paper's right bracketing (`b · c` is
formed first): for `a = -1`, `b = 0`, `c = -∞`, `a · (b · c) = I[0, ∞]`. -/
theorem bracket_a_bc :
    point ((-1 : ℝ) : EReal) * (point 0 * point (-∞)) = I[0, ∞] := by
  rw [zero_mul_neg_top, neg_one_mul_neg_omega]

/-- **Proposition 5.5**, the bracketing `(a · b) · c`, the paper's left bracketing (`a · b` is
formed first): for `a = -1`, `b = 0`, `c = -∞`, `(a · b) · c = I[-∞, 0]`. -/
theorem bracket_ab_c :
    (point ((-1 : ℝ) : EReal) * point 0) * point (-∞) = I[-∞, 0] := by
  simp [mul_def, cand, V, ofPair, one_ne_top, one_ne_bot]

/-- The two results differ. -/
theorem zero_top_ne_neg_top_zero : I[0, ∞] ≠ I[-∞, 0] := by simp [ofPair]

/-- **Proposition 5.5**: multiplication of interval numbers is not associative. -/
theorem not_assoc : ¬ ∀ a b c : IntervalNumber, a * (b * c) = (a * b) * c := by
  intro h
  have h1 := h (point ((-1 : ℝ) : EReal)) (point 0) (point (-∞))
  rw [bracket_a_bc, bracket_ab_c] at h1
  exact zero_top_ne_neg_top_zero h1

end IntervalNumber

end
