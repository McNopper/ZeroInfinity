module

public import IntervalNumbers.Embedding

@[expose] public section

/-!
# Reduction formulas and worked examples (paper §4, §6)

The numeric examples of the paper are exercised by the C++ unit tests. This file proves the general
statements they illustrate.

## Main declarations

* `IntervalNumber.cand_eq_four`: the classical corner formula of interval arithmetic (§4.1);
* `IntervalNumber.smul_eq_of_ne_zero`, `IntervalNumber.zero_mul_eq`: scalar multiplication by a
  real, with the four subcases for the scalar `0` (§4.1);
* `IntervalNumber.abs_zero_div_zero_add_top`, `IntervalNumber.top_div_top_add_top`: the two
  worked examples of §6.2.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The classical corner formula -/

/-- Where the product is defined, the value map is the singleton of the product. -/
theorem V_of_MulDefined {a b : EReal} (h : MulDefined a b) : V a b = {a * b} := by
  simp [V, h.1, h.2]

/-- **Reduction to the classical formula** (paper §4.1): if no endpoint product is indeterminate,
the candidate set consists of the four corner products. -/
theorem cand_eq_four (I J : IntervalNumber)
    (h : ∀ i ∈ ({I.lo, I.hi} : Finset EReal), ∀ j ∈ ({J.lo, J.hi} : Finset EReal),
      MulDefined i j) :
    cand I J = {I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  simp [cand, V_of_MulDefined (h I.lo (Or.inl rfl) J.lo (Or.inl rfl)),
    V_of_MulDefined (h I.lo (Or.inl rfl) J.hi (Or.inr rfl)),
    V_of_MulDefined (h I.hi (Or.inr rfl) J.lo (Or.inl rfl)),
    V_of_MulDefined (h I.hi (Or.inr rfl) J.hi (Or.inr rfl))]

/-- Under the same hypothesis, `I · J` is the interval bounded by the minimum and the maximum of
the four corner products: the classical formula of interval arithmetic. -/
theorem mul_eq_four (I J : IntervalNumber)
    (h : ∀ i ∈ ({I.lo, I.hi} : Finset EReal), ∀ j ∈ ({J.lo, J.hi} : Finset EReal),
      MulDefined i j) :
    I * J = I[({I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi} : Finset EReal).inf id,
      ({I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi} : Finset EReal).sup id] := by
  rw [← cand_eq_four I J h]
  have h2 : (cand I J).inf id ≤ (cand I J).sup id := (mul I J).lo_le_hi
  exact IntervalNumber.ext (by simp [min_eq_left h2]) (by simp [max_eq_right h2])

/-! ### Scalar multiplication -/

/-- **Scalar multiplication by a nonzero real** (paper §4.1): the endpoints are scaled. For
`r < 0` this exchanges them, which the normalizing notation `I[_, _]` accounts for. -/
theorem smul_eq_of_ne_zero {r : ℝ} (hr : r ≠ 0) (I : IntervalNumber) :
    point (r : EReal) * I = I[(r : EReal) * I.lo, (r : EReal) * I.hi] := by
  have hV : ∀ x : EReal, V ((r : ℝ) : EReal) x = {((r : ℝ) : EReal) * x} := by
    intro x
    apply V_of_MulDefined
    refine ⟨?_, ?_⟩ <;>
      simp [EReal.coe_ne_zero.mpr hr, EReal.coe_ne_top, EReal.coe_ne_bot]
  simp [mul_def, cand, hV, ofPair]

/-- **Scalar multiplication by zero** (paper §4.1): the four subcases, according to whether the
interval reaches `-∞` or `∞`. -/
theorem zero_mul_eq (I : IntervalNumber) :
    point 0 * I = if I.lo = ⊥ ∧ I.hi = ⊤ then I[-∞, ∞]
      else if I.lo = ⊥ then I[-∞, 0] else if I.hi = ⊤ then I[0, ∞] else I[0, 0] := by
  by_cases h3 : I.hi = ⊥
  · have h1 : I.lo = ⊥ := le_bot_iff.mp (I.lo_le_hi.trans_eq h3)
    simp [mul_def, cand, V, ofPair, h1, h3]
  by_cases h1 : I.lo = ⊥ <;> by_cases h2 : I.hi = ⊤ <;> by_cases h4 : I.lo = 0 <;>
    by_cases h5 : I.hi = 0 <;> by_cases h6 : I.lo = ⊤ <;>
    first
    | exact absurd (top_le_iff.mp (by rw [← h6]; exact I.lo_le_hi)) h2
    | simp [mul_def, cand, V, ofPair, h1, h2, h3, h4, h5, h6]

/-- `∞ · I[0, 1] = I[0, ∞]` (paper §4.1): no closed form is asserted for infinite scalars; the
result follows from the candidate set directly. -/
theorem top_mul_zero_one : point ∞ * I[0, 1] = I[0, ∞] := by simp [mul_def, cand, V, ofPair]

/-! ### Addition -/

/-- `I[0, ∞] + I[-∞, 0] = I[-∞, ∞]` (paper §4.2). -/
theorem omega_add_neg_omega : I[0, ∞] + I[-∞, 0] = I[-∞, ∞] := by
  simp [add_def, candAdd, Vadd, ofPair]

/-- `I[-∞, ∞]` absorbs addition on the right. -/
theorem full_add (I : IntervalNumber) : I[-∞, ∞] + I = I[-∞, ∞] := by
  by_cases h : I.hi = ⊥ <;> simp [add_def, candAdd, Vadd, ofPair, h]

/-- `I[-∞, ∞]` absorbs addition on the left. -/
theorem add_full (I : IntervalNumber) : I + I[-∞, ∞] = I[-∞, ∞] := by
  by_cases h : I.hi = ⊥ <;> simp [add_def, candAdd, Vadd, ofPair, h]

/-! ### Absolute value -/

/-- `|I[-∞, 0]| = I[0, ∞]` (paper §4.6). -/
theorem abs_neg_omega : abs I[-∞, 0] = I[0, ∞] := by simp [abs, ofPair]

/-- `|I[0, ∞]| = I[0, ∞]` (paper §4.6). -/
theorem abs_omega : abs I[0, ∞] = I[0, ∞] := by simp [abs, ofPair]

/-! ### Worked examples of paper §6.2 -/

/-- `|0 / 0| = I[0, ∞]`. -/
theorem abs_zero_div_zero : abs (point 0 / point 0) = I[0, ∞] := by
  rw [div_point_zero]
  simp [mul_def, cand, V, recip, abs, point, ofPair]

/-- The first worked example of paper §6.2: `|0 / 0| + ∞ = ∞`. The indeterminate quotient is
absorbed by the sum. -/
theorem abs_zero_div_zero_add_top : abs (point 0 / point 0) + point ∞ = point ∞ := by
  rw [abs_zero_div_zero]
  simp [add_def, candAdd, Vadd, ofPair, point]

/-- The second worked example of paper §6.2: `∞ / ∞ + ∞ = ∞`. -/
theorem top_div_top_add_top : point ∞ / point ∞ + point ∞ = point ∞ := by
  rw [top_div_top]
  simp [add_def, candAdd, Vadd, ofPair, point]

/-- The reciprocal of `I[0, 0]` is the full range (paper §4.4). -/
theorem recip_zero_eq_full : recip I[0, 0] = I[-∞, ∞] := by
  rw [pair_zero_eq_point_zero, recip_eq_point_zero]
  rfl

end IntervalNumber

end
