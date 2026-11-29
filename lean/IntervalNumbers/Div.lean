module

public import IntervalNumbers.Add
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-!
# Reciprocal and division of interval numbers (paper §4.4, §4.5)

## Main declarations

* `IntervalNumber.recip`: the reciprocal `1 / J` of paper Def. 4.4;
* `IntervalNumber.div`: the quotient `I ÷ J = I · (1 / J)` of paper Def. 4.5, installed as `/`,
  with the signed zero `0⁻` for the divisor `I[-∞, -∞]`.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- The **reciprocal** `1 / J` of an interval number (paper Def. 4.4), by cases on the divisor.

The point interval `I[0, 0]` is assigned the full range `I[-∞, ∞]` by convention, and so is a
divisor that strictly contains zero, for which the exact reciprocal is the union of two unbounded
branches of which the result is the convex hull. -/
def recip (J : IntervalNumber) : IntervalNumber :=
  if J.lo = 0 ∧ J.hi = 0 then I[-∞, ∞]
  else if 0 < J.lo ∨ J.hi < 0 then I[J.hi⁻¹, J.lo⁻¹]
  else if J.lo = 0 then I[J.hi⁻¹, ∞]
  else if J.hi = 0 then I[-∞, J.lo⁻¹]
  else I[-∞, ∞]

open Classical in
/-- The quotient of two interval numbers (paper Def. 4.5): `I ÷ J := I · (1 / J)`, with one
exception. The reciprocal of the point divisor `I[∞, ∞]` is the zero `0⁺` of Rule I, and the
reciprocal of the point divisor `I[-∞, -∞]` is the *signed zero* `0⁻` of Rule II: since the
interval `I[0, 0]` carries no sign, the sign is kept on the dividend,
`I ÷ I[-∞, -∞] := (-I) · I[0, 0]`. This is what makes `(+∞) / (-∞) = -Ω` and
`(-∞) / (-∞) = Ω` limit hulls (file `ClassicalLimits.lean`). -/
def div (I J : IntervalNumber) : IntervalNumber :=
  if J = I[-∞, -∞] then I[-I.hi, -I.lo] * point 0 else I * recip J

instance : Div IntervalNumber := ⟨div⟩

open Classical in
/-- Away from the point divisor `I[-∞, -∞]`, the quotient is the product with the reciprocal. -/
theorem div_eq_of_ne {J : IntervalNumber} (h : ¬ J = I[-∞, -∞]) (I : IntervalNumber) :
    I / J = I * recip J := by
  show div I J = I * recip J
  unfold div
  rw [ite_eq_right h]

theorem pair_top_hi : (I[∞, ∞] : IntervalNumber).hi = ⊤ := by simp

theorem pair_neg_top_hi : (I[-∞, -∞] : IntervalNumber).hi = ⊥ := by simp

/-- The point divisors `I[∞, ∞]` and `I[-∞, -∞]` are distinct. -/
theorem pair_top_ne_pair_neg_top : ¬ (I[∞, ∞] : IntervalNumber) = I[-∞, -∞] := by
  intro h
  have h2 := congrArg (fun K : IntervalNumber => K.hi) h
  rw [pair_top_hi, pair_neg_top_hi] at h2
  exact top_ne_bot h2

open Classical in
/-- The quotient by the point divisor `I[-∞, -∞]`. -/
theorem div_neg_top (I : IntervalNumber) : I / I[-∞, -∞] = I[-I.hi, -I.lo] * point 0 := by
  show div I I[-∞, -∞] = I[-I.hi, -I.lo] * point 0
  unfold div
  rw [ite_eq_left rfl]

open Classical in
/-- The quotient by the point divisor `I[∞, ∞]` is the product with the zero of Rule I. -/
theorem div_top (I : IntervalNumber) : I / I[∞, ∞] = I * point 0 := by
  rw [div_eq_of_ne (J := I[∞, ∞]) pair_top_ne_pair_neg_top I]
  congr 1
  refine IntervalNumber.ext (by simp [recip, EReal.inv_top]) (by simp [recip, EReal.inv_top])

theorem point_zero_eq_pair_zero : (point 0 : IntervalNumber) = I[0, 0] :=
  IntervalNumber.ext (by simp) (by simp)

theorem point_top_eq_pair_top : (point ∞ : IntervalNumber) = I[∞, ∞] :=
  IntervalNumber.ext (by simp) (by simp)

theorem pair_zero_ne_pair_neg_top : ¬ (I[0, 0] : IntervalNumber) = I[-∞, -∞] := by
  intro h
  have h2 := congrArg (fun K : IntervalNumber => K.lo) h
  simp at h2

/-- An interval number is the point `I[-∞, -∞]` iff both its endpoints are `-∞`. -/
theorem eq_pair_neg_top_iff {J : IntervalNumber} : J = I[-∞, -∞] ↔ J.lo = ⊥ ∧ J.hi = ⊥ := by
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h1, h2⟩
    obtain ⟨lo, hi, h⟩ := J
    rw [EReal.neg_top, ofPair_eq bot_le]
    dsimp only at h1 h2
    subst h1
    subst h2
    rfl

open Classical in
/-- Quotient by the point `I[0, 0]`. -/
theorem div_point_zero (I : IntervalNumber) : I / point 0 = I * recip (point 0) := by
  refine div_eq_of_ne (J := point 0) (fun h => ?_) I
  rw [point_zero_eq_pair_zero] at h
  exact pair_zero_ne_pair_neg_top h

/-- Quotient by the point `I[∞, ∞]`: the product with the zero of Rule I. -/
theorem div_point_top (I : IntervalNumber) : I / point ∞ = I * point 0 := by
  rw [point_top_eq_pair_top, div_top]

end IntervalNumber

end
