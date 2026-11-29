module

public import IntervalNumbers.Add
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-!
# Reciprocal and division of interval numbers (paper §4.4, §4.5)

## Main declarations

* `IntervalNumber.recip`: the reciprocal `1 / J` of paper Def. 4.4;
* `IntervalNumber.div`: the quotient `I ÷ J = I · (1 / J)` of paper Def. 4.5, installed as `/`.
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

/-- The quotient of two interval numbers, `I ÷ J := I · (1 / J)` (paper Def. 4.5). -/
def div (I J : IntervalNumber) : IntervalNumber := I * recip J

instance : Div IntervalNumber := ⟨div⟩

theorem div_eq (I J : IntervalNumber) : I / J = I * recip J := rfl

end IntervalNumber

end
