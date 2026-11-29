module

public import IntervalNumbers.Div

@[expose] public section

/-!
# Absolute value of an interval number (paper §4.6)

## Main declarations

* `IntervalNumber.abs`: the absolute value `|I|` of paper Def. 4.6.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- The **absolute value** `|I|` of an interval number (paper Def. 4.6). It is defined by order
rather than by endpoint multiplication, so that no indeterminate product `0 · ∞` arises for
intervals such as `I[0, ∞]` or `I[-∞, 0]`. -/
def abs (I : IntervalNumber) : IntervalNumber :=
  if 0 ≤ I.lo then I
  else if I.hi ≤ 0 then I[-I.hi, -I.lo]
  else I[0, max (-I.lo) I.hi]

end IntervalNumber

end
