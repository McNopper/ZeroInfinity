module

public import IntervalNumbers.Div
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Exponentiation of interval numbers (paper §4.7)

## Main declarations

* `IntervalNumber.epow`: exponentiation `b ^ e` in the extended real line, `none` where it is
  undefined;
* `IntervalNumber.Vhat`: the exponentiation value map `𝒱̂`;
* `IntervalNumber.pow`: `I ^ E`, the hull of the image set; `none` outside the admissible domain.

## Note on `epow`

Paper Def. 4.7 uses the value `{b ^ e}` "if `b ^ e` is defined in the extended real line" without
tabulating when that is the case; the §3.1 table of defined operations covers only `+`, `-`, `·`
and `/`. `epow` supplies the standard table: positive bases carry every exponent, `0 ^ e` is `0`
for `e > 0` and undefined for `e < 0`, negative bases carry integer exponents only, and the
indeterminate-form points `(0, 0)`, `(1, ±∞)` and `(±∞, 0)` are undefined.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- Exponentiation in the extended real line. It is `none` where the power is undefined, which
includes the indeterminate-form points `(0, 0)`, `(1, ±∞)` and `(±∞, 0)`. -/
def epow : EReal → EReal → Option EReal
  | (b : ℝ), (e : ℝ) =>
      if 0 < b then some ((b ^ e : ℝ) : EReal)
      else if b = 0 then if 0 < e then some 0 else none
      else if e = ⌊e⌋ then some ((b ^ ⌊e⌋ : ℝ) : EReal) else none
  | (b : ℝ), ⊤ => if 1 < b then some ⊤ else if b < 1 ∧ 0 ≤ b then some 0 else none
  | (b : ℝ), ⊥ => if 1 < b then some 0 else if b < 1 ∧ 0 ≤ b then some ⊤ else none
  | ⊤, (e : ℝ) => if 0 < e then some ⊤ else if e < 0 then some 0 else none
  | ⊥, (e : ℝ) =>
      if e = ⌊e⌋ then
        if 0 < e then some (if Even ⌊e⌋ then ⊤ else ⊥)
        else if e < 0 then some 0 else none
      else none
  | ⊤, ⊤ => some ⊤
  | ⊤, ⊥ => some 0
  | ⊥, ⊤ => none
  | ⊥, ⊥ => none

/-- The exponentiation **value map** `𝒱̂` (paper Def. 4.7). It returns `{0, ∞}` at the
indeterminate-form points `(0, 0)`, `(1, ±∞)` and `(±∞, 0)`, the singleton `{b ^ e}` where the
power is defined, and the empty set elsewhere. -/
def Vhat (b e : EReal) : Finset EReal :=
  if (b = 0 ∧ e = 0) ∨ (b = 1 ∧ (e = ⊤ ∨ e = ⊥)) ∨ ((b = ⊤ ∨ b = ⊥) ∧ e = 0) then {0, ⊤}
  else match epow b e with
    | some c => {c}
    | none => ∅

/-- The power of two interval numbers (paper Def. 4.7): the hull of the image set
`𝒮(I, E) = ⋃_{x ∈ I, y ∈ E} 𝒱̂(x, y)`. It is `none` when the image set is empty, that is, outside
the admissible domain. -/
def pow (I E : IntervalNumber) : Option IntervalNumber :=
  hullSet (imageWith Vhat I E)

/-- On point intervals, the power is the hull of the value map at the single point. -/
theorem pow_point_point (a b : EReal) :
    pow (point a) (point b) = hullSet ((Vhat a b : Set EReal)) := by
  simp [pow, imageWith, toSet]

theorem Vhat_zero_zero : Vhat 0 0 = {0, ∞} := by simp [Vhat]

theorem Vhat_one_top : Vhat 1 ∞ = {0, ∞} := by
  simp [Vhat, one_ne_top, one_ne_bot]

theorem Vhat_top_zero : Vhat ∞ 0 = {0, ∞} := by simp [Vhat]

end IntervalNumber

end
