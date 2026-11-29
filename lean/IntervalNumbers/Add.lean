module

public import IntervalNumbers.Mul
public import Mathlib.Data.EReal.Operations

@[expose] public section

/-!
# Addition and subtraction of interval numbers (paper §4.2, §4.3)

## Main declarations

* `IntervalNumber.Vadd`, `IntervalNumber.Vsub`: the value maps `𝒱₊` and `𝒱₋`;
* `IntervalNumber.candAdd`, `IntervalNumber.candSub`: the candidate sets;
* `IntervalNumber.add`, `IntervalNumber.sub`: the operations, installed as `+` and `-`;
* `IntervalNumber.add_eq`, `IntervalNumber.sub_eq`: reduction to the endpoint formulas.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- The additive **value map** `𝒱₊` (paper Def. 4.2). Where `a + b` is defined in the extended real
line, `Vadd a b` is the singleton `{a + b}`; at the indeterminate pair `{a, b} = {∞, -∞}` it is
`{-∞, ∞}`. The sum `a + b` of `EReal` in Mathlib is `-∞` at exactly this pair. -/
def Vadd (a b : EReal) : Finset EReal :=
  {a + b} ∪ if (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) then {⊤} else ∅

/-- The subtractive **value map** `𝒱₋` (paper Def. 4.3). Where `a - b` is defined in the extended
real line, `Vsub a b` is the singleton `{a - b}`; at the indeterminate pairs `a = b = ±∞` it is
`{-∞, ∞}`. The difference `a - b` of `EReal` in Mathlib is `-∞` at exactly these pairs. -/
def Vsub (a b : EReal) : Finset EReal :=
  {a - b} ∪ if a = b ∧ (a = ⊤ ∨ a = ⊥) then {⊤} else ∅

theorem Vadd_nonempty (a b : EReal) : (Vadd a b).Nonempty :=
  (Finset.singleton_nonempty (a + b)).mono Finset.subset_union_left

theorem Vsub_nonempty (a b : EReal) : (Vsub a b).Nonempty :=
  (Finset.singleton_nonempty (a - b)).mono Finset.subset_union_left

/-- The candidate set `𝒞₊(I, J) = 𝒱₊(x₀, y₀) ∪ 𝒱₊(x₁, y₁)` (paper Def. 4.2). -/
def candAdd (I J : IntervalNumber) : Finset EReal := Vadd I.lo J.lo ∪ Vadd I.hi J.hi

/-- The candidate set `𝒞₋(I, J) = 𝒱₋(x₀, y₁) ∪ 𝒱₋(x₁, y₀)` (paper Def. 4.3). -/
def candSub (I J : IntervalNumber) : Finset EReal := Vsub I.lo J.hi ∪ Vsub I.hi J.lo

/-- **Closure**: the candidate set of a sum is never empty. -/
theorem candAdd_nonempty (I J : IntervalNumber) : (candAdd I J).Nonempty :=
  (Vadd_nonempty I.lo J.lo).mono Finset.subset_union_left

/-- **Closure**: the candidate set of a difference is never empty. -/
theorem candSub_nonempty (I J : IntervalNumber) : (candSub I J).Nonempty :=
  (Vsub_nonempty I.lo J.hi).mono Finset.subset_union_left

/-- The sum of two interval numbers, `I + J := Hull(𝒞₊(I, J))` (paper Def. 4.2). -/
def add (I J : IntervalNumber) : IntervalNumber := hull (candAdd_nonempty I J)

/-- The difference of two interval numbers, `I - J := Hull(𝒞₋(I, J))` (paper Def. 4.3). -/
def sub (I J : IntervalNumber) : IntervalNumber := hull (candSub_nonempty I J)

instance : Add IntervalNumber := ⟨add⟩

instance : Sub IntervalNumber := ⟨sub⟩

/-- Unfolding lemma for the sum: the hull of the candidate set, as an endpoint pair. -/
theorem add_def (I J : IntervalNumber) :
    I + J = ⟨(candAdd I J).inf id, (candAdd I J).sup id, (hull (candAdd_nonempty I J)).lo_le_hi⟩ :=
  rfl

/-- Unfolding lemma for the difference: the hull of the candidate set, as an endpoint pair. -/
theorem sub_def (I J : IntervalNumber) :
    I - J = ⟨(candSub I J).inf id, (candSub I J).sup id, (hull (candSub_nonempty I J)).lo_le_hi⟩ :=
  rfl

/-! ### Reduction to the endpoint formulas -/

/-- When neither endpoint sum is indeterminate, `I + J = [x₀ + y₀, x₁ + y₁]` (paper §4.2). -/
theorem add_eq (I J : IntervalNumber)
    (h₀ : ¬ (I.lo = ⊤ ∧ J.lo = ⊥) ∧ ¬ (I.lo = ⊥ ∧ J.lo = ⊤))
    (h₁ : ¬ (I.hi = ⊤ ∧ J.hi = ⊥) ∧ ¬ (I.hi = ⊥ ∧ J.hi = ⊤)) :
    I + J = I[I.lo + J.lo, I.hi + J.hi] := by
  have hcand : candAdd I J = {I.lo + J.lo, I.hi + J.hi} := by simp [candAdd, Vadd, h₀, h₁]
  exact hull_eq_pair (candAdd_nonempty I J) hcand

/-- When neither endpoint difference is indeterminate, `I - J = [x₀ - y₁, x₁ - y₀]` (paper §4.3). -/
theorem sub_eq (I J : IntervalNumber)
    (h₀ : ¬ (I.lo = J.hi ∧ (I.lo = ⊤ ∨ I.lo = ⊥)))
    (h₁ : ¬ (I.hi = J.lo ∧ (I.hi = ⊤ ∨ I.hi = ⊥))) :
    I - J = I[I.lo - J.hi, I.hi - J.lo] := by
  have hcand : candSub I J = {I.lo - J.hi, I.hi - J.lo} := by simp [candSub, Vsub, h₀, h₁]
  exact hull_eq_pair (candSub_nonempty I J) hcand

end IntervalNumber

end
