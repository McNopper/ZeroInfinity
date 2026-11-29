module

public import IntervalNumbers.ClassicalForms
public import IntervalNumbers.Reciprocal

@[expose] public section

/-!
# The interval hull and the embedding of the extended reals (paper §3.1, §5.1)

## Main declarations

* `IntervalNumber.hullSet_isSome`, `IntervalNumber.hullSet_eq_none_iff`: **Proposition 3.1**, the
  interval hull of a set of extended reals is well defined exactly for nonempty sets;
* `IntervalNumber.MulDefined`, `IntervalNumber.AddDefined`, `IntervalNumber.SubDefined`: the
  "defined in the extended real line" relations of paper §3.1;
* `IntervalNumber.point_inj` and the `point_*_point_*` theorems: **Proposition 5.2**, the map
  `r ↦ I[r, r]` is injective, agrees with the arithmetic of the extended real line where that is
  defined, and yields the foundation intervals at the indeterminate forms.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Proposition 3.1: the interval hull is well defined -/

/-- **Proposition 3.1**: every nonempty set of extended reals has an interval hull, an interval
number; equivalently, `inf S` and `sup S` are extended reals with `inf S ≤ sup S`. -/
theorem hullSet_isSome {S : Set EReal} (h : S.Nonempty) :
    ∃ I : IntervalNumber, hullSet S = some I := by
  rw [hullSet, dite_eq_left h]
  exact ⟨_, rfl⟩

/-- Conversely, only nonempty sets have an interval hull. -/
theorem hullSet_eq_none_iff (S : Set EReal) : hullSet S = none ↔ S = ∅ := by
  classical
  rw [hullSet]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- The hull is the least interval containing the set: its lower endpoint is the infimum. -/
theorem hullSet_lo {S : Set EReal} {I : IntervalNumber} (h : hullSet S = some I) (hS : S.Nonempty) :
    I.lo = sInf S := by
  rw [hullSet, dite_eq_left hS] at h
  exact congrArg lo (Option.some.inj h).symm

/-- The upper endpoint of the hull is the supremum. -/
theorem hullSet_hi {S : Set EReal} {I : IntervalNumber} (h : hullSet S = some I) (hS : S.Nonempty) :
    I.hi = sSup S := by
  rw [hullSet, dite_eq_left hS] at h
  exact congrArg hi (Option.some.inj h).symm

/-! ### "Defined in the extended real line" -/

/-- The product of two extended reals is defined unless it is one of the indeterminate pairs of
paper §3.1. -/
def MulDefined (a b : EReal) : Prop := ¬ (a = 0 ∧ (b = ⊤ ∨ b = ⊥)) ∧ ¬ (b = 0 ∧ (a = ⊤ ∨ a = ⊥))

/-- The sum of two extended reals is defined unless it is `∞ + (-∞)` or `(-∞) + ∞`. -/
def AddDefined (a b : EReal) : Prop := ¬ (a = ⊤ ∧ b = ⊥) ∧ ¬ (a = ⊥ ∧ b = ⊤)

/-- The difference of two extended reals is defined unless it is `∞ - ∞` or `(-∞) - (-∞)`. -/
def SubDefined (a b : EReal) : Prop := ¬ (a = b ∧ (a = ⊤ ∨ a = ⊥))

theorem not_MulDefined_iff {a b : EReal} : ¬ MulDefined a b ↔
    (a = 0 ∧ (b = ⊤ ∨ b = ⊥)) ∨ (b = 0 ∧ (a = ⊤ ∨ a = ⊥)) := by
  unfold MulDefined
  constructor
  · intro h
    by_cases h1 : a = 0 ∧ (b = ⊤ ∨ b = ⊥)
    · exact Or.inl h1
    · exact Or.inr (Classical.byContradiction fun h2 => h ⟨h1, h2⟩)
  · rintro (h1 | h1) h
    · exact h.1 h1
    · exact h.2 h1

/-! ### Proposition 5.2: the embedding of the extended reals -/

/-- The embedding `r ↦ I[r, r]` is injective. -/
theorem point_inj {r s : EReal} (h : point r = point s) : r = s := by
  have := congrArg lo h
  simpa using this

theorem point_inj_iff {r s : EReal} : point r = point s ↔ r = s :=
  ⟨point_inj, fun h => h ▸ rfl⟩

/-- **Rule I**, with the factors exchanged. -/
theorem top_mul_zero : point ∞ * point 0 = I[0, ∞] := by simp [mul_def, cand, V, ofPair]

/-- **Rule II**, with the factors exchanged. -/
theorem neg_top_mul_zero : point (-∞) * point 0 = I[-∞, 0] := by simp [mul_def, cand, V, ofPair]

/-- **Proposition 5.2 (multiplication)**: where the product is defined, point intervals multiply
like their elements. -/
theorem point_mul_point_of_defined {r s : EReal} (h : MulDefined r s) :
    point r * point s = point (r * s) := by
  simp [mul_def, cand, V, point, h.1, h.2]

/-- **Proposition 5.2 (multiplication)**: at an indeterminate product, the point intervals yield
the foundation interval `Ω = I[0, ∞]` or `-Ω = I[-∞, 0]`. -/
theorem point_mul_point_of_indet {r s : EReal} (h : ¬ MulDefined r s) :
    point r * point s = if r = 0 ∧ s = ⊤ ∨ s = 0 ∧ r = ⊤ then I[0, ∞] else I[-∞, 0] := by
  rw [not_MulDefined_iff] at h
  rcases h with ⟨rfl, hs | hs⟩ | ⟨rfl, hr | hr⟩
  · subst hs
    simp [mul_def, cand, V, ofPair]
  · subst hs
    simp [mul_def, cand, V, ofPair]
  · subst hr
    simp [mul_def, cand, V, ofPair]
  · subst hr
    simp [mul_def, cand, V, ofPair]

/-- `∞ + (-∞)`. -/
theorem top_add_neg_top : point ∞ + point (-∞) = I[-∞, ∞] := by
  simp [add_def, candAdd, Vadd, ofPair]

/-- `(-∞) + ∞`. -/
theorem neg_top_add_top : point (-∞) + point ∞ = I[-∞, ∞] := by
  simp [add_def, candAdd, Vadd, ofPair]

/-- **Proposition 5.2 (addition)**: where the sum is defined, point intervals add like their
elements. -/
theorem point_add_point_of_defined {r s : EReal} (h : AddDefined r s) :
    point r + point s = point (r + s) := by
  simp [add_def, candAdd, Vadd, point, h.1, h.2]

/-- **Proposition 5.2 (addition)**: at an indeterminate sum, the point intervals yield the full
range `Ω̃ = I[-∞, ∞]`. -/
theorem point_add_point_of_indet {r s : EReal} (h : ¬ AddDefined r s) :
    point r + point s = I[-∞, ∞] := by
  rcases not_and_or.mp h with h | h
  · obtain ⟨rfl, rfl⟩ := not_not.mp h
    exact top_add_neg_top
  · obtain ⟨rfl, rfl⟩ := not_not.mp h
    exact neg_top_add_top

/-- `(-∞) - (-∞)`. -/
theorem neg_top_sub_neg_top : point (-∞) - point (-∞) = I[-∞, ∞] := by
  simp [sub_def, candSub, Vsub, ofPair]

/-- **Proposition 5.2 (subtraction)**: where the difference is defined, point intervals subtract
like their elements. -/
theorem point_sub_point_of_defined {r s : EReal} (h : SubDefined r s) :
    point r - point s = point (r - s) := by
  have h' : ¬ (r = s ∧ (r = ⊤ ∨ r = ⊥)) := h
  simp [sub_def, candSub, Vsub, point, h']

/-- **Proposition 5.2 (subtraction)**: at an indeterminate difference, the point intervals yield
the full range `Ω̃ = I[-∞, ∞]`. -/
theorem point_sub_point_of_indet {r s : EReal} (h : ¬ SubDefined r s) :
    point r - point s = I[-∞, ∞] := by
  obtain ⟨rfl, rfl | rfl⟩ := not_not.mp h
  · exact top_sub_top
  · exact neg_top_sub_neg_top

end IntervalNumber

end
