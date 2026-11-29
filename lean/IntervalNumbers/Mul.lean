module

public import IntervalNumbers.Basic

@[expose] public section

/-!
# Multiplication of interval numbers (paper §4.1, §5.1)

The product of two interval numbers is the interval hull of the candidate set `𝒞(I, J)`, the union
of the value map `𝒱` over the four endpoint pairs (paper Def. 4.1). This file defines both and
proves **Theorem 5.1**: multiplication is closed and `I[1, 1]` is its unique two-sided identity.

## Main declarations

* `IntervalNumber.V`: the value map `𝒱`;
* `IntervalNumber.cand`: the candidate set `𝒞(I, J)`;
* `IntervalNumber.mul`: the product `I · J`, installed as `*`;
* `IntervalNumber.cand_nonempty`, `IntervalNumber.one_mul`, `IntervalNumber.mul_one` and
  `IntervalNumber.eq_point_one_of_one_mul`: Theorem 5.1.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- The **value map** `𝒱` of multiplication (paper Def. 4.1).

Where `a · b` is defined in the extended real line, `V a b` is the singleton `{a · b}`. At the
indeterminate pairs it returns the endpoints of the foundation interval instead: `{0, ∞}` when
`{a, b} = {0, ∞}` (Rule I) and `{-∞, 0}` when `{a, b} = {0, -∞}` (Rule II).

The product `a * b` of `EReal` in Mathlib equals `0` precisely at these indeterminate pairs, so the
rule only has to add the infinite factor to the singleton. -/
def V (a b : EReal) : Finset EReal :=
  {a * b} ∪ if a = 0 ∧ (b = ⊤ ∨ b = ⊥) then {b}
    else if b = 0 ∧ (a = ⊤ ∨ a = ⊥) then {a} else ∅

theorem V_nonempty (a b : EReal) : (V a b).Nonempty :=
  (Finset.singleton_nonempty (a * b)).mono Finset.subset_union_left

/-- The candidate set `𝒞(I, J) = ⋃ᵢⱼ 𝒱(xᵢ, yⱼ)` of the four endpoint products (paper Def. 4.1). -/
def cand (I J : IntervalNumber) : Finset EReal :=
  V I.lo J.lo ∪ V I.lo J.hi ∪ V I.hi J.lo ∪ V I.hi J.hi

/-- **Theorem 5.1 (closure)**: the candidate set of two interval numbers is never empty. -/
theorem cand_nonempty (I J : IntervalNumber) : (cand I J).Nonempty := by
  refine Finset.Nonempty.mono ?_ (V_nonempty I.lo J.lo)
  intro x hx
  simp [cand, hx]

/-- The product of two interval numbers, `I · J := Hull(𝒞(I, J))` (paper Def. 4.1). -/
def mul (I J : IntervalNumber) : IntervalNumber := hull (cand_nonempty I J)

instance : Mul IntervalNumber := ⟨mul⟩

@[simp] theorem mul_lo (I J : IntervalNumber) : (I * J).lo = (cand I J).inf id := rfl

@[simp] theorem mul_hi (I J : IntervalNumber) : (I * J).hi = (cand I J).sup id := rfl

/-- Unfolding lemma for the product: the hull of the candidate set, as an endpoint pair. -/
theorem mul_def (I J : IntervalNumber) :
    I * J = ⟨(cand I J).inf id, (cand I J).sup id, (hull (cand_nonempty I J)).lo_le_hi⟩ := rfl

/-! ### Theorem 5.1: a unital magma -/

/-- Multiplying by the point `1` returns the singleton of the other factor. -/
theorem V_one_left (x : EReal) : V 1 x = {x} := by
  by_cases hx : x = 0 <;> simp [V, hx, one_ne_top, one_ne_bot]

/-- Multiplying the point `1` by another factor returns the singleton of that factor. -/
theorem V_one_right (x : EReal) : V x 1 = {x} := by
  by_cases hx : x = 0 <;> simp [V, hx, one_ne_top, one_ne_bot]

/-- If the candidate set of `I · J` contains both endpoints of `K` and no point outside `K`, the
product is `K` itself. -/
theorem mul_eq_of_cand {I J K : IntervalNumber} (hlo : K.lo ∈ cand I J)
    (hhi : K.hi ∈ cand I J) (hsub : ∀ c ∈ cand I J, K.lo ≤ c ∧ c ≤ K.hi) : I * J = K :=
  hull_eq (cand_nonempty I J) K.lo_le_hi hlo hhi (fun c hc => (hsub c hc).1)
    (fun c hc => (hsub c hc).2)

/-- **Theorem 5.1 (identity, left)**: `I[1, 1] · I = I`. -/
theorem one_mul (I : IntervalNumber) : point 1 * I = I := by
  refine mul_eq_of_cand (I := point 1) (J := I) (K := I) (by simp [cand, V_one_left])
    (by simp [cand, V_one_left]) ?_
  intro c hc
  simp [cand, V_one_left] at hc
  rcases hc with rfl | rfl <;> simp [I.lo_le_hi]

/-- **Theorem 5.1 (identity, right)**: `I · I[1, 1] = I`. -/
theorem mul_one (I : IntervalNumber) : I * point 1 = I := by
  refine mul_eq_of_cand (I := I) (J := point 1) (K := I) (by simp [cand, V_one_right])
    (by simp [cand, V_one_right]) ?_
  intro c hc
  simp [cand, V_one_right] at hc
  rcases hc with rfl | rfl <;> simp [I.lo_le_hi]

/-- **Theorem 5.1 (uniqueness of the identity)**: a left identity equals `I[1, 1]`. -/
theorem eq_point_one_of_one_mul {E : IntervalNumber} (hE : ∀ I, E * I = I) : E = point 1 :=
  calc
    E = E * point 1 := (mul_one E).symm
    _ = point 1 := hE _

end IntervalNumber

end
