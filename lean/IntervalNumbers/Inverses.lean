module

public import IntervalNumbers.Algebra

@[expose] public section

/-!
# Invertible elements (paper §5.4, Proposition 5.14)

Neither `(ℐ, ·)` nor `(ℐ, +)` is a group. This file determines the elements that do have an
inverse: for the product, the point intervals of the nonzero reals; for the sum, the point
intervals of the reals. No interval number of positive width and no infinite point has an inverse
for either operation.

## Main declarations

* `IntervalNumber.mul_eq_point_one_iff`: `I · J = I[1, 1]` exactly when `I = I[r, r]` and
  `J = I[r⁻¹, r⁻¹]` for a real `r ≠ 0`;
* `IntervalNumber.add_eq_point_zero_iff`: `I + J = I[0, 0]` exactly when `I = I[r, r]` and
  `J = I[-r, -r]` for a real `r`.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Products equal to `1` and sums equal to `0` in the extended real line -/

/-- A product of two extended reals is `1` only if both factors are real. -/
theorem exists_real_of_mul_eq_one {a b : EReal} (h : a * b = 1) :
    ∃ r s : ℝ, a = (r : EReal) ∧ b = (s : EReal) ∧ r * s = 1 := by
  induction a using EReal.rec
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [EReal.bot_mul_of_neg hb] at h
      exact absurd h.symm one_ne_top
    · rw [mul_zero] at h
      exact absurd h zero_ne_one
    · rw [EReal.bot_mul_of_pos hb] at h
      exact absurd h.symm one_ne_bot
  · rename_i r
    induction b using EReal.rec
    · rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [EReal.coe_mul_bot_of_neg hr] at h
        exact absurd h.symm one_ne_top
      · rw [EReal.coe_zero, zero_mul] at h
        exact absurd h zero_ne_one
      · rw [EReal.coe_mul_bot_of_pos hr] at h
        exact absurd h.symm one_ne_bot
    · rename_i s
      refine ⟨r, s, rfl, rfl, ?_⟩
      rw [← EReal.coe_mul, ← EReal.coe_one] at h
      exact EReal.coe_eq_coe_iff.mp h
    · rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [EReal.coe_mul_top_of_neg hr] at h
        exact absurd h.symm one_ne_bot
      · rw [EReal.coe_zero, zero_mul] at h
        exact absurd h zero_ne_one
      · rw [EReal.coe_mul_top_of_pos hr] at h
        exact absurd h.symm one_ne_top
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [EReal.top_mul_of_neg hb] at h
      exact absurd h.symm one_ne_bot
    · rw [mul_zero] at h
      exact absurd h zero_ne_one
    · rw [EReal.top_mul_of_pos hb] at h
      exact absurd h.symm one_ne_top

/-- A sum of two extended reals is `0` only if both summands are real. The sum is the total sum of
`EReal`, which is `-∞` at the indeterminate pairs. -/
theorem exists_real_of_add_eq_zero {a b : EReal} (h : a + b = 0) :
    ∃ r s : ℝ, a = (r : EReal) ∧ b = (s : EReal) ∧ r + s = 0 := by
  induction a using EReal.rec
  · rw [EReal.bot_add] at h
    exact absurd h EReal.bot_ne_zero
  · rename_i r
    induction b using EReal.rec
    · rw [EReal.add_bot] at h
      exact absurd h EReal.bot_ne_zero
    · rename_i s
      refine ⟨r, s, rfl, rfl, ?_⟩
      rw [← EReal.coe_add, ← EReal.coe_zero] at h
      exact EReal.coe_eq_coe_iff.mp h
    · rw [EReal.coe_add_top] at h
      exact absurd h EReal.top_ne_zero
  · induction b using EReal.rec
    · rw [EReal.add_bot] at h
      exact absurd h EReal.bot_ne_zero
    · rw [EReal.top_add_coe] at h
      exact absurd h EReal.top_ne_zero
    · rw [EReal.top_add_top] at h
      exact absurd h EReal.top_ne_zero

/-! ### Proposition 5.14: the invertible elements -/

/-- **Proposition 5.14 (multiplication)**: a product of interval numbers is the identity `I[1, 1]`
exactly when the factors are the point intervals of a nonzero real and of its reciprocal. So the
interval numbers with a multiplicative inverse are the point intervals of the nonzero reals. -/
theorem mul_eq_point_one_iff (I J : IntervalNumber) :
    I * J = point 1 ↔
      ∃ r : ℝ, r ≠ 0 ∧ I = point (r : EReal) ∧ J = point ((r⁻¹ : ℝ) : EReal) := by
  constructor
  · intro h
    -- the hull of the candidate set is a point, so every candidate is that point
    have hall : ∀ c ∈ cand I J, c = 1 := by
      intro c hc
      have h1 : (I * J).lo ≤ c := Finset.inf_le hc
      have h2 : c ≤ (I * J).hi := Finset.le_sup (f := id) hc
      rw [h] at h1 h2
      exact le_antisymm h2 h1
    have h00 : I.lo * J.lo = 1 :=
      hall _ (mem_cand_of_mem_V (Or.inl rfl) (Or.inl rfl) (mul_mem_V _ _))
    have h10 : I.hi * J.lo = 1 :=
      hall _ (mem_cand_of_mem_V (Or.inr rfl) (Or.inl rfl) (mul_mem_V _ _))
    have h01 : I.lo * J.hi = 1 :=
      hall _ (mem_cand_of_mem_V (Or.inl rfl) (Or.inr rfl) (mul_mem_V _ _))
    obtain ⟨r, s, hr, hs, hrs⟩ := exists_real_of_mul_eq_one h00
    obtain ⟨r', s', hr', hs', hrs'⟩ := exists_real_of_mul_eq_one h10
    obtain ⟨r'', s'', hr'', hs'', hrs''⟩ := exists_real_of_mul_eq_one h01
    have hss' : s = s' := EReal.coe_eq_coe_iff.mp (hs.symm.trans hs')
    have hrr'' : r = r'' := EReal.coe_eq_coe_iff.mp (hr.symm.trans hr'')
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hrs
      exact zero_ne_one hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hrs
      exact zero_ne_one hrs
    have hrr' : r = r' := by
      rw [← hss'] at hrs'
      exact mul_right_cancel₀ hs0 (hrs.trans hrs'.symm)
    have hss'' : s = s'' := by
      rw [← hrr''] at hrs''
      exact mul_left_cancel₀ hr0 (hrs.trans hrs''.symm)
    have hsinv : s = r⁻¹ := by
      apply mul_left_cancel₀ hr0
      rw [hrs, mul_inv_cancel₀ hr0]
    refine ⟨r, hr0, IntervalNumber.ext hr ?_, IntervalNumber.ext ?_ ?_⟩
    · rw [hr', ← hrr']
      rfl
    · rw [hs, hsinv]
      rfl
    · rw [hs'', ← hss'', hsinv]
      rfl
  · rintro ⟨r, hr0, rfl, rfl⟩
    have hdef : MulDefined ((r : ℝ) : EReal) ((r⁻¹ : ℝ) : EReal) :=
      ⟨fun h => h.2.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        fun h => h.2.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)⟩
    rw [point_mul_point_of_defined hdef, ← EReal.coe_mul, mul_inv_cancel₀ hr0, EReal.coe_one]

/-- **Proposition 5.14 (addition)**: a sum of interval numbers is the neutral element `I[0, 0]`
exactly when the summands are the point intervals of a real and of its negative. So the interval
numbers with an additive inverse are the point intervals of the reals; in particular `-I` is an
additive inverse of `I` only for these. -/
theorem add_eq_point_zero_iff (I J : IntervalNumber) :
    I + J = point 0 ↔ ∃ r : ℝ, I = point (r : EReal) ∧ J = point ((-r : ℝ) : EReal) := by
  constructor
  · intro h
    rw [add_closed] at h
    have hlo : I.lo + J.lo = 0 := congrArg lo h
    have hhi : addHi I.hi J.hi = 0 := congrArg hi h
    have hhi' : I.hi + J.hi = 0 := by
      by_cases hind : AddIndet I.hi J.hi
      · rw [addHi_of_indet hind] at hhi
        exact absurd hhi EReal.top_ne_zero
      · rwa [addHi_of_not_indet hind] at hhi
    obtain ⟨r, s, hr, hs, hrs⟩ := exists_real_of_add_eq_zero hlo
    obtain ⟨r', s', hr', hs', hrs'⟩ := exists_real_of_add_eq_zero hhi'
    have h1 : r ≤ r' := by
      have hle := I.lo_le_hi
      rw [hr, hr'] at hle
      exact EReal.coe_le_coe_iff.mp hle
    have h2 : s ≤ s' := by
      have hle := J.lo_le_hi
      rw [hs, hs'] at hle
      exact EReal.coe_le_coe_iff.mp hle
    have hrr : r' = r := by linarith
    have hss : s' = s := by linarith
    have hsr : s = -r := by linarith
    refine ⟨r, IntervalNumber.ext hr ?_, IntervalNumber.ext ?_ ?_⟩
    · rw [hr', hrr]
      rfl
    · rw [hs, hsr]
      rfl
    · rw [hs', hss, hsr]
      rfl
  · rintro ⟨r, rfl, rfl⟩
    have hdef : AddDefined ((r : ℝ) : EReal) ((-r : ℝ) : EReal) :=
      ⟨fun h => EReal.coe_ne_top _ h.1, fun h => EReal.coe_ne_bot _ h.1⟩
    rw [point_add_point_of_defined hdef, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

end IntervalNumber

end
