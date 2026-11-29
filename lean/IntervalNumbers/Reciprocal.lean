module

public import IntervalNumbers.Monotone

@[expose] public section

/-!
# The reciprocal (paper §4.4, Remark 5.4)

The reciprocal is not inclusion-monotone: the degenerate divisor `I[0, 0]` is assigned the widest
interval. This file shows that this is the only obstruction, with a proof rather than the finite
grid check of the paper.

## Main declarations

* `IntervalNumber.divisor_cases`: the cases of paper Def. 4.4 as a disjunction;
* `IntervalNumber.recip_mono`: the reciprocal is monotone for all divisors other than `I[0, 0]`;
* `IntervalNumber.not_mono_recip`: the counterexample of Remark 5.4;
* `IntervalNumber.div_mono`, `IntervalNumber.not_mono_div`: the same for division.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Inversion reverses the order -/

/-- Inversion reverses the order on the positive extended reals. -/
theorem inv_le_inv_of_pos {a b : EReal} (h : a ≤ b) (ha : 0 < a) : b⁻¹ ≤ a⁻¹ :=
  EReal.inv_strictAntiOn.antitoneOn ha (lt_of_lt_of_le ha h) h

/-- Inversion reverses the order on the negative extended reals. -/
theorem inv_le_inv_of_neg {a b : EReal} (h : a ≤ b) (hb : b < 0) : b⁻¹ ≤ a⁻¹ := by
  rw [← EReal.neg_le_neg_iff, ← EReal.inv_neg a, ← EReal.inv_neg b]
  exact inv_le_inv_of_pos (EReal.neg_le_neg_iff.mpr h) (EReal.neg_pos.mpr hb)

/-! ### The cases of the reciprocal -/

/-- The cases of the reciprocal (paper Def. 4.4), as a disjunction; the point `I[0, 0]` falls
under the case `J.lo = 0`. -/
theorem divisor_cases (J : IntervalNumber) :
    (0 < J.lo ∨ J.hi < 0) ∨ J.lo = 0 ∨ J.hi = 0 ∨ (J.lo < 0 ∧ 0 < J.hi) := by
  rcases lt_trichotomy J.lo 0 with h1 | h1 | h1
  · rcases lt_trichotomy J.hi 0 with h2 | h2 | h2
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact Or.inr (Or.inl h1)
  · exact Or.inl (Or.inl h1)

/-- Case 2 of Def. 4.4 for a positive divisor. -/
theorem recip_eq_of_pos {J : IntervalNumber} (h : 0 < J.lo) :
    recip J = ⟨J.hi⁻¹, J.lo⁻¹, inv_le_inv_of_pos J.lo_le_hi h⟩ := by
  have e : recip J = I[J.hi⁻¹, J.lo⁻¹] := by simp [recip, h.ne', h]
  rw [e]
  exact ofPair_eq (inv_le_inv_of_pos J.lo_le_hi h)

/-- Case 2 of Def. 4.4 for a negative divisor. -/
theorem recip_eq_of_neg {J : IntervalNumber} (h : J.hi < 0) :
    recip J = ⟨J.hi⁻¹, J.lo⁻¹, inv_le_inv_of_neg J.lo_le_hi h⟩ := by
  have e : recip J = I[J.hi⁻¹, J.lo⁻¹] := by simp [recip, h.ne, h]
  rw [e]
  exact ofPair_eq (inv_le_inv_of_neg J.lo_le_hi h)

/-- Case 3 of Def. 4.4. -/
theorem recip_eq_of_lo_zero {J : IntervalNumber} (h : J.lo = 0) (h' : 0 < J.hi) :
    recip J = ⟨J.hi⁻¹, ⊤, (EReal.inv_lt_top J.hi).le⟩ := by
  have e : recip J = I[J.hi⁻¹, ∞] := by simp [recip, h, h'.ne', not_lt_of_gt h']
  rw [e]
  exact ofPair_eq (EReal.inv_lt_top J.hi).le

/-- Case 4 of Def. 4.4. -/
theorem recip_eq_of_hi_zero {J : IntervalNumber} (h : J.hi = 0) (h' : J.lo < 0) :
    recip J = ⟨⊥, J.lo⁻¹, bot_le⟩ := by
  have e : recip J = I[-∞, J.lo⁻¹] := by simp [recip, h, h'.ne, not_lt_of_gt h']
  rw [e]
  exact ofPair_eq bot_le

/-- Case 5 of Def. 4.4. -/
theorem recip_eq_of_straddle {J : IntervalNumber} (h : J.lo < 0) (h' : 0 < J.hi) :
    recip J = ⟨⊥, ⊤, bot_le⟩ := by
  have e : recip J = I[-∞, ∞] := by
    simp [recip, h.ne, h'.ne', not_lt_of_gt h, not_lt_of_gt h']
  rw [e]
  exact ofPair_eq bot_le

/-- Case 1 of Def. 4.4, the convention behind `0 / 0`. -/
theorem recip_eq_point_zero : recip (point 0) = ⟨⊥, ⊤, bot_le⟩ := by
  have e : recip (point 0) = I[-∞, ∞] := by simp [recip]
  rw [e]
  exact ofPair_eq bot_le

theorem not_lt_of_eq_zero {a : EReal} (h : a = 0) : ¬ 0 < a := by
  rw [h]
  exact fun hh => lt_irrefl (0 : EReal) hh

/-! ### The endpoints of the reciprocal -/

/-- The lower endpoint of `1 / J'` does not exceed `(J.hi)⁻¹` when `0 < J.hi ≤ J'.hi`. -/
theorem lo_recip_le_of_pos {J J' : IntervalNumber} (hhi : J.hi ≤ J'.hi) (hpos : 0 < J.hi) :
    (recip J').lo ≤ (J.hi : EReal)⁻¹ := by
  rcases divisor_cases J' with h | h | h | ⟨h1, h2⟩
  · rcases h with h1 | h1
    · rw [recip_eq_of_pos h1]
      exact inv_le_inv_of_pos hhi hpos
    · exact absurd (hpos.trans_le hhi) h1.not_gt
  · rw [recip_eq_of_lo_zero h (hpos.trans_le hhi)]
    exact inv_le_inv_of_pos hhi hpos
  · exact absurd (hpos.trans_le hhi) (not_lt_of_eq_zero h)
  · rw [recip_eq_of_straddle h1 h2]
    exact bot_le

/-- The lower endpoint of `1 / J'` does not exceed `(J.hi)⁻¹` when `J'.lo ≤ J.lo ≤ J.hi < 0`. -/
theorem lo_recip_le_of_neg {J J' : IntervalNumber} (hlo : J'.lo ≤ J.lo) (hhi : J.hi ≤ J'.hi)
    (hneg : J.hi < 0) : (recip J').lo ≤ (J.hi : EReal)⁻¹ := by
  have hJ'lo : J'.lo < 0 := (hlo.trans J.lo_le_hi).trans_lt hneg
  rcases divisor_cases J' with h | h | h | ⟨h1, h2⟩
  · rcases h with h1 | h1
    · exact absurd h1 hJ'lo.not_gt
    · rw [recip_eq_of_neg h1]
      exact inv_le_inv_of_neg hhi h1
  · exact absurd h hJ'lo.ne
  · rw [recip_eq_of_hi_zero h hJ'lo]
    exact bot_le
  · rw [recip_eq_of_straddle h1 h2]
    exact bot_le

/-- A divisor containing a negative number and a nonnegative one has a reciprocal with lower
endpoint `-∞`. -/
theorem lo_recip_eq_bot {J' : IntervalNumber} (h1 : J'.lo < 0) (h2 : 0 ≤ J'.hi) :
    (recip J').lo = ⊥ := by
  rcases divisor_cases J' with h | h | h | ⟨h3, h4⟩
  · rcases h with h | h
    · exact absurd h h1.not_gt
    · exact absurd h2 h.not_ge
  · exact absurd h h1.ne
  · rw [recip_eq_of_hi_zero h h1]
  · rw [recip_eq_of_straddle h3 h4]

/-- `(J.lo)⁻¹` does not exceed the upper endpoint of `1 / J'` when `0 < J.lo ≤ J.hi ≤ J'.hi`. -/
theorem inv_le_hi_recip_of_pos {J J' : IntervalNumber} (hlo : J'.lo ≤ J.lo) (hhi : J.hi ≤ J'.hi)
    (hpos : 0 < J.lo) : (J.lo : EReal)⁻¹ ≤ (recip J').hi := by
  have hJ'hi : 0 < J'.hi := (hpos.trans_le J.lo_le_hi).trans_le hhi
  rcases divisor_cases J' with h | h | h | ⟨h1, h2⟩
  · rcases h with h1 | h1
    · rw [recip_eq_of_pos h1]
      exact inv_le_inv_of_pos hlo h1
    · exact absurd hJ'hi h1.not_gt
  · rw [recip_eq_of_lo_zero h hJ'hi]
    exact le_top
  · exact absurd hJ'hi (not_lt_of_eq_zero h)
  · rw [recip_eq_of_straddle h1 h2]
    exact le_top

/-- `(J.lo)⁻¹` does not exceed the upper endpoint of `1 / J'` when `J'.lo ≤ J.lo < 0`. -/
theorem inv_le_hi_recip_of_neg {J J' : IntervalNumber} (hlo : J'.lo ≤ J.lo) (hneg : J.lo < 0) :
    (J.lo : EReal)⁻¹ ≤ (recip J').hi := by
  have hJ'lo : J'.lo < 0 := hlo.trans_lt hneg
  rcases divisor_cases J' with h | h | h | ⟨h1, h2⟩
  · rcases h with h1 | h1
    · exact absurd h1 hJ'lo.not_gt
    · rw [recip_eq_of_neg h1]
      exact inv_le_inv_of_neg hlo hneg
  · exact absurd h hJ'lo.ne
  · rw [recip_eq_of_hi_zero h hJ'lo]
    exact inv_le_inv_of_neg hlo hneg
  · rw [recip_eq_of_straddle h1 h2]
    exact le_top

/-- A divisor containing a nonpositive number and a positive one has a reciprocal with upper
endpoint `∞`. -/
theorem hi_recip_eq_top {J' : IntervalNumber} (h1 : J'.lo ≤ 0) (h2 : 0 < J'.hi) :
    (recip J').hi = ⊤ := by
  rcases divisor_cases J' with h | h | h | ⟨h3, h4⟩
  · rcases h with h | h
    · exact absurd h h1.not_gt
    · exact absurd h2 h.not_gt
  · rw [recip_eq_of_lo_zero h h2]
  · exact absurd h2 (not_lt_of_eq_zero h)
  · rw [recip_eq_of_straddle h3 h4]

/-! ### Remark 5.4 -/

/-- **Remark 5.4, the positive part**: for divisors other than the degenerate `I[0, 0]`, the
reciprocal is inclusion-monotone. -/
theorem recip_mono {J J' : IntervalNumber} (h : J ≤ J') (h0 : ¬ (J.lo = 0 ∧ J.hi = 0)) :
    recip J ≤ recip J' := by
  obtain ⟨h0', h1'⟩ := le_iff.mp h
  rw [le_iff]
  constructor
  · rcases divisor_cases J with h | h | h | ⟨h1, h2⟩
    · rcases h with h1 | h1
      · rw [recip_eq_of_pos h1]
        exact lo_recip_le_of_pos h1' (h1.trans_le J.lo_le_hi)
      · rw [recip_eq_of_neg h1]
        exact lo_recip_le_of_neg h0' h1' h1
    · have hhi : 0 < J.hi := lt_of_not_ge (fun hge => h0 ⟨h, le_antisymm hge (h ▸ J.lo_le_hi)⟩)
      rw [recip_eq_of_lo_zero h hhi]
      exact lo_recip_le_of_pos h1' hhi
    · have hlo : J.lo < 0 := lt_of_not_ge (fun hge => h0 ⟨le_antisymm (h ▸ J.lo_le_hi) hge, h⟩)
      rw [recip_eq_of_hi_zero h hlo]
      exact le_of_eq (lo_recip_eq_bot (h0'.trans_lt hlo) (h ▸ h1'))
    · rw [recip_eq_of_straddle h1 h2]
      exact le_of_eq (lo_recip_eq_bot (h0'.trans_lt h1) (h2.trans_le h1').le)
  · rcases divisor_cases J with h | h | h | ⟨h1, h2⟩
    · rcases h with h1 | h1
      · rw [recip_eq_of_pos h1]
        exact inv_le_hi_recip_of_pos h0' h1' h1
      · rw [recip_eq_of_neg h1]
        exact inv_le_hi_recip_of_neg h0' (J.lo_le_hi.trans_lt h1)
    · have hhi : 0 < J.hi := lt_of_not_ge (fun hge => h0 ⟨h, le_antisymm hge (h ▸ J.lo_le_hi)⟩)
      rw [recip_eq_of_lo_zero h hhi]
      exact le_of_eq (hi_recip_eq_top (h ▸ h0') (hhi.trans_le h1')).symm
    · have hlo : J.lo < 0 := lt_of_not_ge (fun hge => h0 ⟨le_antisymm (h ▸ J.lo_le_hi) hge, h⟩)
      rw [recip_eq_of_hi_zero h hlo]
      exact inv_le_hi_recip_of_neg h0' hlo
    · rw [recip_eq_of_straddle h1 h2]
      exact le_of_eq (hi_recip_eq_top (h0'.trans h1.le) (h2.trans_le h1')).symm

theorem pair_zero_eq_point_zero : I[0, 0] = point 0 := IntervalNumber.ext (by simp) (by simp)

theorem pair_zero_two_hi : (I[0, 2]).hi = (2 : EReal) := by simp

theorem two_ne_top : (2 : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top 2

/-- **Remark 5.4**: `I[0, 0] ⊆ I[0, 2]`, yet `1 / I[0, 0] = I[-∞, ∞]` is not contained in
`1 / I[0, 2] = I[1/2, ∞]`. -/
theorem not_mono_recip : I[0, 0] ≤ I[0, 2] ∧ ¬ recip I[0, 0] ≤ recip I[0, 2] := by
  have hsub : I[0, 0] ≤ I[0, 2] := by
    rw [le_iff]
    simp
  refine ⟨hsub, ?_⟩
  intro h
  have h1 := (le_iff.mp h).1
  have h2 : (I[0, 2]).lo = 0 := by simp
  have h3 : 0 < (I[0, 2]).hi := by simp
  rw [pair_zero_eq_point_zero, recip_eq_point_zero, recip_eq_of_lo_zero h2 h3, pair_zero_two_hi]
    at h1
  have hpos : (0 : EReal) < 2 := by exact_mod_cast (by norm_num : (0 : ℝ) < 2)
  have hinv : (0 : EReal) < (2 : EReal)⁻¹ := EReal.inv_pos_of_pos_ne_top hpos two_ne_top
  exact absurd (lt_trans hinv (h1.trans_lt EReal.bot_lt_zero)) (lt_irrefl 0)

/-- Only the point `I[-∞, -∞]` lies below it. -/
theorem le_pair_neg_top_iff {J : IntervalNumber} : J ≤ I[-∞, -∞] ↔ J = I[-∞, -∞] := by
  constructor
  · intro h
    obtain ⟨-, h2⟩ := le_iff.mp h
    have hhi : (I[-∞, -∞] : IntervalNumber).hi = ⊥ := by simp
    rw [hhi] at h2
    exact eq_pair_neg_top_iff.mpr ⟨le_bot_iff.mp (J.lo_le_hi.trans h2), le_bot_iff.mp h2⟩
  · intro h
    rw [h, le_iff]
    exact ⟨le_rfl, le_rfl⟩

/-- **Remark 5.4 for division**: `I[0, 0] ⊆ I[0, 2]`, yet `1 / I[0, 0]` is not contained in
`1 / I[0, 2]`. -/
theorem not_mono_div : ¬ (point 1 / I[0, 0] ≤ point 1 / I[0, 2]) := by
  have hne : ¬ (I[0, 2] : IntervalNumber) = I[-∞, -∞] := by
    intro h
    have h2 := congrArg (fun K : IntervalNumber => K.lo) h
    simp at h2
  have hne0 : ¬ (I[0, 0] : IntervalNumber) = I[-∞, -∞] := by
    intro h
    have h2 := congrArg (fun K : IntervalNumber => K.lo) h
    simp at h2
  rw [div_eq_of_ne hne0, div_eq_of_ne hne]
  simp only [one_mul]
  exact fun h => not_mono_recip.2 h

/-- **Remark 5.4 for division**, first part: away from the degenerate divisor `I[0, 0]`, division
by a divisor other than the point `I[-∞, -∞]` is monotone. The point `I[-∞, -∞]` is treated in
`IntervalNumber.div_mono` (`Algebra.lean`), which needs negation. -/
theorem div_mono_of_ne {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J')
    (h0 : ¬ (J.lo = 0 ∧ J.hi = 0)) (hne : ¬ J = I[-∞, -∞]) : I / J ≤ I' / J' := by
  rw [div_eq_of_ne hne, div_eq_of_ne (fun h' => hne (le_pair_neg_top_iff.mp (h' ▸ hJ)))]
  exact mul_mono hI (recip_mono hJ h0)

end IntervalNumber

end
