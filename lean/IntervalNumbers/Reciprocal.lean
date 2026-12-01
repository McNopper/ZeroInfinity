module

public import IntervalNumbers.Monotone

@[expose] public section

/-!
# The reciprocal (paper §4.4, Remark 5.4)

The reciprocal is not inclusion-monotone: the degenerate divisor `I[0, 0]` is assigned the widest
interval. This file shows that this is the only obstruction, with a proof; an earlier version of
the paper supported it by a finite grid check, and the paper now gives the argument too.

## Main declarations

* `IntervalNumber.divisor_cases`: the cases of paper Def. 4.4 as a disjunction;
* `IntervalNumber.recip_mono`: the reciprocal is monotone for all divisors other than `I[0, 0]`;
* `IntervalNumber.not_mono_recip`: the counterexample of Remark 5.4;
* `IntervalNumber.div_mono`, `IntervalNumber.not_mono_div`: the same for division;
* `IntervalNumber.recip_recip`, `IntervalNumber.le_div_mul`: the reciprocal is an involution on
  the divisors that avoid `0` and are not infinite points, and `I ≤ (I ÷ J) · J` for them.

The last two are stated in paper §4.5, in the paragraph on the reciprocal as an inverse. The
conformance tests of the C++ implementation check them, and they are proved here so that those
tests assert proved properties.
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

/-! ### The reciprocal as an inverse -/

/-- A divisor that avoids `0` lies strictly on one side of it. -/
theorem pos_or_neg_of_notMem_zero {J : IntervalNumber} (h0 : (0 : EReal) ∉ J.toSet) :
    0 < J.lo ∨ J.hi < 0 := by
  rcases lt_trichotomy J.lo 0 with h | h | h
  · exact Or.inr (lt_of_not_ge fun hg => h0 (Set.mem_Icc.mpr ⟨h.le, hg⟩))
  · exact absurd (Set.mem_Icc.mpr ⟨h.le, h.symm.le.trans J.lo_le_hi⟩) h0
  · exact Or.inl h

/-- An interval number other than the point `+∞` has a lower endpoint other than `+∞`. -/
theorem lo_ne_top_of_ne {J : IntervalNumber} (h : J ≠ point ∞) : J.lo ≠ ⊤ := by
  intro hlo
  apply h
  have hhi : J.hi = ⊤ := top_unique (by rw [← hlo]; exact J.lo_le_hi)
  exact IntervalNumber.ext (by rw [hlo]; simp [point]) (by rw [hhi]; simp [point])

/-- An interval number other than the point `-∞` has an upper endpoint other than `-∞`. -/
theorem hi_ne_bot_of_ne {J : IntervalNumber} (h : J ≠ point ⊥) : J.hi ≠ ⊥ := by
  intro hhi
  apply h
  have hlo : J.lo = ⊥ := bot_unique (by rw [← hhi]; exact J.lo_le_hi)
  exact IntervalNumber.ext (by rw [hlo]; simp [point]) (by rw [hhi]; simp [point])

theorem inv_mul_self {y : EReal} (hb : y ≠ ⊥) (ht : y ≠ ⊤) (h0 : y ≠ 0) : y⁻¹ * y = 1 := by
  have h := EReal.div_mul_cancel (a := (1 : EReal)) hb ht h0
  rwa [EReal.div_eq_inv_mul, _root_.mul_one] at h

/-- **The reciprocal is an involution** on the divisors that avoid `0` and are not infinite points.
The two infinite points are excluded because `1 / I[∞, ∞]` is the zero of Rule I and
`1 / I[-∞, -∞]` the zero of Rule II, whose reciprocal is the full range (paper §4.5, the paragraph
on the reciprocal as an inverse; the conformance tests of the implementation check it). -/
theorem recip_recip {J : IntervalNumber} (h0 : (0 : EReal) ∉ J.toSet) (ht : J ≠ point ∞)
    (hb : J ≠ point ⊥) : recip (recip J) = J := by
  have hlot : J.lo ≠ ⊤ := lo_ne_top_of_ne ht
  have hhib : J.hi ≠ ⊥ := hi_ne_bot_of_ne hb
  rcases pos_or_neg_of_notMem_zero h0 with hpos | hneg
  · -- a positive divisor: `1 / J = [1 / J.hi, 1 / J.lo]`
    have hK : recip J = ⟨J.hi⁻¹, J.lo⁻¹, inv_le_inv_of_pos J.lo_le_hi hpos⟩ := recip_eq_of_pos hpos
    have hloK : (recip J).lo = J.hi⁻¹ := by rw [hK]
    have hhiK : (recip J).hi = J.lo⁻¹ := by rw [hK]
    have hhipos : 0 < J.hi := hpos.trans_le J.lo_le_hi
    have hlob : J.lo ≠ ⊥ := fun hc => by rw [hc] at hpos; exact absurd hpos (by simp)
    have hcanc : (J.lo⁻¹)⁻¹ = J.lo := EReal.inv_inv hlob hlot
    by_cases hhi : J.hi = ⊤
    · -- unbounded above: `1 / J = [0, 1 / J.lo]`, a divisor with the lower endpoint `0`
      have hz : (recip J).lo = 0 := by rw [hloK, hhi, EReal.inv_top]
      have hp : 0 < (recip J).hi := by rw [hhiK]; exact EReal.inv_pos_of_pos_ne_top hpos hlot
      rw [recip_eq_of_lo_zero hz hp]
      exact IntervalNumber.ext (show (recip J).hi⁻¹ = J.lo from by rw [hhiK, hcanc])
        (show (⊤ : EReal) = J.hi from by rw [hhi])
    · -- bounded: `1 / (1 / J)` is again the case of a positive divisor
      have hp : 0 < (recip J).lo := by rw [hloK]; exact EReal.inv_pos_of_pos_ne_top hhipos hhi
      rw [recip_eq_of_pos hp]
      exact IntervalNumber.ext (show (recip J).hi⁻¹ = J.lo from by rw [hhiK, hcanc])
        (show (recip J).lo⁻¹ = J.hi from by rw [hloK, EReal.inv_inv hhib hhi])
  · -- a negative divisor: `1 / J = [1 / J.hi, 1 / J.lo]`
    have hK : recip J = ⟨J.hi⁻¹, J.lo⁻¹, inv_le_inv_of_neg J.lo_le_hi hneg⟩ := recip_eq_of_neg hneg
    have hloK : (recip J).lo = J.hi⁻¹ := by rw [hK]
    have hhiK : (recip J).hi = J.lo⁻¹ := by rw [hK]
    have hloneg : J.lo < 0 := J.lo_le_hi.trans_lt hneg
    have hhit : J.hi ≠ ⊤ := fun hc => by rw [hc] at hneg; exact absurd hneg (by simp)
    have hlot' : J.lo ≠ ⊤ := fun hc => by rw [hc] at hloneg; exact absurd hloneg (by simp)
    have hcanc : (J.hi⁻¹)⁻¹ = J.hi := EReal.inv_inv hhib hhit
    by_cases hlo : J.lo = ⊥
    · -- unbounded below: `1 / J = [1 / J.hi, 0]`, a divisor with the upper endpoint `0`
      have hz : (recip J).hi = 0 := by rw [hhiK, hlo, EReal.inv_bot]
      have hn : (recip J).lo < 0 := by rw [hloK]; exact EReal.inv_neg_of_neg_ne_bot hneg hhib
      rw [recip_eq_of_hi_zero hz hn]
      exact IntervalNumber.ext (show (⊥ : EReal) = J.lo from by rw [hlo])
        (show (recip J).lo⁻¹ = J.hi from by rw [hloK, hcanc])
    · -- bounded: `1 / (1 / J)` is again the case of a negative divisor
      have hn : (recip J).hi < 0 := by rw [hhiK]; exact EReal.inv_neg_of_neg_ne_bot hloneg hlo
      rw [recip_eq_of_neg hn]
      exact IntervalNumber.ext
        (show (recip J).hi⁻¹ = J.lo from by rw [hhiK, EReal.inv_inv hlo hlot'])
        (show (recip J).lo⁻¹ = J.hi from by rw [hloK, hcanc])

/-- If an endpoint `y` of `J` and an endpoint `k` of `K` satisfy `k · y = 1`, then multiplying by
`K` and then by `J` loses nothing: the corner values `(x · k) · y` are `x`. -/
theorem le_mul_mul_of_inv (I J K : IntervalNumber) {y k : EReal}
    (hy : y = J.lo ∨ y = J.hi) (hk : k = K.lo ∨ k = K.hi) (hy0 : y ≠ 0) (hky : k * y = 1) :
    I ≤ (I * K) * J := by
  have hlek : ∀ x ∈ ({I.lo, I.hi} : Finset EReal), (I * K).lo ≤ x * k := by
    intro x hx
    rw [mul_lo]
    exact Finset.inf_le (f := id) (mem_cand_of_mem_V (by simpa using hx) hk (mul_mem_V x k))
  have hgek : ∀ x ∈ ({I.lo, I.hi} : Finset EReal), x * k ≤ (I * K).hi := by
    intro x hx
    rw [mul_hi]
    exact Finset.le_sup (f := id) (mem_cand_of_mem_V (by simpa using hx) hk (mul_mem_V x k))
  have hcancel (x : EReal) : x * k * y = x := by rw [mul_assoc, hky, _root_.mul_one]
  have hmem (x : EReal) (hx : x = (I * K).lo ∨ x = (I * K).hi) : x * y ∈ cand (I * K) J :=
    mem_cand_of_mem_V hx hy (mul_mem_V x y)
  have hlo1 : (I * K * J).lo ≤ (I * K).lo * y := by
    rw [mul_lo]; exact Finset.inf_le (f := id) (hmem _ (Or.inl rfl))
  have hlo2 : (I * K * J).lo ≤ (I * K).hi * y := by
    rw [mul_lo]; exact Finset.inf_le (f := id) (hmem _ (Or.inr rfl))
  have hhi1 : (I * K).hi * y ≤ (I * K * J).hi := by
    rw [mul_hi]; exact Finset.le_sup (f := id) (hmem _ (Or.inr rfl))
  have hhi2 : (I * K).lo * y ≤ (I * K * J).hi := by
    rw [mul_hi]; exact Finset.le_sup (f := id) (hmem _ (Or.inl rfl))
  rw [le_iff]
  constructor
  · rcases lt_or_gt_of_ne (Ne.symm hy0) with hp | hn
    · calc (I * K * J).lo ≤ (I * K).lo * y := hlo1
        _ ≤ I.lo * k * y := mul_le_mul_of_nonneg_right (hlek I.lo (by simp)) hp.le
        _ = I.lo := hcancel I.lo
    · calc (I * K * J).lo ≤ (I * K).hi * y := hlo2
        _ ≤ I.lo * k * y := EReal.mul_le_mul_of_nonpos_right (hgek I.lo (by simp)) hn.le
        _ = I.lo := hcancel I.lo
  · rcases lt_or_gt_of_ne (Ne.symm hy0) with hp | hn
    · calc I.hi = I.hi * k * y := (hcancel I.hi).symm
        _ ≤ (I * K).hi * y := mul_le_mul_of_nonneg_right (hgek I.hi (by simp)) hp.le
        _ ≤ (I * K * J).hi := hhi1
    · calc I.hi = I.hi * k * y := (hcancel I.hi).symm
        _ ≤ (I * K).lo * y := EReal.mul_le_mul_of_nonpos_right (hlek I.hi (by simp)) hn.le
        _ ≤ (I * K * J).hi := hhi2

/-- **Division undoes multiplication** by a divisor that avoids `0` and is not an infinite point:
`I ≤ (I ÷ J) · J`. The inclusion need not be an equality in general (paper §4.5, the paragraph on
the reciprocal as an inverse; the conformance tests of the implementation check it). -/
theorem le_div_mul (I : IntervalNumber) {J : IntervalNumber} (h0 : (0 : EReal) ∉ J.toSet)
    (ht : J ≠ point ∞) (hb : J ≠ point ⊥) : I ≤ (I / J) * J := by
  rw [div_eq_of_ne (J := J) (fun h => hb (by rw [h]; exact IntervalNumber.ext (by simp) (by simp)))
    I]
  have hlot : J.lo ≠ ⊤ := lo_ne_top_of_ne ht
  have hhib : J.hi ≠ ⊥ := hi_ne_bot_of_ne hb
  rcases pos_or_neg_of_notMem_zero h0 with hpos | hneg
  · have hhiK : (recip J).hi = J.lo⁻¹ := by rw [recip_eq_of_pos hpos]
    have hlob : J.lo ≠ ⊥ := fun hc => by rw [hc] at hpos; exact absurd hpos (by simp)
    exact le_mul_mul_of_inv I J (recip J) (Or.inl rfl) (by rw [← hhiK]; exact Or.inr rfl)
      (ne_of_gt hpos) (inv_mul_self hlob hlot (ne_of_gt hpos))
  · have hloK : (recip J).lo = J.hi⁻¹ := by rw [recip_eq_of_neg hneg]
    have hhit : J.hi ≠ ⊤ := fun hc => by rw [hc] at hneg; exact absurd hneg (by simp)
    exact le_mul_mul_of_inv I J (recip J) (Or.inr rfl) (by rw [← hloK]; exact Or.inl rfl)
      (ne_of_lt hneg) (inv_mul_self hhib hhit (ne_of_lt hneg))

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
