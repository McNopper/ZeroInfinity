module

public import IntervalNumbers.Algebra
public import IntervalNumbers.Assoc

@[expose] public section

/-!
# The absolute value of a product (paper §4.6)

The absolute value of paper Def. 4.6 is multiplicative: `|I · J| = |I| · |J|` for all interval
numbers `I` and `J`. The conformance tests of the C++ implementation check it; it is not a
numbered item of the paper.

The proof does not classify the signs of `I` and `J`. Negation does not commute with
multiplication in general (paper Proposition 5.12), so a factor cannot be made nonnegative by
moving a sign out of the product. Both inclusions are shown through the points of `I` and `J`
instead. At a pair of extended reals the value map commutes with the absolute value
(`absE_mem_V`): the absolute value of the product is the product of the absolute values, and the
value a rule adds at an indeterminate pair is `±∞`, whose absolute value is what Rule I adds at
the pair of the absolute values. Hence the absolute value of every candidate of `I · J` lies in
`|I| · |J|`, and every candidate of `|I| · |J|` lies in `|I · J|`, by the monotonicity of
multiplication and of the absolute value. The endpoints of a product are candidates, which gives
`|I · J| ≤ |I| · |J|`; the endpoints of `|I|` and `|J|` are absolute values of points of `I` and
`J`, which gives the other inclusion.

## Main declarations

* `IntervalNumber.absE`: the absolute value of an extended real, as an extended real;
* `IntervalNumber.abs_pointE`: `|I[x, x]| = I[|x|, |x|]`;
* `IntervalNumber.exists_absE_of_mem_abs`: a point of `|I|` is the absolute value of a point of
  `I`;
* `IntervalNumber.absE_mem_V`: the value map commutes with the absolute value;
* `IntervalNumber.abs_mul`: `|I · J| = |I| · |J|`.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The absolute value of an extended real -/

/-- The absolute value of an extended real, as an extended real: `|±∞| = ∞`. It is the absolute
value of Mathlib, coerced back to the extended reals. -/
def absE (x : EReal) : EReal := ((EReal.abs x : ENNReal) : EReal)

@[simp] theorem absE_top : absE ⊤ = ⊤ := EReal.coe_ennreal_top

@[simp] theorem absE_bot : absE ⊥ = ⊤ := EReal.coe_ennreal_top

@[simp] theorem absE_zero : absE (0 : EReal) = 0 := by
  show (((0 : EReal).abs : ENNReal) : EReal) = 0
  rw [EReal.abs_zero]
  simp

theorem absE_coe (x : ℝ) : absE (x : EReal) = ((|x| : ℝ) : EReal) := EReal.coe_abs x

theorem absE_mul (x y : EReal) : absE (x * y) = absE x * absE y := by
  show (((x * y).abs : ENNReal) : EReal) = _
  rw [EReal.abs_mul]
  exact EReal.coe_ennreal_mul _ _

theorem absE_neg (x : EReal) : absE (-x) = absE x :=
  congrArg (fun a : ENNReal => (a : EReal)) (EReal.abs_neg x)

theorem zero_le_absE (x : EReal) : 0 ≤ absE x := EReal.coe_ennreal_nonneg _

theorem absE_ne_bot (x : EReal) : absE x ≠ ⊥ := fun h =>
  absurd (h ▸ zero_le_absE x) (by simp)

theorem absE_of_nonneg {x : EReal} (h : 0 ≤ x) : absE x = x := by
  induction x using EReal.rec with
  | bot => exact absurd h (by simp)
  | coe r => rw [absE_coe, _root_.abs_of_nonneg (EReal.coe_nonneg.mp h)]
  | top => exact absE_top

theorem absE_eq_top_iff {x : EReal} : absE x = ⊤ ↔ x = ⊤ ∨ x = ⊥ := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => simp [absE_coe, EReal.coe_ne_top, EReal.coe_ne_bot]
  | top => simp

theorem eq_zero_of_absE_eq_zero {x : EReal} (h : absE x = 0) : x = 0 := by
  induction x using EReal.rec with
  | bot => simp [absE] at h
  | coe r =>
    rw [absE_coe] at h
    exact_mod_cast _root_.abs_eq_zero.mp (EReal.coe_eq_zero.mp h)
  | top => simp [absE] at h

/-! ### Points and the absolute value -/

/-- `|I[x, x]| = I[|x|, |x|]`. -/
theorem abs_pointE (x : EReal) : abs (point x) = point (absE x) := by
  unfold abs
  by_cases h : 0 ≤ x
  · rw [ite_eq_left (show 0 ≤ (point x).lo from h), absE_of_nonneg h]
  · rw [ite_eq_right (show ¬ 0 ≤ (point x).lo from h)]
    have hx : x ≤ 0 := le_of_not_ge h
    rw [ite_eq_left (show (point x).hi ≤ 0 from hx)]
    simp only [point_lo, point_hi]
    rw [← absE_neg, absE_of_nonneg (EReal.neg_nonneg.mpr hx)]
    exact IntervalNumber.ext (by simp) (by simp)

/-- A point interval is contained in an interval number exactly between its endpoints. -/
theorem point_le_iff {K : IntervalNumber} {c : EReal} : point c ≤ K ↔ K.lo ≤ c ∧ c ≤ K.hi :=
  ⟨fun h => le_iff.mp h, fun h => le_iff.mpr h⟩

/-- A point of an interval number gives a point interval contained in it. -/
theorem point_le_of_mem {I : IntervalNumber} {c : EReal} (hc : c ∈ I.toSet) : point c ≤ I :=
  point_le_iff.mpr (Set.mem_Icc.mp hc)

/-- An endpoint of an interval number belongs to it. -/
theorem endpoint_mem_toSet {I : IntervalNumber} {p : EReal} (hp : p = I.lo ∨ p = I.hi) :
    p ∈ I.toSet := by
  rcases hp with rfl | rfl
  · exact lo_mem_toSet _
  · exact hi_mem_toSet _

/-- An endpoint of an interval number gives a point interval contained in it. -/
theorem point_le_of_endpoint {I : IntervalNumber} {p : EReal} (hp : p = I.lo ∨ p = I.hi) :
    point p ≤ I :=
  point_le_of_mem (endpoint_mem_toSet hp)

/-- A point of `|I|` is the absolute value of a point of `I`. -/
theorem exists_absE_of_mem_abs {I : IntervalNumber} {c : EReal} (hc : c ∈ (abs I).toSet) :
    ∃ x, x ∈ I.toSet ∧ absE x = c := by
  unfold abs at hc
  have hneg := EReal.neg_le_neg_iff.mpr I.lo_le_hi
  by_cases h1 : 0 ≤ I.lo
  · rw [ite_eq_left h1] at hc
    exact ⟨c, hc, absE_of_nonneg (h1.trans (Set.mem_Icc.mp hc).1)⟩
  · rw [ite_eq_right h1] at hc
    by_cases h2 : I.hi ≤ 0
    · rw [ite_eq_left h2] at hc
      simp only [toSet, ofPair_lo, ofPair_hi, min_eq_left hneg, max_eq_right hneg] at hc
      obtain ⟨hl, hr⟩ := Set.mem_Icc.mp hc
      refine ⟨-c, Set.mem_Icc.mpr ⟨EReal.le_neg.mp hr, ?_⟩, ?_⟩
      · have hle := EReal.neg_le_neg_iff.mpr hl
        rwa [_root_.neg_neg] at hle
      · rw [absE_neg, absE_of_nonneg ((EReal.neg_nonneg.mpr h2).trans hl)]
    · rw [ite_eq_right h2] at hc
      have hlo : I.lo < 0 := lt_of_not_ge h1
      have hhi : 0 < I.hi := lt_of_not_ge h2
      have hm : 0 ≤ max (-I.lo) I.hi :=
        (EReal.neg_nonneg.mpr hlo.le).trans (le_max_left _ _)
      simp only [toSet, ofPair_lo, ofPair_hi, min_eq_left hm, max_eq_right hm] at hc
      obtain ⟨hl, hr⟩ := Set.mem_Icc.mp hc
      by_cases hc2 : c ≤ I.hi
      · exact ⟨c, Set.mem_Icc.mpr ⟨hlo.le.trans hl, hc2⟩, absE_of_nonneg hl⟩
      · have hlt : I.hi < c := lt_of_not_ge hc2
        have hc1 : c ≤ -I.lo :=
          le_of_not_gt fun h => absurd (lt_of_le_of_lt hr (max_lt h hlt)) (lt_irrefl c)
        have hcpos : 0 < c := lt_trans hhi hlt
        refine ⟨-c, Set.mem_Icc.mpr ⟨EReal.le_neg.mp hc1, ?_⟩, ?_⟩
        · exact (EReal.neg_lt_zero.mpr hcpos).le.trans hhi.le
        · rw [absE_neg, absE_of_nonneg hl]

/-- The absolute value of an interval number is nonnegative. -/
theorem zero_le_lo_abs (I : IntervalNumber) : 0 ≤ (abs I).lo := by
  unfold abs
  by_cases h1 : 0 ≤ I.lo
  · rw [ite_eq_left h1]
    exact h1
  · rw [ite_eq_right h1]
    by_cases h2 : I.hi ≤ 0
    · rw [ite_eq_left h2]
      simp only [ofPair_lo, min_eq_left (EReal.neg_le_neg_iff.mpr I.lo_le_hi)]
      exact EReal.neg_nonneg.mpr h2
    · rw [ite_eq_right h2]
      have hm : 0 ≤ max (-I.lo) I.hi :=
        (EReal.neg_nonneg.mpr (lt_of_not_ge h1).le).trans (le_max_left _ _)
      simp only [ofPair_lo, min_eq_left hm]
      exact le_rfl

/-- `0` belongs to `|I|` as soon as it belongs to `I`. -/
theorem zero_mem_abs_of_mem {I : IntervalNumber} (h : 0 ∈ I.toSet) : 0 ∈ (abs I).toSet := by
  obtain ⟨hl, hr⟩ := Set.mem_Icc.mp h
  unfold abs
  have hneg := EReal.neg_le_neg_iff.mpr I.lo_le_hi
  by_cases h1 : 0 ≤ I.lo
  · rw [ite_eq_left h1]
    exact h
  · rw [ite_eq_right h1]
    by_cases h2 : I.hi ≤ 0
    · rw [ite_eq_left h2]
      have hhi : I.hi = 0 := le_antisymm h2 hr
      simp only [toSet, ofPair_lo, ofPair_hi, min_eq_left hneg, max_eq_right hneg]
      exact Set.mem_Icc.mpr ⟨by rw [hhi, neg_zero], EReal.neg_nonneg.mpr hl⟩
    · rw [ite_eq_right h2]
      simp only [toSet, ofPair_lo, ofPair_hi]
      exact Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩

/-- The values of the value map at a pair are the candidates of the product of the two point
intervals. -/
theorem mem_cand_point_point {u v c : EReal} (hc : c ∈ V u v) : c ∈ cand (point u) (point v) := by
  simp [cand, hc]

/-- A value of the value map lies in the product of the point intervals of its arguments. -/
theorem point_le_mul_point_of_mem_V {u v c : EReal} (hc : c ∈ V u v) :
    point c ≤ point u * point v := by
  rw [point_le_iff, mul_lo, mul_hi]
  exact ⟨Finset.inf_le (f := id) (mem_cand_point_point hc),
    Finset.le_sup (f := id) (mem_cand_point_point hc)⟩

/-- **The value map commutes with the absolute value**: the absolute values of the values of
`𝒱(x, y)` are values of `𝒱(|x|, |y|)`. -/
theorem absE_mem_V {x y c : EReal} (hc : c ∈ V x y) : absE c ∈ V (absE x) (absE y) := by
  rw [mem_V_iff] at hc ⊢
  rcases hc with rfl | ⟨rfl, rfl, hy⟩ | ⟨rfl, rfl, hx⟩
  · exact Or.inl (absE_mul x y)
  · refine Or.inr (Or.inl ⟨absE_zero, rfl, ?_⟩)
    rcases hy with rfl | rfl <;> simp
  · refine Or.inr (Or.inr ⟨absE_zero, rfl, ?_⟩)
    rcases hx with rfl | rfl <;> simp

/-- Every value of `𝒱(|x|, |y|)` lies in the absolute value of the product of the two point
intervals. -/
theorem point_le_abs_mul_point {x y c : EReal} (hc : c ∈ V (absE x) (absE y)) :
    point c ≤ abs (point x * point y) := by
  rw [mem_V_iff] at hc
  rcases hc with hc | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [hc, ← absE_mul]
    by_cases h : MulDefined x y
    · rw [point_mul_point_of_defined h, abs_pointE]
      exact le_iff.mpr ⟨le_rfl, le_rfl⟩
    · rw [point_mul_point_of_indet h, point_le_iff]
      by_cases hpos : x = 0 ∧ y = ⊤ ∨ y = 0 ∧ x = ⊤
      · rw [ite_eq_left hpos, abs_omega]
        exact ⟨by simpa using zero_le_absE (x * y), by simp⟩
      · rw [ite_eq_right hpos, abs_neg_omega]
        exact ⟨by simpa using zero_le_absE (x * y), by simp⟩
  · have hx : x = 0 := eq_zero_of_absE_eq_zero h1
    have hy : absE y = ⊤ := Or.resolve_right h3 (absE_ne_bot y)
    rw [hx, h2]
    rcases absE_eq_top_iff.mp hy with hy | hy
    · rw [hy, absE_top, zero_mul_top, abs_omega]
      exact point_le_iff.mpr ⟨by simp, by simp⟩
    · rw [← EReal.neg_top] at hy
      rw [hy, zero_mul_neg_top, abs_neg_omega]
      exact point_le_iff.mpr ⟨by simp, by simp⟩
  · have hy : y = 0 := eq_zero_of_absE_eq_zero h1
    have hx : absE x = ⊤ := Or.resolve_right h3 (absE_ne_bot x)
    rw [hy, h2]
    rcases absE_eq_top_iff.mp hx with hx | hx
    · rw [hx, absE_top, top_mul_zero, abs_omega]
      exact point_le_iff.mpr ⟨by simp, by simp⟩
    · rw [← EReal.neg_top] at hx
      rw [hx, neg_top_mul_zero, abs_neg_omega]
      exact point_le_iff.mpr ⟨by simp, by simp⟩

/-- A candidate of a product is a value of the value map at a pair of endpoints. -/
theorem exists_mem_V_of_mem_cand {I J : IntervalNumber} {c : EReal} (hc : c ∈ cand I J) :
    ∃ p q, (p = I.lo ∨ p = I.hi) ∧ (q = J.lo ∨ q = J.hi) ∧ c ∈ V p q := by
  simp only [cand, Finset.mem_union] at hc
  repeat' rcases hc with hc | hc
  all_goals first
    | exact ⟨_, _, Or.inl rfl, Or.inl rfl, hc⟩
    | exact ⟨_, _, Or.inl rfl, Or.inr rfl, hc⟩
    | exact ⟨_, _, Or.inr rfl, Or.inl rfl, hc⟩
    | exact ⟨_, _, Or.inr rfl, Or.inr rfl, hc⟩

/-- Every candidate of `|I| · |J|` lies in `|I · J|`. -/
theorem point_le_abs_mul_of_mem_cand {I J : IntervalNumber} {c : EReal}
    (hc : c ∈ cand (abs I) (abs J)) : point c ≤ abs (I * J) := by
  obtain ⟨p, q, hp, hq, hcp⟩ := exists_mem_V_of_mem_cand hc
  obtain ⟨x, hx, hxp⟩ := exists_absE_of_mem_abs (endpoint_mem_toSet hp)
  obtain ⟨y, hy, hyq⟩ := exists_absE_of_mem_abs (endpoint_mem_toSet hq)
  subst hxp
  subst hyq
  exact incl_trans (point_le_abs_mul_point hcp)
    (abs_mono (mul_mono (point_le_of_mem hx) (point_le_of_mem hy)))

/-- The absolute value of every candidate of `I · J` lies in `|I| · |J|`. -/
theorem absE_le_abs_mul_abs_of_mem_cand {I J : IntervalNumber} {c : EReal}
    (hc : c ∈ cand I J) : point (absE c) ≤ abs I * abs J := by
  obtain ⟨p, q, hp, hq, hcp⟩ := exists_mem_V_of_mem_cand hc
  have h : point (absE c) ≤ abs (point p) * abs (point q) := by
    rw [abs_pointE, abs_pointE]
    exact point_le_mul_point_of_mem_V (absE_mem_V hcp)
  exact incl_trans h (mul_mono (abs_mono (point_le_of_endpoint hp))
    (abs_mono (point_le_of_endpoint hq)))

/-- **The absolute value is multiplicative**: `|I · J| = |I| · |J|` for all interval numbers
(the conformance tests of the implementation check it; paper §4.6). -/
theorem abs_mul (I J : IntervalNumber) : abs (I * J) = abs I * abs J := by
  -- `|I| · |J| ≤ |I · J|`: the endpoints of `|I| · |J|` are among its candidates.
  have h1 : abs I * abs J ≤ abs (I * J) := by
    rw [le_iff]
    constructor
    · obtain ⟨a, ha, ha'⟩ :=
        Finset.inf_mem_of_nonempty (f := id) (cand_nonempty (abs I) (abs J))
      have h := (point_le_iff.mp (point_le_abs_mul_of_mem_cand ha)).1
      rw [mul_lo, ← ha']
      exact h
    · obtain ⟨a, ha, ha'⟩ :=
        Finset.sup_mem_of_nonempty (f := id) (cand_nonempty (abs I) (abs J))
      have h := (point_le_iff.mp (point_le_abs_mul_of_mem_cand ha)).2
      rw [mul_hi, ← ha']
      exact h
  -- `|I · J| ≤ |I| · |J|`: the endpoints of `I · J` are among its candidates.
  have h2 : abs (I * J) ≤ abs I * abs J := by
    obtain ⟨a, ha, ha'⟩ := Finset.inf_mem_of_nonempty (f := id) (cand_nonempty I J)
    obtain ⟨b, hb, hb'⟩ := Finset.sup_mem_of_nonempty (f := id) (cand_nonempty I J)
    have hlo : point (absE (I * J).lo) ≤ abs I * abs J := by
      rw [mul_lo, ← ha']
      exact absE_le_abs_mul_abs_of_mem_cand ha
    have hhi : point (absE (I * J).hi) ≤ abs I * abs J := by
      rw [mul_hi, ← hb']
      exact absE_le_abs_mul_abs_of_mem_cand hb
    obtain ⟨hlo1, hlo2⟩ := point_le_iff.mp hlo
    obtain ⟨hhi1, hhi2⟩ := point_le_iff.mp hhi
    have habs : abs (I * J) =
        if 0 ≤ (I * J).lo then I * J
        else if (I * J).hi ≤ 0 then I[-(I * J).hi, -(I * J).lo]
        else I[0, max (-(I * J).lo) (I * J).hi] := rfl
    rw [habs]
    have hneg := EReal.neg_le_neg_iff.mpr (I * J).lo_le_hi
    by_cases c1 : 0 ≤ (I * J).lo
    · rw [ite_eq_left c1, le_iff]
      refine ⟨?_, ?_⟩
      · rw [← absE_of_nonneg c1]
        exact hlo1
      · rw [← absE_of_nonneg (c1.trans (I * J).lo_le_hi)]
        exact hhi2
    · rw [ite_eq_right c1]
      by_cases c2 : (I * J).hi ≤ 0
      · rw [ite_eq_left c2, le_iff]
        simp only [ofPair_lo, ofPair_hi, min_eq_left hneg, max_eq_right hneg]
        have e1 : absE (I * J).hi = -(I * J).hi := by
          rw [← absE_neg, absE_of_nonneg (EReal.neg_nonneg.mpr c2)]
        have e2 : absE (I * J).lo = -(I * J).lo := by
          rw [← absE_neg, absE_of_nonneg (EReal.neg_nonneg.mpr ((I * J).lo_le_hi.trans c2))]
        exact ⟨by rw [← e1]; exact hhi1, by rw [← e2]; exact hlo2⟩
      · rw [ite_eq_right c2, le_iff]
        have hKlo : (I * J).lo < 0 := lt_of_not_ge c1
        have hKhi : 0 < (I * J).hi := lt_of_not_ge c2
        have hm : 0 ≤ max (-(I * J).lo) (I * J).hi :=
          (EReal.neg_nonneg.mpr hKlo.le).trans (le_max_left _ _)
        simp only [ofPair_lo, ofPair_hi, min_eq_left hm, max_eq_right hm]
        refine ⟨?_, ?_⟩
        · -- `0` lies in `I` or in `J`, as their product contains `0`; so `0` lies in `|I| · |J|`
          have h0K : 0 ∈ (I * J).toSet := Set.mem_Icc.mpr ⟨hKlo.le, hKhi.le⟩
          have h0 : 0 ∈ I.toSet ∨ 0 ∈ J.toSet := by
            by_contra hn
            push Not at hn
            exact notMem_zero_mul hn.1 hn.2 h0K
          have h0A : (abs I).lo = 0 ∨ (abs J).lo = 0 := by
            rcases h0 with h0 | h0
            · exact Or.inl (le_antisymm (Set.mem_Icc.mp (zero_mem_abs_of_mem h0)).1
                (zero_le_lo_abs I))
            · exact Or.inr (le_antisymm (Set.mem_Icc.mp (zero_mem_abs_of_mem h0)).1
                (zero_le_lo_abs J))
          -- `0` is the product `0 · v`, in either argument of the value map
          have hmem : 0 ∈ cand (abs I) (abs J) := by
            have hz (u v : EReal) (h : u = 0 ∨ v = 0) : 0 ∈ V u v := by
              have hp := mul_mem_V u v
              rcases h with rfl | rfl
              · rwa [zero_mul] at hp
              · rwa [mul_zero] at hp
            exact mem_cand_of_mem_V (Or.inl rfl) (Or.inl rfl) (hz _ _ h0A)
          rw [mul_lo]
          exact Finset.inf_le (f := id) hmem
        · have e1 : absE (I * J).lo = -(I * J).lo := by
            rw [← absE_neg, absE_of_nonneg (EReal.neg_nonneg.mpr hKlo.le)]
          have e2 : absE (I * J).hi = (I * J).hi := absE_of_nonneg hKhi.le
          exact max_le (by rw [← e1]; exact hlo2) (by rw [← e2]; exact hhi2)
  exact IntervalNumber.ext (le_antisymm (le_iff.mp h1).1 (le_iff.mp h2).1)
    (le_antisymm (le_iff.mp h2).2 (le_iff.mp h1).2)

end IntervalNumber

end
