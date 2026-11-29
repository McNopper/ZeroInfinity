module

public import IntervalNumbers.Algebra

@[expose] public section

/-!
# Sub-distributivity (paper §5.3, Theorem 5.9 and Proposition 5.10)

Multiplication is **sub-distributive** over addition in both arguments,

`I · (J + K) ≤ I · J + I · K` and `(I + J) · K ≤ I · K + J · K`,

where `≤` is inclusion of intervals, while distributivity itself fails
(Proposition 5.10). An earlier version of the paper listed distributivity among its
limitations; this file is the proof that settled the question.

The product is the hull of the value map `𝒱` evaluated at the corners. Writing `Vlo i a` and
`Vhi i a` for the least and the greatest element of `𝒱(i, a)`, everything reduces to four
statements about three extended reals: the lower product is super-additive and the upper product
is sub-additive, for both sums that occur (the sum `a + b` of the lower endpoints and the upper
sum `addHi a b`).

## Main declarations

* `IntervalNumber.Vlo`, `IntervalNumber.Vhi`: extreme values of `𝒱`;
* `IntervalNumber.Vlo_add_le`, `IntervalNumber.Vlo_addHi_le`, `IntervalNumber.Vhi_addHi_le`,
  `IntervalNumber.Vhi_le_addHi_of_add`: the four scalar inequalities;
* `IntervalNumber.mul_add_le`, `IntervalNumber.add_mul_le`: sub-distributivity;
* `IntervalNumber.not_forall_mul_add`: distributivity fails.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Sums of extended reals -/

/-- Negation is super-additive for the total addition of `EReal`. -/
theorem neg_add_le_neg_add (x y : EReal) : -x + -y ≤ -(x + y) := by
  induction x <;> induction y <;>
    simp_all [← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]

/-- The sum of two nonpositive extended reals is nonpositive. -/
theorem add_nonpos' {a b : EReal} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, add_nonpos]

/-- The sum of two nonnegative extended reals is nonnegative. -/
theorem add_nonneg' {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, add_nonneg]

/-- The sum of two negative extended reals is negative. -/
theorem add_neg' {a b : EReal} (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_lt_coe_iff, add_neg]

/-- If a sum is positive, one of the summands is. -/
theorem pos_of_add_pos {a b : EReal} (h : 0 < a + b) : 0 < a ∨ 0 < b := by
  by_contra hcon
  push Not at hcon
  exact absurd (add_nonpos' hcon.1 hcon.2) (not_le_of_gt h)

/-- If a sum is negative, one of the summands is. -/
theorem neg_of_add_neg {a b : EReal} (h : a + b < 0) : a < 0 ∨ b < 0 := by
  by_contra hcon
  push Not at hcon
  exact absurd (lt_of_le_of_lt (add_nonneg' hcon.1 hcon.2) h) (lt_irrefl 0)

/-- If `a + b = 0` with `a < 0`, then `0 < b`. -/
theorem pos_of_add_eq_zero_of_neg {a b : EReal} (ha : a < 0) (h : a + b = 0) : 0 < b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hlt : a + b < 0 := add_neg' ha hb
    rw [h] at hlt
    exact absurd hlt (lt_irrefl 0)
  · subst hb
    rw [_root_.add_zero] at h
    exact absurd h ha.ne
  · exact hb

/-- If `a + b = 0` with `0 < a`, then `b < 0`. -/
theorem neg_of_add_eq_zero_of_pos {a b : EReal} (ha : 0 < a) (h : a + b = 0) : b < 0 := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · exact hb
  · subst hb
    rw [_root_.add_zero] at h
    exact absurd h ha.ne'
  · have hpos : 0 < a + b := EReal.add_pos ha hb
    rw [h] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- Multiplication by a real is super-additive: the convention `∞ + (-∞) = -∞` can only make the
right-hand side smaller. -/
theorem coe_mul_add_le (r : ℝ) (a b : EReal) :
    (r : EReal) * a + (r : EReal) * b ≤ (r : EReal) * (a + b) := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hrc : (r : EReal) = -((-r : ℝ) : EReal) := by rw [EReal.coe_neg, _root_.neg_neg]
    have hd : ((-r : ℝ) : EReal) * (a + b) = ((-r : ℝ) : EReal) * a + ((-r : ℝ) : EReal) * b :=
      EReal.left_distrib_of_nonneg_of_ne_top (x := -r)
        (EReal.coe_nonneg.mpr (neg_nonneg.mpr hr.le)) (EReal.coe_ne_top _) a b
    rw [hrc, EReal.neg_mul, EReal.neg_mul, EReal.neg_mul, hd]
    exact neg_add_le_neg_add _ _
  · subst hr
    rw [EReal.coe_zero, zero_mul, zero_mul, zero_mul, _root_.add_zero]
  · exact le_of_eq (EReal.left_distrib_of_nonneg_of_ne_top (x := r)
      (EReal.coe_nonneg.mpr hr.le) (EReal.coe_ne_top _) a b).symm

theorem not_AddIndet_iff {x y : EReal} :
    ¬ AddIndet x y ↔ (x ≠ ⊥ ∨ y ≠ ⊤) ∧ (x ≠ ⊤ ∨ y ≠ ⊥) := by
  unfold AddIndet
  tauto

/-- Multiplication by a real is additive unless the products form an indeterminate sum. -/
theorem coe_mul_add_eq (r : ℝ) (a b : EReal) (h : ¬ AddIndet ((r : EReal) * a) ((r : EReal) * b)) :
    (r : EReal) * (a + b) = (r : EReal) * a + (r : EReal) * b := by
  by_cases hr : r = 0
  · subst hr
    rw [EReal.coe_zero, zero_mul, zero_mul, zero_mul, _root_.add_zero]
  rcases lt_or_gt_of_ne hr with hr' | hr'
  · have hrc : (r : EReal) = -((-r : ℝ) : EReal) := by rw [EReal.coe_neg, _root_.neg_neg]
    have hd : ((-r : ℝ) : EReal) * (a + b) = ((-r : ℝ) : EReal) * a + ((-r : ℝ) : EReal) * b :=
      EReal.left_distrib_of_nonneg_of_ne_top (x := -r)
        (EReal.coe_nonneg.mpr (neg_nonneg.mpr hr'.le)) (EReal.coe_ne_top _) a b
    have hxa : (r : EReal) * a = -(((-r : ℝ) : EReal) * a) := by rw [hrc, EReal.neg_mul]
    have hxb : (r : EReal) * b = -(((-r : ℝ) : EReal) * b) := by rw [hrc, EReal.neg_mul]
    have h' : ¬ AddIndet (((-r : ℝ) : EReal) * a) (((-r : ℝ) : EReal) * b) := by
      rw [not_AddIndet_iff] at h
      rw [not_AddIndet_iff]
      constructor
      · rcases h.2 with h1 | h2
        · exact Or.inl (fun hc => h1 (hxa.trans (by rw [hc, EReal.neg_bot])))
        · exact Or.inr (fun hc => h2 (hxb.trans (by rw [hc, EReal.neg_top])))
      · rcases h.1 with h1 | h2
        · exact Or.inl (fun hc => h1 (hxa.trans (by rw [hc, EReal.neg_top])))
        · exact Or.inr (fun hc => h2 (hxb.trans (by rw [hc, EReal.neg_bot])))
    rw [not_AddIndet_iff] at h'
    rw [hrc, EReal.neg_mul, EReal.neg_mul, EReal.neg_mul, hd, EReal.neg_add h'.1 h'.2,
      _root_.sub_eq_add_neg]
  · exact EReal.left_distrib_of_nonneg_of_ne_top (x := r) (EReal.coe_nonneg.mpr hr'.le)
      (EReal.coe_ne_top _) a b

theorem addHi_eq_top_iff {a b : EReal} : addHi a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  by_cases h : AddIndet a b
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · simp [addHi, AddIndet]
    · simp [addHi, AddIndet]
  · rw [addHi_of_not_indet h, EReal.add_eq_top_iff]
    constructor
    · intro hcon
      rcases hcon with (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine Or.inl ⟨rfl, ?_⟩
        intro hbcon
        exact h (Or.inl ⟨rfl, hbcon⟩)
      · refine Or.inr ⟨?_, rfl⟩
        intro hacon
        exact h (Or.inr ⟨hacon, rfl⟩)

/-- If the upper sum is positive, one of the summands is. -/
theorem pos_of_addHi_pos {a b : EReal} (h : 0 < addHi a b) : 0 < a ∨ 0 < b := by
  by_cases hind : AddIndet a b
  · obtain ⟨rfl, _⟩ | ⟨_, rfl⟩ := hind
    · exact Or.inl (EReal.coe_lt_top 0)
    · exact Or.inr (EReal.coe_lt_top 0)
  · rw [addHi_of_not_indet hind] at h
    exact pos_of_add_pos h

/-- If the upper sum is negative, one of the summands is. -/
theorem neg_of_addHi_neg {a b : EReal} (h : addHi a b < 0) : a < 0 ∨ b < 0 := by
  by_cases hind : AddIndet a b
  · rw [addHi_of_indet hind] at h
    exact absurd h (not_lt_of_ge le_top)
  · rw [addHi_of_not_indet hind] at h
    exact neg_of_add_neg h

/-- For a nonzero real, the products with `∞` and `-∞` form an indeterminate pair. -/
theorem AddIndet_coe_top_bot {r : ℝ} (hr : r ≠ 0) :
    AddIndet ((r : EReal) * ⊤) ((r : EReal) * ⊥) := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr ⟨EReal.coe_mul_top_of_neg h, EReal.coe_mul_bot_of_neg h⟩
  · exact Or.inl ⟨EReal.coe_mul_top_of_pos h, EReal.coe_mul_bot_of_pos h⟩

/-- For a nonzero real, the products with `-∞` and `∞` form an indeterminate pair. -/
theorem AddIndet_coe_bot_top {r : ℝ} (hr : r ≠ 0) :
    AddIndet ((r : EReal) * ⊥) ((r : EReal) * ⊤) := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inl ⟨EReal.coe_mul_bot_of_neg h, EReal.coe_mul_top_of_neg h⟩
  · exact Or.inr ⟨EReal.coe_mul_bot_of_pos h, EReal.coe_mul_top_of_pos h⟩

/-! ### Extreme values of the value map -/

open Classical in
/-- The least element of the value map `𝒱(a, b)`. -/
def Vlo (a b : EReal) : EReal := (V a b).inf id

open Classical in
/-- The greatest element of the value map `𝒱(a, b)`. -/
def Vhi (a b : EReal) : EReal := (V a b).sup id

open Classical in
theorem Vlo_mem (a b : EReal) : Vlo a b ∈ V a b := by
  obtain ⟨x, hx, hxlo⟩ := Finset.exists_mem_eq_inf (V a b) (V_nonempty a b) id
  show (V a b).inf id ∈ V a b
  rw [hxlo]
  exact hx

open Classical in
theorem Vhi_mem (a b : EReal) : Vhi a b ∈ V a b := by
  obtain ⟨x, hx, hxhi⟩ := Finset.exists_mem_eq_sup (V a b) (V_nonempty a b) id
  show (V a b).sup id ∈ V a b
  rw [hxhi]
  exact hx

theorem Vlo_le {a b c : EReal} (h : c ∈ V a b) : Vlo a b ≤ c := Finset.inf_le h

theorem le_Vhi {a b c : EReal} (h : c ∈ V a b) : c ≤ Vhi a b := Finset.le_sup (f := id) h

open Classical in
/-- Closed form of the least value when the first factor is `∞`. -/
theorem Vlo_top (a : EReal) : Vlo ⊤ a = ⊤ * a := by
  by_cases h : a = 0 <;> simp [Vlo, V, h]

open Classical in
/-- Closed form of the greatest value when the first factor is `∞`. -/
theorem Vhi_top (a : EReal) : Vhi ⊤ a = if a = 0 then ⊤ else ⊤ * a := by
  by_cases h : a = 0 <;> simp [Vhi, V, h]

open Classical in
/-- Closed form of the least value when the first factor is `-∞`. -/
theorem Vlo_bot (a : EReal) : Vlo ⊥ a = if a = 0 then ⊥ else ⊥ * a := by
  by_cases h : a = 0 <;> simp [Vlo, V, h]

open Classical in
/-- Closed form of the greatest value when the first factor is `-∞`. -/
theorem Vhi_bot (a : EReal) : Vhi ⊥ a = ⊥ * a := by
  by_cases h : a = 0 <;> simp [Vhi, V, h]

open Classical in
/-- Closed form of the least value when the first factor is `0`: Rule II makes `-∞` the least
value at the corner `(0, -∞)`. -/
theorem Vlo_zero (a : EReal) : Vlo 0 a = if a = ⊥ then ⊥ else 0 := by
  by_cases h : a = ⊥ <;> by_cases h' : a = ⊤ <;> simp [Vlo, V, h, h']

open Classical in
/-- Closed form of the greatest value when the first factor is `0`: Rule I makes `∞` the greatest
value at the corner `(0, ∞)`. -/
theorem Vhi_zero (a : EReal) : Vhi 0 a = if a = ⊤ then ⊤ else 0 := by
  by_cases h : a = ⊤ <;> by_cases h' : a = ⊥ <;> simp [Vhi, V, h, h']

open Classical in
/-- For a nonzero real factor, the value map is the singleton of the product. -/
theorem Vlo_coe {r : ℝ} (hr : r ≠ 0) (a : EReal) : Vlo r a = (r : EReal) * a := by
  simp [Vlo, V, EReal.coe_ne_zero.mpr hr, EReal.coe_ne_top, EReal.coe_ne_bot]

open Classical in
/-- For a nonzero real factor, the value map is the singleton of the product. -/
theorem Vhi_coe {r : ℝ} (hr : r ≠ 0) (a : EReal) : Vhi r a = (r : EReal) * a := by
  simp [Vhi, V, EReal.coe_ne_zero.mpr hr, EReal.coe_ne_top, EReal.coe_ne_bot]

theorem zero_le_Vhi_zero (a : EReal) : 0 ≤ Vhi 0 a := by
  by_cases h : a = ⊤ <;> simp [Vhi_zero, h]

theorem Vhi_top_of_nonneg {a : EReal} (h : 0 ≤ a) : Vhi ⊤ a = ⊤ := by
  rw [Vhi_top]
  by_cases h0 : a = 0
  · simp [h0]
  · rw [ite_eq_right h0, EReal.top_mul_of_pos (lt_of_le_of_ne' h h0)]

theorem Vhi_top_of_neg {a : EReal} (h : a < 0) : Vhi ⊤ a = ⊥ := by
  rw [Vhi_top, ite_eq_right h.ne, EReal.top_mul_of_neg h]

theorem Vlo_bot_of_nonneg {a : EReal} (h : 0 ≤ a) : Vlo ⊥ a = ⊥ := by
  rw [Vlo_bot]
  by_cases h0 : a = 0
  · simp [h0]
  · rw [ite_eq_right h0, EReal.bot_mul_of_pos (lt_of_le_of_ne' h h0)]

theorem Vlo_bot_of_neg {a : EReal} (h : a < 0) : Vlo ⊥ a = ⊤ := by
  rw [Vlo_bot, ite_eq_right h.ne, EReal.bot_mul_of_neg h]

/-! ### The scalar inequalities -/

/-- **The lower product is super-additive** for the sum of the lower endpoints. -/
theorem Vlo_add_le (i a b : EReal) : Vlo i a + Vlo i b ≤ Vlo i (a + b) := by
  induction i using EReal.rec
  · by_cases ha : 0 ≤ a
    · rw [Vlo_bot_of_nonneg ha, EReal.bot_add]
      exact bot_le
    · by_cases hb : 0 ≤ b
      · rw [Vlo_bot_of_nonneg hb, EReal.add_bot]
        exact bot_le
      · rw [Vlo_bot_of_neg (add_neg' (lt_of_not_ge ha) (lt_of_not_ge hb))]
        exact le_top
  · rename_i r
    by_cases hr : r = 0
    · subst hr
      rw [EReal.coe_zero, Vlo_zero, Vlo_zero, Vlo_zero]
      by_cases ha : a = ⊥
      · rw [ite_eq_left ha, EReal.bot_add]
        exact bot_le
      · by_cases hb : b = ⊥
        · rw [ite_eq_right ha, ite_eq_left hb, EReal.add_bot]
          exact bot_le
        · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (by
            intro hcon
            exact (EReal.add_eq_bot_iff.mp hcon).elim ha hb)]
          exact le_of_eq (_root_.add_zero (0 : EReal))
    · rw [Vlo_coe hr a, Vlo_coe hr b, Vlo_coe hr (a + b)]
      exact coe_mul_add_le r a b
  · rw [Vlo_top, Vlo_top, Vlo_top]
    rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [EReal.top_mul_of_neg ha, EReal.bot_add]
      exact bot_le
    · rw [EReal.top_mul_of_neg ha, EReal.bot_add]
      exact bot_le
    · rw [EReal.top_mul_of_neg ha, EReal.bot_add]
      exact bot_le
    · subst ha
      rw [mul_zero, _root_.zero_add, EReal.top_mul_of_neg hb]
      exact bot_le
    · subst ha
      subst hb
      simp
    · subst ha
      rw [mul_zero, _root_.zero_add (⊤ * b), _root_.zero_add b, EReal.top_mul_of_pos hb]
    · rw [EReal.top_mul_of_pos ha, EReal.top_mul_of_neg hb, top_add_bot]
      exact bot_le
    · subst hb
      rw [mul_zero, _root_.add_zero (⊤ * a), _root_.add_zero a, EReal.top_mul_of_pos ha]
    · rw [EReal.top_mul_of_pos ha, EReal.top_mul_of_pos hb,
        EReal.top_mul_of_pos (EReal.add_pos ha hb)]
      exact le_top

/-- At an indeterminate sum, the upper endpoint is `∞`, and the lower values cannot exceed the
lower value at `∞`. -/
theorem Vlo_indet_le (i : EReal) {a b : EReal} (h : AddIndet a b) :
    Vlo i a + Vlo i b ≤ Vlo i ⊤ := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · induction i using EReal.rec
    · simp [Vlo_bot]
    · rename_i r
      rcases lt_trichotomy r 0 with hr | hr | hr
      · have h1 : Vlo (r : EReal) ⊤ = (r : EReal) * ⊤ := Vlo_coe (ne_of_lt hr) ⊤
        have h2 : Vlo (r : EReal) ⊥ = (r : EReal) * ⊥ := Vlo_coe (ne_of_lt hr) ⊥
        rw [h1, h2, EReal.coe_mul_top_of_neg hr, EReal.coe_mul_bot_of_neg hr, EReal.bot_add]
      · subst hr
        simp [Vlo_zero]
      · have h1 : Vlo (r : EReal) ⊤ = (r : EReal) * ⊤ := Vlo_coe (ne_of_gt hr) ⊤
        have h2 : Vlo (r : EReal) ⊥ = (r : EReal) * ⊥ := Vlo_coe (ne_of_gt hr) ⊥
        rw [h1, h2, EReal.coe_mul_top_of_pos hr, EReal.coe_mul_bot_of_pos hr, top_add_bot]
        exact bot_le
    · simp [Vlo_top]
  · induction i using EReal.rec
    · simp [Vlo_bot]
    · rename_i r
      rcases lt_trichotomy r 0 with hr | hr | hr
      · have h1 : Vlo (r : EReal) ⊤ = (r : EReal) * ⊤ := Vlo_coe (ne_of_lt hr) ⊤
        have h2 : Vlo (r : EReal) ⊥ = (r : EReal) * ⊥ := Vlo_coe (ne_of_lt hr) ⊥
        rw [h1, h2, EReal.coe_mul_top_of_neg hr, EReal.coe_mul_bot_of_neg hr, top_add_bot]
      · subst hr
        simp [Vlo_zero]
      · have h1 : Vlo (r : EReal) ⊤ = (r : EReal) * ⊤ := Vlo_coe (ne_of_gt hr) ⊤
        have h2 : Vlo (r : EReal) ⊥ = (r : EReal) * ⊥ := Vlo_coe (ne_of_gt hr) ⊥
        rw [h1, h2, EReal.coe_mul_top_of_pos hr, EReal.coe_mul_bot_of_pos hr, EReal.bot_add]
        exact bot_le
    · simp [Vlo_top]

/-- **The lower product is super-additive** for the upper sum. -/
theorem Vlo_addHi_le (i a b : EReal) : Vlo i a + Vlo i b ≤ Vlo i (addHi a b) := by
  by_cases h : AddIndet a b
  · rw [addHi_of_indet h]
    exact Vlo_indet_le i h
  · rw [addHi_of_not_indet h]
    exact Vlo_add_le i a b

/-- **The upper product is sub-additive** for the upper sum. -/
theorem Vhi_addHi_le (i a b : EReal) : Vhi i (addHi a b) ≤ addHi (Vhi i a) (Vhi i b) := by
  induction i using EReal.rec
  · simp only [Vhi_bot]
    rcases lt_trichotomy (addHi a b) 0 with hs | hs | hs
    · rw [EReal.bot_mul_of_neg hs]
      rcases neg_of_addHi_neg hs with h | h
      · rw [EReal.bot_mul_of_neg h, addHi_top]
      · rw [EReal.bot_mul_of_neg h, addHi_comm (⊥ * a) ⊤, addHi_top]
    · have hind : ¬ AddIndet a b := by
        intro hind
        rw [addHi_of_indet hind] at hs
        exact EReal.top_ne_zero hs
      have hab : a + b = 0 := by rw [addHi_of_not_indet hind] at hs; exact hs
      have h0 : (⊥ : EReal) * addHi a b = (0 : EReal) := by rw [hs]; exact mul_zero _
      rw [h0]
      rcases lt_trichotomy a 0 with ha | ha | ha
      · rw [EReal.bot_mul_of_neg ha, addHi_top]
        exact le_top
      · subst ha
        rw [_root_.zero_add] at hab
        subst hab
        simp [addHi, AddIndet]
      · rw [EReal.bot_mul_of_neg (neg_of_add_eq_zero_of_pos ha hab), addHi_comm (⊥ * a) ⊤,
          addHi_top]
        exact le_top
    · rw [EReal.bot_mul_of_pos hs]
      exact bot_le
  · rename_i r
    by_cases hr : r = 0
    · subst hr
      simp only [EReal.coe_zero, Vhi_zero]
      by_cases hs : addHi a b = ⊤
      · rw [ite_eq_left hs]
        rcases addHi_eq_top_iff.mp hs with rfl | rfl
        · rw [ite_eq_left rfl, addHi_top]
        · rw [ite_eq_left rfl, addHi_comm _ ⊤, addHi_top]
      · rw [ite_eq_right hs]
        have h1 : (0 : EReal) ≤ Vhi 0 a := zero_le_Vhi_zero a
        have h2 : (0 : EReal) ≤ Vhi 0 b := zero_le_Vhi_zero b
        rw [Vhi_zero] at h1 h2
        exact le_trans (le_of_eq (addHi_zero 0).symm) (addHi_mono h1 h2)
    · simp only [Vhi_coe hr]
      by_cases h : AddIndet a b
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
        · rw [addHi_of_indet (Or.inl ⟨rfl, rfl⟩), addHi_of_indet (AddIndet_coe_top_bot hr)]
          exact le_top
        · rw [addHi_of_indet (Or.inr ⟨rfl, rfl⟩), addHi_of_indet (AddIndet_coe_bot_top hr)]
          exact le_top
      · rw [addHi_of_not_indet h]
        by_cases h2 : AddIndet ((r : EReal) * a) ((r : EReal) * b)
        · rw [addHi_of_indet h2]
          exact le_top
        · rw [coe_mul_add_eq r a b h2]
          exact add_le_addHi le_rfl le_rfl
  · by_cases ha : 0 ≤ a
    · rw [Vhi_top_of_nonneg ha, addHi_top]
      exact le_top
    · by_cases hb : 0 ≤ b
      · rw [Vhi_top_of_nonneg hb, addHi_comm (Vhi ⊤ a) ⊤, addHi_top]
        exact le_top
      · have hind : ¬ AddIndet a b := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ha (le_top : (0 : EReal) ≤ ⊤)
          · exact hb (le_top : (0 : EReal) ≤ ⊤)
        rw [addHi_of_not_indet hind, Vhi_top_of_neg (add_neg' (lt_of_not_ge ha) (lt_of_not_ge hb))]
        exact bot_le

/-- At an indeterminate sum, the lower endpoint is `-∞`, whose upper value is bounded by the
upper sum. -/
theorem Vhi_indet_le (i : EReal) : Vhi i ⊥ ≤ addHi (Vhi i ⊤) (Vhi i ⊥) := by
  induction i using EReal.rec
  · simp [Vhi_bot, addHi, AddIndet]
  · rename_i r
    rcases lt_trichotomy r 0 with hr | hr | hr
    · have h1 : Vhi (r : EReal) ⊤ = (r : EReal) * ⊤ := Vhi_coe (ne_of_lt hr) ⊤
      have h2 : Vhi (r : EReal) ⊥ = (r : EReal) * ⊥ := Vhi_coe (ne_of_lt hr) ⊥
      rw [h1, h2, EReal.coe_mul_top_of_neg hr, EReal.coe_mul_bot_of_neg hr,
        addHi_of_indet (Or.inr ⟨rfl, rfl⟩)]
    · subst hr
      simp [Vhi_zero, addHi, AddIndet]
    · have h2 : Vhi (r : EReal) ⊥ = (r : EReal) * ⊥ := Vhi_coe (ne_of_gt hr) ⊥
      rw [h2, EReal.coe_mul_bot_of_pos hr]
      exact bot_le
  · simp [Vhi_top, addHi, AddIndet]

/-- **The upper product is sub-additive** for the sum of the lower endpoints. -/
theorem Vhi_le_addHi_of_add (i a b : EReal) : Vhi i (a + b) ≤ addHi (Vhi i a) (Vhi i b) := by
  by_cases h : AddIndet a b
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · rw [EReal.add_bot]
      exact Vhi_indet_le i
    · rw [EReal.bot_add, addHi_comm]
      exact Vhi_indet_le i
  · rw [← addHi_of_not_indet h]
    exact Vhi_addHi_le i a b

/-! ### Sub-distributivity -/

/-- The lower endpoint of a product bounds the least value of the value map at every corner. -/
theorem lo_le_Vlo {I J : IntervalNumber} {i a : EReal} (hi : i = I.lo ∨ i = I.hi)
    (ha : a = J.lo ∨ a = J.hi) : (I * J).lo ≤ Vlo i a := by
  have hmem : Vlo i a ∈ cand I J := by
    rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [cand, Vlo_mem]
  exact Finset.inf_le hmem

/-- The greatest value of the value map at every corner is bounded by the upper endpoint of the
product. -/
theorem Vhi_le_hi {I J : IntervalNumber} {i a : EReal} (hi : i = I.lo ∨ i = I.hi)
    (ha : a = J.lo ∨ a = J.hi) : Vhi i a ≤ (I * J).hi := by
  have hmem : Vhi i a ∈ cand I J := by
    rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [cand, Vhi_mem]
  exact Finset.le_sup (f := id) hmem

/-- **Sub-distributivity**: `I · (J + K) ⊆ I · J + I · K`. -/
theorem mul_add_le (I J K : IntervalNumber) : I * (J + K) ≤ I * J + I * K := by
  have hlo : ∀ (i a b : EReal), (i = I.lo ∨ i = I.hi) → (a = J.lo ∨ a = J.hi) →
      (b = K.lo ∨ b = K.hi) →
      (I * J).lo + (I * K).lo ≤ Vlo i (a + b) ∧ (I * J).lo + (I * K).lo ≤ Vlo i (addHi a b) := by
    intro i a b hi ha hb
    exact ⟨le_trans (add_le_add' (lo_le_Vlo hi ha) (lo_le_Vlo hi hb)) (Vlo_add_le i a b),
      le_trans (add_le_add' (lo_le_Vlo hi ha) (lo_le_Vlo hi hb)) (Vlo_addHi_le i a b)⟩
  have hhi : ∀ (i a b : EReal), (i = I.lo ∨ i = I.hi) → (a = J.lo ∨ a = J.hi) →
      (b = K.lo ∨ b = K.hi) →
      Vhi i (a + b) ≤ addHi (I * J).hi (I * K).hi ∧
        Vhi i (addHi a b) ≤ addHi (I * J).hi (I * K).hi := by
    intro i a b hi ha hb
    exact ⟨le_trans (Vhi_le_addHi_of_add i a b) (addHi_mono (Vhi_le_hi hi ha) (Vhi_le_hi hi hb)),
      le_trans (Vhi_addHi_le i a b) (addHi_mono (Vhi_le_hi hi ha) (Vhi_le_hi hi hb))⟩
  rw [add_closed J K, add_closed (I * J) (I * K), le_iff]
  refine ⟨Finset.le_inf ?_, Finset.sup_le ?_⟩
  · intro c hc
    rw [cand] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | hc
        · exact le_trans (hlo I.lo J.lo K.lo (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1 (Vlo_le hc)
        · exact le_trans (hlo I.lo J.hi K.hi (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).2 (Vlo_le hc)
      · exact le_trans (hlo I.hi J.lo K.lo (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).1 (Vlo_le hc)
    · exact le_trans (hlo I.hi J.hi K.hi (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).2 (Vlo_le hc)
  · intro c hc
    rw [cand] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | hc
        · exact le_trans (le_Vhi hc) (hhi I.lo J.lo K.lo (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1
        · exact le_trans (le_Vhi hc) (hhi I.lo J.hi K.hi (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)).2
      · exact le_trans (le_Vhi hc) (hhi I.hi J.lo K.lo (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)).1
    · exact le_trans (le_Vhi hc) (hhi I.hi J.hi K.hi (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)).2

/-- **Sub-distributivity** in the other argument. -/
theorem add_mul_le (I J K : IntervalNumber) : (I + J) * K ≤ I * K + J * K := by
  calc (I + J) * K = K * (I + J) := mul_comm _ _
    _ ≤ K * I + K * J := mul_add_le K I J
    _ = I * K + J * K := by rw [mul_comm K I, mul_comm K J]

/-- **Distributivity fails**: `(-∞) · ((-∞) + [-∞, 0]) = (+∞)` but
`(-∞) · (-∞) + (-∞) · [-∞, 0] = [-∞, ∞]`. -/
theorem not_forall_mul_add :
    ¬ ∀ I J K : IntervalNumber, I * (J + K) = I * J + I * K := by
  intro h
  have h2 := h (point ⊥) (point ⊥) (I[⊥, 0])
  have hsum : point ⊥ + I[⊥, 0] = point ⊥ := by
    rw [add_closed]
    refine IntervalNumber.ext ?_ ?_ <;> simp [addHi, AddIndet]
  have hpp : point ⊥ * point ⊥ = point ⊤ := point_mul_point_of_defined ⟨by simp, by simp⟩
  have hK : point ⊥ * I[⊥, 0] = I[-∞, ∞] := by simp [mul_def, cand, V, ofPair]
  rw [hsum, hpp, hK, add_closed] at h2
  have h3 := congrArg (fun I : IntervalNumber => I.lo) h2
  simp at h3

end IntervalNumber

end
