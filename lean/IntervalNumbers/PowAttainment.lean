module

public import IntervalNumbers.PowReduction
public import IntervalNumbers.Embedding

@[expose] public section

/-!
# The corner formula of a power and the attainment of its endpoints (paper Proposition 4.8)

Definition 4.7 defines `I ^ E` as the hull of the image set `𝒮(I, E)`, which has infinitely many
points. Proposition 4.8 states that the hull is determined by finitely many of them and that its
endpoints are *attained* in `𝒮(I, E)`. This file proves it: the image set is bracketed
by the values of `𝒱̂` at a finite set of **critical pairs**, the pairs of a critical base of `I`
(an endpoint, or `0` if `0 ∈ I`) with a critical exponent of `E` (an endpoint, or `0` if `0 ∈ E`).
So `I ^ E` is the hull of the values at at most nine points (`IntervalNumber.pow_eq_hullSet_candPow`),
which is the corner formula that the reference implementation evaluates.

The proof exhibits the value at a critical pair above and below any given value: first in the
base, using that `𝒱̂(·, y)` is increasing for `y > 0` and decreasing for `y < 0` (with the split at
`0` for even integer exponents), then in the exponent, using that `𝒱̂(b, ·)` is increasing for
`b > 1` and decreasing for `0 < b < 1`.

## Main declarations

* `IntervalNumber.xcand`, `IntervalNumber.ycand`, `IntervalNumber.candPow`: the critical bases,
  critical exponents and the values at the critical pairs;
* `IntervalNumber.base_brackets`, `IntervalNumber.exp_brackets`, `IntervalNumber.bracketed`: the
  bracketing, in the base, in the exponent, and by the values at the critical pairs;
* `IntervalNumber.pow_eq_hullSet_candPow`, `IntervalNumber.pow_endpoints_mem`: the corner formula
  and the attainment of the endpoints.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The value map at single points -/

/-- Where the power is defined and not indeterminate, the value map is the singleton of the power. -/
theorem Vhat_eq_singleton_of_epow {b e c : EReal} (h : ¬ PowIndet b e)
    (he : epow b e = some c) : Vhat b e = {c} := by
  rw [Vhat_eq, ite_eq_right h, he]

/-- At an indeterminate point the value map is `{0, ∞}`. -/
theorem Vhat_eq_pair {b e : EReal} (h : PowIndet b e) : Vhat b e = {0, ⊤} := by
  rw [Vhat_eq, ite_eq_left h]

theorem epow_coe_coe_of_pos {b e : ℝ} (hb : 0 < b) :
    epow ((b : ℝ) : EReal) ((e : ℝ) : EReal) = some ((b ^ e : ℝ) : EReal) := by
  rw [epow_of_real, ite_eq_left hb]

theorem epow_coe_coe_of_neg_base {b e : ℝ} (hb : b < 0) (he : e = ⌊e⌋) :
    epow ((b : ℝ) : EReal) ((e : ℝ) : EReal) = some ((b ^ ⌊e⌋ : ℝ) : EReal) := by
  rw [epow_of_real, ite_eq_right (by linarith : ¬ 0 < b), ite_eq_right hb.ne, ite_eq_left he]

/-- For a nonnegative base and a positive exponent the power is the real power. -/
theorem epow_coe_coe_of_nonneg_base {b e : ℝ} (hb : 0 ≤ b) (he : 0 < e) :
    epow ((b : ℝ) : EReal) ((e : ℝ) : EReal) = some ((b ^ e : ℝ) : EReal) := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [epow_of_real, ite_eq_right (by simp : ¬ 0 < (0 : ℝ)), ite_eq_left rfl, ite_eq_left he,
      Real.zero_rpow he.ne', zero_coe]
  · rw [epow_coe_coe_of_pos (lt_of_le_of_ne hb (fun h0 => hb0 h0.symm))]

theorem Vhat_coe_coe_of_pos {b e : ℝ} (hb : 0 < b) :
    Vhat ((b : ℝ) : EReal) ((e : ℝ) : EReal) = {((b ^ e : ℝ) : EReal)} :=
  Vhat_coe_coe (Or.inl hb.ne') (epow_coe_coe_of_pos hb)

/-- The exponent `+∞`: `∞` above `1`, `0` below. -/
theorem Vhat_coe_top_of_one_lt {b : ℝ} (hb : 1 < b) : Vhat ((b : ℝ) : EReal) ⊤ = {⊤} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_coe_top (ne_of_gt (lt_trans zero_lt_one hb)) hb.ne')
    (by rw [epow_coe_top, ite_eq_left hb])

/-- Below `1`, no real base is indeterminate at an infinite exponent. -/
theorem not_PowIndet_coe_top_of_lt_one {b : ℝ} (_hb : 0 ≤ b) (hb1 : b ≠ 1) :
    ¬ PowIndet ((b : ℝ) : EReal) ⊤ := by
  rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact absurd h (by simp)
  · exact hb1 (by exact_mod_cast h)
  · exact EReal.coe_ne_top b h

theorem Vhat_coe_top_of_lt_one {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    Vhat ((b : ℝ) : EReal) ⊤ = {0} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_coe_top_of_lt_one hb hb1.ne)
    (by rw [epow_coe_top, ite_eq_right (by linarith : ¬ 1 < b), ite_eq_left ⟨hb1, hb⟩])

theorem Vhat_coe_one_top : Vhat ((1 : ℝ) : EReal) ⊤ = {0, ⊤} := by
  rw [one_coe]
  exact Vhat_one_top

/-- The exponent `-∞`: `0` above `1`, `∞` below. -/
theorem Vhat_coe_bot_of_one_lt {b : ℝ} (hb : 1 < b) : Vhat ((b : ℝ) : EReal) ⊥ = {0} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_coe_bot (ne_of_gt (lt_trans zero_lt_one hb)) hb.ne')
    (by rw [epow_coe_bot, ite_eq_left hb])

theorem Vhat_coe_bot_of_lt_one {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Vhat ((b : ℝ) : EReal) ⊥ = {⊤} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_coe_bot hb.ne' hb1.ne)
    (by rw [epow_coe_bot, ite_eq_right (by linarith : ¬ 1 < b), ite_eq_left ⟨hb, hb1⟩])

theorem Vhat_coe_one_bot : Vhat ((1 : ℝ) : EReal) ⊥ = {0, ⊤} :=
  Vhat_eq_pair (show PowIndet ((1 : ℝ) : EReal) ⊥ from Or.inr (Or.inl ⟨one_coe, Or.inr rfl⟩))

/-- Every value at a positive real base is nonnegative. -/
theorem Vhat_coe_nonneg {r : ℝ} (hr : 0 < r) {y c : EReal} (hc : c ∈ Vhat ((r : ℝ) : EReal) y) :
    0 ≤ c := by
  induction y using EReal.rec with
  | bot =>
    rcases lt_trichotomy r 1 with h | h | h
    · rw [Vhat_coe_bot_of_lt_one hr h, Finset.mem_singleton] at hc
      rw [hc]
      exact le_top
    · subst h
      rw [Vhat_coe_one_bot] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp
    · rw [Vhat_coe_bot_of_one_lt h, Finset.mem_singleton] at hc
      rw [hc]
  | coe e =>
    rw [Vhat_coe_coe_of_pos hr, Finset.mem_singleton] at hc
    rw [hc]
    exact EReal.coe_nonneg.mpr (Real.rpow_pos_of_pos hr e).le
  | top =>
    rcases lt_trichotomy r 1 with h | h | h
    · rw [Vhat_coe_top_of_lt_one hr.le h, Finset.mem_singleton] at hc
      rw [hc]
    · subst h
      rw [Vhat_coe_one_top] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp
    · rw [Vhat_coe_top_of_one_lt h, Finset.mem_singleton] at hc
      rw [hc]
      exact le_top

/-- The infinite base. -/
theorem not_PowIndet_top_coe {e : ℝ} (he : e ≠ 0) : ¬ PowIndet ⊤ ((e : ℝ) : EReal) := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
  · exact absurd h (by simp)
  · exact absurd h (by exact_mod_cast EReal.top_ne_coe (1 : ℝ))
  · exact he (by exact_mod_cast h)

theorem not_PowIndet_top_top : ¬ PowIndet ⊤ ⊤ := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
  · exact absurd h (by simp)
  · exact absurd h (by exact_mod_cast EReal.top_ne_coe (1 : ℝ))
  · exact absurd h (by simp)

theorem not_PowIndet_top_bot : ¬ PowIndet ⊤ ⊥ := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
  · exact absurd h (by simp)
  · exact absurd h (by exact_mod_cast EReal.top_ne_coe (1 : ℝ))
  · exact absurd h (by simp)

theorem Vhat_top_coe_of_pos {e : ℝ} (he : 0 < e) : Vhat ⊤ ((e : ℝ) : EReal) = {⊤} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_top_coe he.ne')
    (by rw [epow_top_coe, ite_eq_left he])

theorem Vhat_top_coe_of_neg {e : ℝ} (he : e < 0) : Vhat ⊤ ((e : ℝ) : EReal) = {0} :=
  Vhat_eq_singleton_of_epow (not_PowIndet_top_coe he.ne)
    (by rw [epow_top_coe, ite_eq_right (by linarith : ¬ 0 < e), ite_eq_left he])

theorem Vhat_top_top : Vhat ⊤ ⊤ = {⊤} :=
  Vhat_eq_singleton_of_epow not_PowIndet_top_top epow_top_top

theorem Vhat_top_bot : Vhat ⊤ ⊥ = {0} :=
  Vhat_eq_singleton_of_epow not_PowIndet_top_bot epow_top_bot

/-- The base `0`. -/
theorem epow_zero_coe_of_pos {e : ℝ} (he : 0 < e) :
    epow (0 : EReal) ((e : ℝ) : EReal) = some 0 := by
  rw [← zero_coe, epow_coe_coe_of_nonneg_base (le_refl (0 : ℝ)) he, Real.zero_rpow he.ne']

theorem Vhat_zero_coe_of_pos {e : ℝ} (he : 0 < e) : Vhat (0 : EReal) ((e : ℝ) : EReal) = {0} := by
  refine Vhat_eq_singleton_of_epow ?_ (epow_zero_coe_of_pos he)
  rw [← zero_coe]
  exact not_PowIndet_zero_coe he.ne'

/-- At a nonzero real base, the exponent `0` has the value `1`. -/
theorem Vhat_coe_zero {r : ℝ} (hr : r ≠ 0) : Vhat ((r : ℝ) : EReal) (0 : EReal) = {1} := by
  have h1 := epow_coe_int (x := r) (n := 0) hr
  rw [zpow_zero, Int.cast_zero] at h1
  exact Vhat_coe_coe (Or.inl hr) h1

/-! ### Monotonicity in the base -/

/-- For a positive real exponent the value map is increasing in the base on `[0, ∞)`. -/
theorem Vhat_le_Vhat_coe_coe_of_pos {e : ℝ} (he : 0 < e) {b b' : ℝ} (hb : 0 ≤ b) (h : b < b')
    {c c' : EReal} (hc : c ∈ Vhat ((b : ℝ) : EReal) ((e : ℝ) : EReal))
    (hc' : c' ∈ Vhat ((b' : ℝ) : EReal) ((e : ℝ) : EReal)) : c ≤ c' := by
  rw [Vhat_coe_coe (Or.inr he.ne') (epow_coe_coe_of_nonneg_base hb he), Finset.mem_singleton] at hc
  rw [Vhat_coe_coe (Or.inr he.ne') (epow_coe_coe_of_pos (lt_of_le_of_lt hb h)),
    Finset.mem_singleton] at hc'
  rw [hc, hc']
  exact EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow hb h.le he.le)

/-- For the exponent `+∞` the value map is increasing in the base on `[0, ∞)`. -/
theorem Vhat_le_Vhat_coe_coe_top {b b' : ℝ} (hb : 0 ≤ b) (h : b < b')
    {c c' : EReal} (hc : c ∈ Vhat ((b : ℝ) : EReal) ⊤) (hc' : c' ∈ Vhat ((b' : ℝ) : EReal) ⊤) :
    c ≤ c' := by
  rcases lt_trichotomy b 1 with h1 | h1 | h1
  · rw [Vhat_coe_top_of_lt_one hb h1, Finset.mem_singleton] at hc
    rw [hc]
    rcases lt_trichotomy b' 1 with h2 | h2 | h2
    · rw [Vhat_coe_top_of_lt_one (le_trans hb h.le) h2, Finset.mem_singleton] at hc'
      rw [hc']
    · subst h2
      rw [Vhat_coe_one_top] at hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl <;> simp
    · rw [Vhat_coe_top_of_one_lt h2, Finset.mem_singleton] at hc'
      rw [hc']
      exact le_top
  · subst h1
    rw [Vhat_coe_one_top] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Vhat_coe_top_of_one_lt h, Finset.mem_singleton] at hc'
    rcases hc with rfl | rfl
    · rw [hc']
      exact le_top
    · rw [hc']
  · rw [Vhat_coe_top_of_one_lt h1, Finset.mem_singleton] at hc
    rw [Vhat_coe_top_of_one_lt (lt_trans h1 h), Finset.mem_singleton] at hc'
    rw [hc, hc']

/-- For a positive exponent (real or `+∞`) the value map is increasing in the base on `[0, ∞]`. -/
theorem Vhat_le_Vhat_of_lt_base_of_pos {y : EReal} (hy : 0 < y) {x x' : EReal} (hx : 0 ≤ x)
    (h : x < x') {c c' : EReal} (hc : c ∈ Vhat x y) (hc' : c' ∈ Vhat x' y) : c ≤ c' := by
  induction x using EReal.rec with
  | bot => exact absurd hx (by simp)
  | coe r =>
    induction x' using EReal.rec with
    | bot => exact absurd h (not_lt_of_ge (EReal.bot_lt_coe r).le)
    | coe r' =>
      induction y using EReal.rec with
      | bot => exact absurd hy (by simp)
      | coe e => exact Vhat_le_Vhat_coe_coe_of_pos (EReal.coe_pos.mp hy) (EReal.coe_nonneg.mp hx) (EReal.coe_lt_coe_iff.mp h) hc hc'
      | top => exact Vhat_le_Vhat_coe_coe_top (EReal.coe_nonneg.mp hx) (EReal.coe_lt_coe_iff.mp h) hc hc'
    | top =>
      induction y using EReal.rec with
      | bot => exact absurd hy (by simp)
      | coe e =>
        rw [Vhat_top_coe_of_pos (EReal.coe_pos.mp hy), Finset.mem_singleton] at hc'
        rw [hc']
        exact le_top
      | top =>
        rw [Vhat_top_top, Finset.mem_singleton] at hc'
        rw [hc']
        exact le_top
  | top => exact absurd h (by simp)

/-- For a negative real exponent the value map is decreasing in the base on `(0, ∞)`. -/
theorem Vhat_le_Vhat_coe_coe_of_neg {e : ℝ} (he : e < 0) {b b' : ℝ} (hb : 0 < b) (h : b < b')
    {c c' : EReal} (hc : c ∈ Vhat ((b : ℝ) : EReal) ((e : ℝ) : EReal))
    (hc' : c' ∈ Vhat ((b' : ℝ) : EReal) ((e : ℝ) : EReal)) : c' ≤ c := by
  rw [Vhat_coe_coe (Or.inl hb.ne') (epow_coe_coe_of_pos hb), Finset.mem_singleton] at hc
  rw [Vhat_coe_coe (Or.inl (ne_of_gt (lt_trans hb h)))
    (epow_coe_coe_of_pos (lt_trans hb h)), Finset.mem_singleton] at hc'
  rw [hc, hc']
  exact EReal.coe_le_coe_iff.mpr
    ((Real.rpow_le_rpow_iff_of_neg (lt_trans hb h) hb he).mpr h.le)

/-- For the exponent `-∞` the value map is decreasing in the base on `(0, ∞)`. -/
theorem Vhat_le_Vhat_coe_coe_bot {b b' : ℝ} (hb : 0 < b) (h : b < b')
    {c c' : EReal} (hc : c ∈ Vhat ((b : ℝ) : EReal) ⊥) (hc' : c' ∈ Vhat ((b' : ℝ) : EReal) ⊥) :
    c' ≤ c := by
  rcases lt_trichotomy b 1 with h1 | h1 | h1
  · rw [Vhat_coe_bot_of_lt_one hb h1, Finset.mem_singleton] at hc
    rw [hc]
    exact le_top
  · subst h1
    rw [Vhat_coe_one_bot] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Vhat_coe_bot_of_one_lt h, Finset.mem_singleton] at hc'
    rw [hc']
    rcases hc with rfl | rfl <;> simp
  · rw [Vhat_coe_bot_of_one_lt h1, Finset.mem_singleton] at hc
    rw [Vhat_coe_bot_of_one_lt (lt_trans h1 h), Finset.mem_singleton] at hc'
    rw [hc, hc']

/-- For a negative exponent (real or `-∞`) the value map is decreasing in the base on `(0, ∞]`.
(Both bases must be positive: `(⊥) ^ (-2) = 0` while `(1 / 2) ^ (-2) = 4`.) -/
theorem Vhat_le_Vhat_of_lt_base_of_neg {y : EReal} (hy : y < 0) {x x' : EReal} (hx : 0 < x)
    (h : x < x') {c c' : EReal} (hc : c ∈ Vhat x' y) (hc' : c' ∈ Vhat x y) : c ≤ c' := by
  induction x using EReal.rec with
  | bot => exact absurd hx (by simp)
  | coe r =>
    induction x' using EReal.rec with
    | bot => exact absurd h (not_lt_of_ge (EReal.bot_lt_coe r).le)
    | coe r' =>
      induction y using EReal.rec with
      | bot => exact Vhat_le_Vhat_coe_coe_bot (EReal.coe_pos.mp hx) (EReal.coe_lt_coe_iff.mp h) hc' hc
      | coe e =>
        exact Vhat_le_Vhat_coe_coe_of_neg (show e < 0 from by exact_mod_cast hy)
          (EReal.coe_pos.mp hx) (EReal.coe_lt_coe_iff.mp h) hc' hc
      | top => exact absurd hy (by simp)
    | top =>
      induction y using EReal.rec with
      | bot =>
        rw [Vhat_top_bot, Finset.mem_singleton] at hc
        rw [hc]
        exact Vhat_coe_nonneg (EReal.coe_pos.mp hx) hc'
      | coe e =>
        rw [Vhat_top_coe_of_neg (show e < 0 from by exact_mod_cast hy), Finset.mem_singleton] at hc
        rw [hc]
        exact Vhat_coe_nonneg (EReal.coe_pos.mp hx) hc'
      | top => exact absurd hy (by simp)
  | top => exact absurd h (by simp)

/-! ### Monotonicity in the exponent -/

/-- For a real base above `1` the value map is increasing in the exponent. -/
theorem Vhat_le_Vhat_coe_of_lt_exp_of_one_lt {r : ℝ} (hr : 1 < r) {y y' : EReal} (h : y < y')
    {c c' : EReal} (hc : c ∈ Vhat ((r : ℝ) : EReal) y) (hc' : c' ∈ Vhat ((r : ℝ) : EReal) y') :
    c ≤ c' := by
  induction y using EReal.rec with
  | bot =>
    rw [Vhat_coe_bot_of_one_lt hr, Finset.mem_singleton] at hc
    rw [hc]
    exact Vhat_coe_nonneg (lt_trans zero_lt_one hr) hc'
  | coe e =>
    induction y' using EReal.rec with
    | bot => exact absurd h (by simp)
    | coe e' =>
      rw [Vhat_coe_coe_of_pos (lt_trans zero_lt_one hr), Finset.mem_singleton] at hc
      rw [Vhat_coe_coe_of_pos (lt_trans zero_lt_one hr), Finset.mem_singleton] at hc'
      rw [hc, hc']
      exact EReal.coe_le_coe_iff.mpr
        ((Real.rpow_le_rpow_left_iff hr).mpr (EReal.coe_le_coe_iff.mp h.le))
    | top =>
      rw [Vhat_coe_top_of_one_lt hr, Finset.mem_singleton] at hc'
      rw [hc']
      exact le_top
  | top => exact absurd h (by simp)

/-- For a real base between `0` and `1` the value map is decreasing in the exponent. -/
theorem Vhat_le_Vhat_coe_of_lt_exp_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {y y' : EReal}
    (h : y < y') {c c' : EReal} (hc : c ∈ Vhat ((r : ℝ) : EReal) y)
    (hc' : c' ∈ Vhat ((r : ℝ) : EReal) y') : c' ≤ c := by
  induction y using EReal.rec with
  | bot =>
    rw [Vhat_coe_bot_of_lt_one hr0 hr, Finset.mem_singleton] at hc
    rw [hc]
    exact le_top
  | coe e =>
    induction y' using EReal.rec with
    | bot => exact absurd h (by simp)
    | coe e' =>
      rw [Vhat_coe_coe_of_pos hr0, Finset.mem_singleton] at hc
      rw [Vhat_coe_coe_of_pos hr0, Finset.mem_singleton] at hc'
      rw [hc, hc']
      exact EReal.coe_le_coe_iff.mpr
        ((Real.rpow_le_rpow_left_iff_of_base_lt_one hr0 hr).mpr (EReal.coe_le_coe_iff.mp h.le))
    | top =>
      rw [Vhat_coe_top_of_lt_one hr0.le hr, Finset.mem_singleton] at hc'
      rw [hc']
      exact Vhat_coe_nonneg hr0 hc
  | top => exact absurd h (by simp)

/-! ### The critical pairs -/

open Classical in
/-- The **critical bases** of `I`: its endpoints, and `0` if `0 ∈ I`. -/
def xcand (I : IntervalNumber) : Finset EReal :=
  insert I.lo (insert I.hi (if (0 : EReal) ∈ I.toSet then {0} else ∅))

open Classical in
/-- The **critical exponents** of `E`: its endpoints, and `0` if `0 ∈ E`. -/
def ycand (E : IntervalNumber) : Finset EReal :=
  insert E.lo (insert E.hi (if (0 : EReal) ∈ E.toSet then {0} else ∅))

/-- The values of `𝒱̂` at the critical pairs of `I` and `E`. -/
def candPow (I E : IntervalNumber) : Finset EReal :=
  (xcand I ×ˢ ycand E).biUnion (fun p => Vhat p.1 p.2)

theorem mem_xcand_iff {I : IntervalNumber} {x : EReal} :
    x ∈ xcand I ↔ x = I.lo ∨ x = I.hi ∨ (x = 0 ∧ (0 : EReal) ∈ I.toSet) := by
  by_cases h0 : (0 : EReal) ∈ I.toSet <;> simp [xcand, h0]

theorem mem_ycand_iff {E : IntervalNumber} {y : EReal} :
    y ∈ ycand E ↔ y = E.lo ∨ y = E.hi ∨ (y = 0 ∧ (0 : EReal) ∈ E.toSet) := by
  by_cases h0 : (0 : EReal) ∈ E.toSet <;> simp [ycand, h0]

theorem lo_mem_xcand (I : IntervalNumber) : I.lo ∈ xcand I :=
  mem_xcand_iff.mpr (Or.inl rfl)

theorem hi_mem_xcand (I : IntervalNumber) : I.hi ∈ xcand I :=
  mem_xcand_iff.mpr (Or.inr (Or.inl rfl))

theorem zero_mem_xcand {I : IntervalNumber} (h : (0 : EReal) ∈ I.toSet) : 0 ∈ xcand I :=
  mem_xcand_iff.mpr (Or.inr (Or.inr ⟨rfl, h⟩))

theorem lo_mem_ycand (E : IntervalNumber) : E.lo ∈ ycand E :=
  mem_ycand_iff.mpr (Or.inl rfl)

theorem hi_mem_ycand (E : IntervalNumber) : E.hi ∈ ycand E :=
  mem_ycand_iff.mpr (Or.inr (Or.inl rfl))

theorem zero_mem_ycand {E : IntervalNumber} (h : (0 : EReal) ∈ E.toSet) : 0 ∈ ycand E :=
  mem_ycand_iff.mpr (Or.inr (Or.inr ⟨rfl, h⟩))

theorem mem_toSet_of_mem_xcand {I : IntervalNumber} {x : EReal} (h : x ∈ xcand I) :
    x ∈ I.toSet := by
  rcases mem_xcand_iff.mp h with rfl | rfl | ⟨rfl, h0⟩
  · exact lo_mem_toSet I
  · exact hi_mem_toSet I
  · exact h0

theorem mem_toSet_of_mem_ycand {E : IntervalNumber} {y : EReal} (h : y ∈ ycand E) :
    y ∈ E.toSet := by
  rcases mem_ycand_iff.mp h with rfl | rfl | ⟨rfl, h0⟩
  · exact lo_mem_toSet E
  · exact hi_mem_toSet E
  · exact h0

/-- Membership in the critical values. -/
theorem mem_candPow_iff {I E : IntervalNumber} {c : EReal} :
    c ∈ candPow I E ↔ ∃ x ∈ xcand I, ∃ y ∈ ycand E, c ∈ Vhat x y := by
  simp only [candPow, Finset.mem_biUnion, Finset.mem_product]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hc⟩
    exact ⟨x, hx, y, hy, hc⟩
  · rintro ⟨x, hx, y, hy, hc⟩
    exact ⟨(x, y), ⟨hx, hy⟩, hc⟩

/-- Every critical value is a value at a point of `I × E`. -/
theorem candPow_subset {I E : IntervalNumber} :
    (candPow I E : Set EReal) ⊆ imageWith Vhat I E := by
  intro d hd
  obtain ⟨x, hx, y, hy, hd⟩ := mem_candPow_iff.mp hd
  exact mem_imageWith (mem_toSet_of_mem_xcand hx) (mem_toSet_of_mem_ycand hy) hd

theorem candPow_nonempty {I E : IntervalNumber} (h : Admissible I E) :
    (candPow I E).Nonempty := by
  obtain ⟨c, hc⟩ := Vhat_nonempty_of_admissible h (lo_mem_toSet I) (lo_mem_toSet E)
  exact ⟨c, mem_candPow_iff.mpr ⟨I.lo, lo_mem_xcand I, E.lo, lo_mem_ycand E, hc⟩⟩

/-! ### The exponent `0` -/

/-- At the exponent `0`, a value `1` is available above any value. -/
theorem exists_ge_one_mem_Vhat_zero (x : EReal) : ∃ c ∈ Vhat x (0 : EReal), 1 ≤ c := by
  induction x using EReal.rec with
  | bot =>
    exact ⟨1, by rw [Vhat_bot_zero]; simp, le_rfl⟩
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      exact ⟨⊤, by rw [zero_coe, Vhat_zero_zero]; simp, le_top⟩
    · exact ⟨1, by rw [Vhat_coe_zero hr]; simp, le_rfl⟩
  | top =>
    exact ⟨⊤, by rw [Vhat_top_zero]; simp, le_top⟩

/-- At the exponent `0`, a value is available below `1`. -/
theorem exists_le_one_mem_Vhat_zero (x : EReal) : ∃ c ∈ Vhat x (0 : EReal), c ≤ 1 := by
  induction x using EReal.rec with
  | bot =>
    exact ⟨1, by rw [Vhat_bot_zero]; simp, le_rfl⟩
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      exact ⟨0, by rw [zero_coe, Vhat_zero_zero]; simp, by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)⟩
    · exact ⟨1, by rw [Vhat_coe_zero hr]; simp, le_rfl⟩
  | top =>
    exact ⟨0, by rw [Vhat_top_zero]; simp, by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)⟩

/-- At the exponent `0`, a value other than `1` occurs only at the bases `0` and `∞`. -/
theorem eq_zero_or_eq_top_of_mem_Vhat_zero {x c : EReal} (h : c ∈ Vhat x (0 : EReal))
    (hc : c ≠ 1) : x = 0 ∨ x = ⊤ := by
  induction x using EReal.rec with
  | bot =>
    rw [Vhat_bot_zero, Finset.mem_singleton] at h
    exact absurd h hc
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [zero_coe]
      exact Or.inl rfl
    · rw [Vhat_coe_zero hr, Finset.mem_singleton] at h
      exact absurd h hc
  | top => exact Or.inr rfl

/-- **Bracketing at the exponent `0`**: a value at `(x, 0)` is bracketed by values at critical
bases. -/
theorem zero_brackets {I : IntervalNumber} {x c : EReal} (hx : x ∈ I.toSet)
    (hc : c ∈ Vhat x (0 : EReal)) :
    ∃ x₁ ∈ xcand I, ∃ x₂ ∈ xcand I, ∃ c₁ ∈ Vhat x₁ (0 : EReal), ∃ c₂ ∈ Vhat x₂ (0 : EReal),
      c ≤ c₁ ∧ c₂ ≤ c := by
  by_cases hc1 : c = 1
  · subst hc1
    obtain ⟨c₁, hc₁, hle1⟩ := exists_ge_one_mem_Vhat_zero I.lo
    obtain ⟨c₂, hc₂, hle2⟩ := exists_le_one_mem_Vhat_zero I.lo
    exact ⟨I.lo, lo_mem_xcand I, I.lo, lo_mem_xcand I, c₁, hc₁, c₂, hc₂, hle1, hle2⟩
  · rcases eq_zero_or_eq_top_of_mem_Vhat_zero hc hc1 with rfl | rfl
    · exact ⟨0, zero_mem_xcand hx, 0, zero_mem_xcand hx, c, hc, c, hc, le_rfl, le_rfl⟩
    · refine ⟨I.hi, hi_mem_xcand I, I.hi, hi_mem_xcand I, c, ?_, c, ?_, le_rfl, le_rfl⟩ <;>
        rw [top_le_iff.mp (Set.mem_Icc.mp hx).2] <;> exact hc

/-- At the base `0`, a positive natural exponent has the value `0`. -/
theorem powk_zero {k : ℕ} (hk : 0 < k) : powk k (0 : EReal) = 0 := by
  rw [← zero_coe, powk_coe, zero_pow hk.ne', zero_coe]

/-! ### Bracketing in the base -/

/-- If `E` is a point, a member of `E` is its lower endpoint. -/
theorem eq_lo_of_hi_eq_lo {E : IntervalNumber} (hpt : E.lo = E.hi) {y : EReal}
    (hy : y ∈ E.toSet) : y = E.lo := by
  rw [hpt]
  exact le_antisymm (Set.mem_Icc.mp hy).2 (by rw [← hpt]; exact (Set.mem_Icc.mp hy).1)

/-- If `0` is not in `I` and the lower endpoint of `I` is negative, so is the upper one. -/
theorem hi_lt_zero_of_lo_lt_zero {I : IntervalNumber} (hlo : I.lo < 0)
    (h0 : (0 : EReal) ∉ I.toSet) : I.hi < 0 := by
  by_contra hcon
  exact h0 (Set.mem_Icc.mpr ⟨hlo.le, not_lt.mp hcon⟩)

/-- If `𝒱̂(·, y)` is the singleton `{f x}` on `I`, then `f x ≤ f x₁` gives a value at `(x₁, y)`
above every value at `(x, y)`. -/
theorem le_of_mem_singleton {I : IntervalNumber} {y : EReal} {f : EReal → EReal}
    (hV : ∀ x' ∈ I.toSet, Vhat x' y = {f x'}) {x : EReal} (hx : x ∈ I.toSet)
    {c : EReal} (hc : c ∈ Vhat x y) {x₁ : EReal} (hx₁ : x₁ ∈ I.toSet) (h₁ : f x ≤ f x₁) :
    ∃ c₁ ∈ Vhat x₁ y, c ≤ c₁ := by
  rw [hV x hx, Finset.mem_singleton] at hc
  exact ⟨f x₁, by rw [hV x₁ hx₁]; exact Finset.mem_singleton_self _, by rw [hc]; exact h₁⟩

/-- If `𝒱̂(·, y)` is the singleton `{f x}` on `I`, then `f x₂ ≤ f x` gives a value at `(x₂, y)`
below every value at `(x, y)`. -/
theorem ge_of_mem_singleton {I : IntervalNumber} {y : EReal} {f : EReal → EReal}
    (hV : ∀ x' ∈ I.toSet, Vhat x' y = {f x'}) {x : EReal} (hx : x ∈ I.toSet)
    {c : EReal} (hc : c ∈ Vhat x y) {x₂ : EReal} (hx₂ : x₂ ∈ I.toSet) (h₂ : f x₂ ≤ f x) :
    ∃ c₂ ∈ Vhat x₂ y, c₂ ≤ c := by
  rw [hV x hx, Finset.mem_singleton] at hc
  exact ⟨f x₂, by rw [hV x₂ hx₂]; exact Finset.mem_singleton_self _, by rw [hc]; exact h₂⟩

/-- **Bracketing in the base**: on the admissible domain, a value of `𝒱̂` at `(x, y)` is dominated
by a value at `(x₁, y)` and dominates a value at `(x₂, y)`, for critical bases `x₁, x₂`. -/
theorem base_brackets {I E : IntervalNumber} (h : Admissible I E) {x y c : EReal}
    (hx : x ∈ I.toSet) (hy : y ∈ E.toSet) (hc : c ∈ Vhat x y) :
    ∃ x₁ ∈ xcand I, ∃ x₂ ∈ xcand I, ∃ c₁ ∈ Vhat x₁ y, ∃ c₂ ∈ Vhat x₂ y, c ≤ c₁ ∧ c₂ ≤ c := by
  have hxlo : I.lo ≤ x := (Set.mem_Icc.mp hx).1
  have hxhi : x ≤ I.hi := (Set.mem_Icc.mp hx).2
  have hv : ∀ x' ∈ I.toSet, (Vhat x' y).Nonempty := fun x' hx' =>
    Vhat_nonempty_of_admissible h hx' hy
  have finish (x₁ : EReal) (hx₁ : x₁ ∈ xcand I) (x₂ : EReal) (hx₂ : x₂ ∈ xcand I)
      (p : ∃ c₁ ∈ Vhat x₁ y, c ≤ c₁) (q : ∃ c₂ ∈ Vhat x₂ y, c₂ ≤ c) :
      ∃ x₁ ∈ xcand I, ∃ x₂ ∈ xcand I, ∃ c₁ ∈ Vhat x₁ y, ∃ c₂ ∈ Vhat x₂ y, c ≤ c₁ ∧ c₂ ≤ c :=
    ⟨x₁, hx₁, x₂, hx₂, p.choose, p.choose_spec.1, q.choose, q.choose_spec.1, p.choose_spec.2,
      q.choose_spec.2⟩
  -- an increasing value map: the upper bound is at `I.hi`, the lower bound at `I.lo`
  have incr_hi (H : ∀ x' ∈ I.toSet, x < x' → ∀ c' ∈ Vhat x y, ∀ c'' ∈ Vhat x' y, c' ≤ c'') :
      ∃ c₁ ∈ Vhat I.hi y, c ≤ c₁ := by
    by_cases hxh : x = I.hi
    · exact ⟨c, by rw [← hxh]; exact hc, le_rfl⟩
    · obtain ⟨c'', hc''⟩ := hv I.hi (hi_mem_toSet I)
      exact ⟨c'', hc'', H I.hi (hi_mem_toSet I) (lt_of_le_of_ne hxhi hxh) c hc c'' hc''⟩
  have incr_lo (H : ∀ x' ∈ I.toSet, I.lo < x' → ∀ c' ∈ Vhat I.lo y, ∀ c'' ∈ Vhat x' y, c' ≤ c'') :
      ∃ c₂ ∈ Vhat I.lo y, c₂ ≤ c := by
    by_cases hxl : x = I.lo
    · exact ⟨c, by rw [← hxl]; exact hc, le_rfl⟩
    · obtain ⟨c', hc'⟩ := hv I.lo (lo_mem_toSet I)
      exact ⟨c', hc', H x hx (lt_of_le_of_ne hxlo (fun h1 => hxl h1.symm)) c' hc' c hc⟩
  -- a decreasing value map: the upper bound is at `I.lo`, the lower bound at `I.hi`
  have decr_lo (H : ∀ x' ∈ I.toSet, I.lo < x' → ∀ c' ∈ Vhat x' y, ∀ c'' ∈ Vhat I.lo y, c' ≤ c'') :
      ∃ c₁ ∈ Vhat I.lo y, c ≤ c₁ := by
    by_cases hxl : x = I.lo
    · exact ⟨c, by rw [← hxl]; exact hc, le_rfl⟩
    · obtain ⟨c'', hc''⟩ := hv I.lo (lo_mem_toSet I)
      exact ⟨c'', hc'', H x hx (lt_of_le_of_ne hxlo (fun h1 => hxl h1.symm)) c hc c'' hc''⟩
  have decr_hi (H : ∀ x' ∈ I.toSet, x' < I.hi → ∀ c' ∈ Vhat x' y, ∀ c'' ∈ Vhat I.hi y, c'' ≤ c') :
      ∃ c₂ ∈ Vhat I.hi y, c₂ ≤ c := by
    by_cases hxh : x = I.hi
    · exact ⟨c, by rw [← hxh]; exact hc, le_rfl⟩
    · obtain ⟨c', hc'⟩ := hv I.hi (hi_mem_toSet I)
      exact ⟨c', hc', H x hx (lt_of_le_of_ne hxhi hxh) c hc c' hc'⟩
  by_cases hy0 : y = 0
  · subst hy0
    exact zero_brackets hx hc
  -- the lower endpoint of `I` tells the cases of the admissible domain apart
  by_cases hI : 0 ≤ I.lo
  · rcases lt_or_gt_of_ne hy0 with hyn | hyp
    · -- a negative exponent: the bases are positive (cases (i) and (iv))
      have hlopos : 0 < I.lo := by
        rcases h with hi | ⟨-, hy0'⟩ | ⟨hpt, n, hn⟩ | ⟨-, -, -, -, h0I⟩
        · exact hi
        · exact absurd (hy0'.trans (Set.mem_Icc.mp hy).1) (not_le.mpr hyn)
        · exact absurd (show 0 ≤ y from by
            rw [eq_lo_of_hi_eq_lo hpt hy, hn]
            have hnn : (0 : EReal) ≤ ((n : ℝ) : EReal) := by
              exact_mod_cast (Nat.zero_le n)
            rw [nat_coe] at hnn
            exact hnn) (not_le.mpr hyn)
        · exact lt_of_le_of_ne hI (fun h0 => h0I (h0 ▸ lo_mem_toSet I))
      exact finish I.lo (lo_mem_xcand I) I.hi (hi_mem_xcand I)
        (decr_lo fun x' hx' hlt c' hc' c'' hc'' =>
          Vhat_le_Vhat_of_lt_base_of_neg hyn hlopos hlt hc' hc'')
        (decr_hi fun x' hx' hlt c' hc' c'' hc'' =>
          Vhat_le_Vhat_of_lt_base_of_neg hyn (lt_of_lt_of_le hlopos (Set.mem_Icc.mp hx').1) hlt
            hc'' hc')
    · -- a positive exponent
      exact finish I.hi (hi_mem_xcand I) I.lo (lo_mem_xcand I)
        (incr_hi fun x' hx' hlt c' hc' c'' hc'' =>
          Vhat_le_Vhat_of_lt_base_of_pos hyp (hI.trans hxlo) hlt hc' hc'')
        (incr_lo fun x' hx' hlt c' hc' c'' hc'' =>
          Vhat_le_Vhat_of_lt_base_of_pos hyp hI hlt hc' hc'')
  · -- a negative lower endpoint: `E` is a point (cases (iii) and (iv))
    have hlt0 : I.lo < 0 := lt_of_not_ge hI
    rcases h with hi | ⟨hlo0, -⟩ | ⟨hpt, n, hn⟩ | ⟨hpt, n, hn, hnE, h0I⟩
    · exact absurd hi (not_lt_of_ge hlt0.le)
    · exact absurd hlo0 hI
    · -- a natural point exponent `{n}`
      have hy1 : y = ((n : ℝ) : EReal) := by
        rw [eq_lo_of_hi_eq_lo hpt hy, hn, nat_coe]
      by_cases hn0 : n = 0
      · subst n
        rw [hy1, Nat.cast_zero, zero_coe] at hc
        have hy0 : y = 0 := hy1.trans (by rw [Nat.cast_zero, zero_coe])
        subst hy0
        exact zero_brackets hx hc
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        subst n
        rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
        · -- an even exponent: decreasing up to `0`, increasing from `0`
          have hev : Even (k + 1) := ⟨m, by omega⟩
          have hV : ∀ x' ∈ I.toSet, Vhat x' y = {powk (k + 1) x'} := fun x' _ => by
            rw [hy1]
            exact Vhat_coe_nat (Nat.succ_pos k) x'
          by_cases h0I : (0 : EReal) ∈ I.toSet
          · by_cases hx0 : x ≤ 0
            · exact finish I.lo (lo_mem_xcand I) 0 (zero_mem_xcand h0I)
                (le_of_mem_singleton hV hx hc (lo_mem_toSet I)
                  (powk_anti_of_nonpos hev hx0 hxlo))
                (ge_of_mem_singleton hV hx hc h0I (by
                  rw [powk_zero (Nat.succ_pos k)]
                  exact powk_nonneg hev x))
            · exact finish I.hi (hi_mem_xcand I) 0 (zero_mem_xcand h0I)
                (le_of_mem_singleton hV hx hc (hi_mem_toSet I)
                  (powk_mono_of_nonneg _ (not_le.mp hx0).le hxhi))
                (ge_of_mem_singleton hV hx hc h0I (by
                  rw [powk_zero (Nat.succ_pos k)]
                  exact powk_nonneg hev x))
          · -- `0 ∉ I`: `I` is negative, and the power is decreasing on it
            have hhi0 : I.hi < 0 := hi_lt_zero_of_lo_lt_zero hlt0 h0I
            exact finish I.lo (lo_mem_xcand I) I.hi (hi_mem_xcand I)
              (le_of_mem_singleton hV hx hc (lo_mem_toSet I)
                (powk_anti_of_nonpos hev (lt_of_le_of_lt hxhi hhi0).le hxlo))
              (ge_of_mem_singleton hV hx hc (hi_mem_toSet I)
                (powk_anti_of_nonpos hev hhi0.le hxhi))
        · -- an odd exponent: increasing on all of `I`
          have hodd : Odd (k + 1) := ⟨m, hm⟩
          have hV : ∀ x' ∈ I.toSet, Vhat x' y = {powk (k + 1) x'} := fun x' _ => by
            rw [hy1]
            exact Vhat_coe_nat (Nat.succ_pos k) x'
          exact finish I.hi (hi_mem_xcand I) I.lo (lo_mem_xcand I)
            (le_of_mem_singleton hV hx hc (hi_mem_toSet I) (powk_mono_odd hodd hxhi))
            (ge_of_mem_singleton hV hx hc (lo_mem_toSet I) (powk_mono_odd hodd hxlo))
    · -- a negative integer point exponent `{n}`
      have hhi0 : I.hi < 0 := hi_lt_zero_of_lo_lt_zero hlt0 h0I
      have hnn : n < 0 := by exact_mod_cast hn
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
          (show (-n).toNat ≠ 0 from fun h0 => by
            have h1 : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hnn.le)
            rw [h0] at h1
            norm_num at h1
            linarith)
        refine ⟨k, ?_⟩
        have h1 : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hnn.le)
        rw [hk] at h1
        push_cast at h1
        linarith
      have hy2 : y = ((n : ℝ) : EReal) := by rw [eq_lo_of_hi_eq_lo hpt hy, hnE]
      have hV : ∀ x' ∈ I.toSet, Vhat x' y = {powi n x'} := fun x' hx' => by
        rw [hy2]
        exact Vhat_coe_neg hnn (fun h0 => h0I (h0 ▸ hx'))
      subst hm
      have hxlt : x < 0 := lt_of_le_of_lt hxhi hhi0
      rcases Nat.even_or_odd' (m + 1) with ⟨j, hj | hj⟩
      · -- an even exponent: increasing on the negative bases
        have heven : Even (m + 1) := ⟨j, by omega⟩
        exact finish I.hi (hi_mem_xcand I) I.lo (lo_mem_xcand I)
          (le_of_mem_singleton hV hx hc (hi_mem_toSet I)
            (powi_mono_of_neg_even heven hhi0 hxhi))
          (ge_of_mem_singleton hV hx hc (lo_mem_toSet I)
            (powi_mono_of_neg_even heven hxlt hxlo))
      · -- an odd exponent: decreasing on the negative bases
        have hodd : Odd (m + 1) := ⟨j, by omega⟩
        exact finish I.lo (lo_mem_xcand I) I.hi (hi_mem_xcand I)
          (le_of_mem_singleton hV hx hc (lo_mem_toSet I)
            (powi_anti_of_neg_odd hodd hxlt hxlo))
          (ge_of_mem_singleton hV hx hc (hi_mem_toSet I)
            (powi_anti_of_neg_odd hodd hhi0 hxhi))

/-! ### Bracketing in the exponent -/

theorem Vhat_zero_top : Vhat (0 : EReal) ⊤ = {0} := by
  have hz : ((0 : ℝ) : EReal) = (0 : EReal) := zero_coe
  rw [← hz]
  exact Vhat_coe_top_of_lt_one (le_refl (0 : ℝ)) (by norm_num)

/-- At the base `0`, a nonnegative exponent has the value `0`. -/
theorem zero_mem_Vhat_zero_of_nonneg {y' : EReal} (hy'0 : (0 : EReal) ≤ y') :
    0 ∈ Vhat (0 : EReal) y' := by
  induction y' using EReal.rec with
  | bot =>
    rw [← zero_coe] at hy'0
    exact absurd hy'0 (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe e =>
    by_cases he0 : e = 0
    · subst he0
      have hz : ((0 : ℝ) : EReal) = (0 : EReal) := zero_coe
      rw [hz, Vhat_zero_zero]
      simp
    · rw [Vhat_zero_coe_of_pos (lt_of_le_of_ne (by exact_mod_cast hy'0) (fun h0 => he0 h0.symm))]
      simp
  | top =>
    rw [Vhat_zero_top]
    simp

/-- At the base `0`, a positive exponent has the value `0`. -/
theorem eq_zero_of_mem_Vhat_zero_of_pos {y' : EReal} (hy' : (0 : EReal) < y') {c' : EReal}
    (hc' : c' ∈ Vhat (0 : EReal) y') : c' = 0 := by
  induction y' using EReal.rec with
  | bot => exact absurd hy' (by simp)
  | coe e =>
    rw [Vhat_zero_coe_of_pos (by exact_mod_cast hy'), Finset.mem_singleton] at hc'
    exact hc'
  | top =>
    rw [Vhat_zero_top, Finset.mem_singleton] at hc'
    exact hc'

theorem top_mem_Vhat_top_of_pos {y' : EReal} (hy' : (0 : EReal) < y') : ⊤ ∈ Vhat ⊤ y' := by
  induction y' using EReal.rec with
  | bot => exact absurd hy' (by simp)
  | coe e =>
    rw [Vhat_top_coe_of_pos (by exact_mod_cast hy')]
    simp
  | top =>
    rw [Vhat_top_top]
    simp

theorem eq_top_of_mem_Vhat_top_of_pos {y' : EReal} (hy' : (0 : EReal) < y') {c' : EReal}
    (hc' : c' ∈ Vhat ⊤ y') : c' = ⊤ := by
  induction y' using EReal.rec with
  | bot => exact absurd hy' (by simp)
  | coe e =>
    rw [Vhat_top_coe_of_pos (by exact_mod_cast hy'), Finset.mem_singleton] at hc'
    exact hc'
  | top =>
    rw [Vhat_top_top, Finset.mem_singleton] at hc'
    exact hc'

theorem zero_mem_Vhat_top_of_neg {y' : EReal} (hy' : y' < (0 : EReal)) : 0 ∈ Vhat ⊤ y' := by
  induction y' using EReal.rec with
  | bot =>
    rw [Vhat_top_bot]
    simp
  | coe e =>
    rw [Vhat_top_coe_of_neg (by exact_mod_cast hy')]
    simp
  | top => exact absurd hy' (by simp)

theorem eq_zero_of_mem_Vhat_top_of_neg {y' : EReal} (hy' : y' < (0 : EReal)) {c' : EReal}
    (hc' : c' ∈ Vhat ⊤ y') : c' = 0 := by
  induction y' using EReal.rec with
  | bot =>
    rw [Vhat_top_bot, Finset.mem_singleton] at hc'
    exact hc'
  | coe e =>
    rw [Vhat_top_coe_of_neg (by exact_mod_cast hy'), Finset.mem_singleton] at hc'
    exact hc'
  | top => exact absurd hy' (by simp)

/-- At the base `1`, every real exponent has the value `1`. -/
theorem Vhat_coe_one_coe (e : ℝ) : Vhat ((1 : ℝ) : EReal) ((e : ℝ) : EReal) = {1} := by
  rw [Vhat_coe_coe_of_pos one_pos, Real.one_rpow, ← one_coe]

theorem exists_ge_one_mem_Vhat_coe_one (y' : EReal) :
    ∃ c' ∈ Vhat ((1 : ℝ) : EReal) y', 1 ≤ c' := by
  induction y' using EReal.rec with
  | bot => exact ⟨⊤, by rw [Vhat_coe_one_bot]; simp, le_top⟩
  | coe e => exact ⟨1, by rw [Vhat_coe_one_coe]; simp, le_rfl⟩
  | top => exact ⟨⊤, by rw [Vhat_coe_one_top]; simp, le_top⟩

theorem exists_le_one_mem_Vhat_coe_one (y' : EReal) :
    ∃ c' ∈ Vhat ((1 : ℝ) : EReal) y', c' ≤ 1 := by
  induction y' using EReal.rec with
  | bot => exact ⟨0, by rw [Vhat_coe_one_bot]; simp, by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)⟩
  | coe e => exact ⟨1, by rw [Vhat_coe_one_coe]; simp, le_rfl⟩
  | top => exact ⟨0, by rw [Vhat_coe_one_top]; simp, by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)⟩

/-- An infinite point of `E` is a critical exponent. -/
theorem top_mem_ycand_of_mem {E : IntervalNumber} {y : EReal} (hy : y ∈ E.toSet)
    (hy' : y = ⊤) : y ∈ ycand E := by
  have hhi : E.hi = ⊤ := top_le_iff.mp (by rw [← hy']; exact (Set.mem_Icc.mp hy).2)
  rw [hy', ← hhi]
  exact hi_mem_ycand E

theorem bot_mem_ycand_of_mem {E : IntervalNumber} {y : EReal} (hy : y ∈ E.toSet)
    (hy' : y = ⊥) : y ∈ ycand E := by
  have hlo : E.lo = ⊥ := le_bot_iff.mp (by rw [← hy']; exact (Set.mem_Icc.mp hy).1)
  rw [hy', ← hlo]
  exact lo_mem_ycand E

/-- **Bracketing in the exponent** at a nonnegative base of `I`: a value at `(x, y)` is dominated
by a value at `(x, y₁)` and dominates a value at `(x, y₂)`, for critical exponents `y₁, y₂`. -/
theorem exp_brackets {I E : IntervalNumber} (h : Admissible I E) {x y c : EReal}
    (hx : x ∈ I.toSet) (hx0 : 0 ≤ x) (hy : y ∈ E.toSet) (hc : c ∈ Vhat x y) :
    ∃ y₁ ∈ ycand E, ∃ y₂ ∈ ycand E, ∃ c₁ ∈ Vhat x y₁, ∃ c₂ ∈ Vhat x y₂, c ≤ c₁ ∧ c₂ ≤ c := by
  have hylo : E.lo ≤ y := (Set.mem_Icc.mp hy).1
  have hyhi : y ≤ E.hi := (Set.mem_Icc.mp hy).2
  have hv : ∀ y' ∈ E.toSet, ∃ d : EReal, d ∈ Vhat x y' := fun y' hy' =>
    Finset.Nonempty.exists_mem (Vhat_nonempty_of_admissible h hx hy')
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨0, zero_mem_ycand hy, 0, zero_mem_ycand hy, c, hc, c, hc, le_rfl, le_rfl⟩
  have finish (y₁ : EReal) (hy₁ : y₁ ∈ ycand E) (y₂ : EReal) (hy₂ : y₂ ∈ ycand E)
      (p : ∃ c₁ ∈ Vhat x y₁, c ≤ c₁) (q : ∃ c₂ ∈ Vhat x y₂, c₂ ≤ c) :
      ∃ y₁ ∈ ycand E, ∃ y₂ ∈ ycand E, ∃ c₁ ∈ Vhat x y₁, ∃ c₂ ∈ Vhat x y₂, c ≤ c₁ ∧ c₂ ≤ c :=
    ⟨y₁, hy₁, y₂, hy₂, p.choose, p.choose_spec.1, q.choose, q.choose_spec.1, p.choose_spec.2,
      q.choose_spec.2⟩
  induction x using EReal.rec with
  | bot => exact absurd hx0 (by simp)
  | top =>
    by_cases hyp : (0 : EReal) < y
    · -- the value is `⊤`, and so is the value at `E.hi`
      have hc' : c = ⊤ := eq_top_of_mem_Vhat_top_of_pos hyp hc
      subst hc'
      have htop : ⊤ ∈ Vhat ⊤ E.hi := top_mem_Vhat_top_of_pos (lt_of_lt_of_le hyp hyhi)
      exact finish E.hi (hi_mem_ycand E) E.hi (hi_mem_ycand E) ⟨⊤, htop, le_rfl⟩ ⟨⊤, htop, le_rfl⟩
    · -- the value is `0`, and so is the value at `E.lo`
      have hyn : y < 0 := lt_of_le_of_ne (not_lt.mp hyp) hy0
      have hc' : c = 0 := eq_zero_of_mem_Vhat_top_of_neg hyn hc
      subst hc'
      have hzero : 0 ∈ Vhat ⊤ E.lo := zero_mem_Vhat_top_of_neg (hylo.trans_lt hyn)
      exact finish E.lo (lo_mem_ycand E) E.lo (lo_mem_ycand E) ⟨0, hzero, le_rfl⟩ ⟨0, hzero, le_rfl⟩
  | coe r =>
    by_cases hr0 : r = 0
    · subst hr0
      rw [zero_coe] at hx hc
      -- with the base `0` in `I`, admissibility forces `0 < y` and `0 ≤ E.lo`
      have hyp : (0 : EReal) < y := by
        rcases h with hi | ⟨-, hy0'⟩ | ⟨hpt, n, hn⟩ | ⟨-, -, -, -, h0I⟩
        · exact absurd hi (not_lt_of_ge (Set.mem_Icc.mp hx).1)
        · exact lt_of_le_of_ne (hy0'.trans hylo) (show y ≠ 0 from hy0).symm
        · exact lt_of_le_of_ne (show 0 ≤ y from by
            rw [eq_lo_of_hi_eq_lo hpt hy, hn]
            have hnn : (0 : EReal) ≤ ((n : ℝ) : EReal) := by
              exact_mod_cast (Nat.zero_le n)
            rw [nat_coe] at hnn
            exact hnn) (show y ≠ 0 from hy0).symm
        · exact absurd hx h0I
      have hE0 : (0 : EReal) ≤ E.lo := by
        rcases h with hi | ⟨-, hy0'⟩ | ⟨hpt, n, hn⟩ | ⟨-, -, -, -, h0I⟩
        · exact absurd hi (not_lt_of_ge (Set.mem_Icc.mp hx).1)
        · exact hy0'
        · rw [hn]
          have hnn : (0 : EReal) ≤ ((n : ℝ) : EReal) := by
            exact_mod_cast (Nat.zero_le n)
          rw [nat_coe] at hnn
          exact hnn
        · exact absurd hx h0I
      have hc' : c = 0 := eq_zero_of_mem_Vhat_zero_of_pos hyp hc
      subst hc'
      have hzero : 0 ∈ Vhat (0 : EReal) E.lo := zero_mem_Vhat_zero_of_nonneg hE0
      exact finish E.lo (lo_mem_ycand E) E.lo (lo_mem_ycand E) ⟨0, hzero, le_rfl⟩ ⟨0, hzero, le_rfl⟩
    by_cases hr1 : r = 1
    · subst hr1
      by_cases hyinf : y = ⊤ ∨ y = ⊥
      · -- an infinite exponent is a critical exponent: bracket by itself
        have hmem : y ∈ ycand E := by
          rcases hyinf with hyinf | hyinf
          · exact top_mem_ycand_of_mem hy hyinf
          · exact bot_mem_ycand_of_mem hy hyinf
        exact finish y hmem y hmem ⟨c, hc, le_rfl⟩ ⟨c, hc, le_rfl⟩
      · -- a real exponent: the value is `1`
        induction y using EReal.rec with
        | bot => exact absurd (Or.inr rfl) hyinf
        | top => exact absurd (Or.inl rfl) hyinf
        | coe e =>
          rw [Vhat_coe_one_coe, Finset.mem_singleton] at hc
          subst hc
          exact finish E.lo (lo_mem_ycand E) E.lo (lo_mem_ycand E)
            (exists_ge_one_mem_Vhat_coe_one E.lo) (exists_le_one_mem_Vhat_coe_one E.lo)
    by_cases hr : r < 1
    · -- `0 < r < 1`: decreasing in the exponent
      have hrp : 0 < r := lt_of_le_of_ne (by exact_mod_cast hx0) (show r ≠ 0 from hr0).symm
      have up_lo : ∃ c₁ ∈ Vhat ((r : ℝ) : EReal) E.lo, c ≤ c₁ := by
        by_cases hyl : y = E.lo
        · exact ⟨c, by rw [← hyl]; exact hc, le_rfl⟩
        · obtain ⟨d, hd⟩ := hv E.lo (lo_mem_toSet E)
          exact ⟨d, hd, Vhat_le_Vhat_coe_of_lt_exp_of_lt_one hrp hr
            (lt_of_le_of_ne hylo (fun h1 => hyl h1.symm)) hd hc⟩
      have lo_hi : ∃ c₂ ∈ Vhat ((r : ℝ) : EReal) E.hi, c₂ ≤ c := by
        by_cases hyh : y = E.hi
        · exact ⟨c, by rw [← hyh]; exact hc, le_rfl⟩
        · obtain ⟨d, hd⟩ := hv E.hi (hi_mem_toSet E)
          exact ⟨d, hd, Vhat_le_Vhat_coe_of_lt_exp_of_lt_one hrp hr
            (lt_of_le_of_ne hyhi hyh) hc hd⟩
      exact finish E.lo (lo_mem_ycand E) E.hi (hi_mem_ycand E) up_lo lo_hi
    · -- `r > 1`: increasing in the exponent
      have hgt : 1 < r := lt_of_le_of_ne (not_lt.mp hr) (fun h1 => hr1 h1.symm)
      have up_hi : ∃ c₁ ∈ Vhat ((r : ℝ) : EReal) E.hi, c ≤ c₁ := by
        by_cases hyh : y = E.hi
        · exact ⟨c, by rw [← hyh]; exact hc, le_rfl⟩
        · obtain ⟨d, hd⟩ := hv E.hi (hi_mem_toSet E)
          exact ⟨d, hd, Vhat_le_Vhat_coe_of_lt_exp_of_one_lt hgt
            (lt_of_le_of_ne hyhi hyh) hc hd⟩
      have lo_lo : ∃ c₂ ∈ Vhat ((r : ℝ) : EReal) E.lo, c₂ ≤ c := by
        by_cases hyl : y = E.lo
        · exact ⟨c, by rw [← hyl]; exact hc, le_rfl⟩
        · obtain ⟨d, hd⟩ := hv E.lo (lo_mem_toSet E)
          exact ⟨d, hd, Vhat_le_Vhat_coe_of_lt_exp_of_one_lt hgt
            (lt_of_le_of_ne hylo (fun h1 => hyl h1.symm)) hd hc⟩
      exact finish E.hi (hi_mem_ycand E) E.lo (lo_mem_ycand E) up_hi lo_lo

/-! ### Attainment and the corner formula -/

/-- **Bracketing by critical values**: on the admissible domain, every value of `𝒱̂` at a point of
`I × E` is dominated by a critical value and dominates one. -/
theorem bracketed {I E : IntervalNumber} (h : Admissible I E) {x y c : EReal}
    (hx : x ∈ I.toSet) (hy : y ∈ E.toSet) (hc : c ∈ Vhat x y) :
    (∃ d ∈ candPow I E, c ≤ d) ∧ (∃ d ∈ candPow I E, d ≤ c) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, c₁, hc₁, c₂, hc₂, hle1, hle2⟩ := base_brackets h hx hy hc
  have exp : ∀ x' ∈ I.toSet, ∀ c' ∈ Vhat x' y,
      (∃ y' ∈ ycand E, ∃ d ∈ Vhat x' y', c' ≤ d) ∧ (∃ y' ∈ ycand E, ∃ d ∈ Vhat x' y', d ≤ c') := by
    intro x' hx' c' hc'
    by_cases hI : 0 ≤ I.lo
    · obtain ⟨y₁, hy₁, y₂, hy₂, d₁, hd₁, d₂, hd₂, hle1', hle2'⟩ :=
        exp_brackets h hx' (hI.trans (Set.mem_Icc.mp hx').1) hy hc'
      exact ⟨⟨y₁, hy₁, d₁, hd₁, hle1'⟩, ⟨y₂, hy₂, d₂, hd₂, hle2'⟩⟩
    · -- `I.lo < 0`: `E` is a point, so `y` is a critical exponent
      have hpt : E.lo = E.hi := by
        rcases h with hi | ⟨hlo0, -⟩ | ⟨hpt, -⟩ | ⟨hpt, -⟩
        · exact absurd hi (not_lt_of_ge (lt_of_not_ge hI).le)
        · exact absurd hlo0 hI
        · exact hpt
        · exact hpt
      have hyc : y ∈ ycand E := by rw [eq_lo_of_hi_eq_lo hpt hy]; exact lo_mem_ycand E
      exact ⟨⟨y, hyc, c', hc', le_rfl⟩, ⟨y, hyc, c', hc', le_rfl⟩⟩
  obtain ⟨⟨y₁, hy₁, d₁, hd₁, hle1'⟩, -⟩ := exp x₁ (mem_toSet_of_mem_xcand hx₁) c₁ hc₁
  obtain ⟨-, y₂, hy₂, d₂, hd₂, hle2'⟩ := exp x₂ (mem_toSet_of_mem_xcand hx₂) c₂ hc₂
  exact ⟨⟨d₁, mem_candPow_iff.mpr ⟨x₁, hx₁, y₁, hy₁, hd₁⟩, hle1.trans hle1'⟩,
    ⟨d₂, mem_candPow_iff.mpr ⟨x₂, hx₂, y₂, hy₂, hd₂⟩, hle2'.trans hle2⟩⟩

/-- **Paper Proposition 4.8 (corner formula and attainment)**: on the admissible domain, `I ^ E`
is the hull of the values of `𝒱̂` at the critical pairs. -/
theorem pow_eq_hullSet_candPow {I E : IntervalNumber} (h : Admissible I E) :
    pow I E = hullSet (candPow I E) := by
  have hne : (imageWith Vhat I E).Nonempty := imageWith_pow_nonempty h
  have hcne : (candPow I E).Nonempty := candPow_nonempty h
  have hbr : ∀ v ∈ imageWith Vhat I E,
      (∃ d ∈ candPow I E, d ≤ v) ∧ (∃ d ∈ candPow I E, v ≤ d) := by
    intro v hv
    obtain ⟨x, hx, hv'⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨y, hy, hmem⟩ := Set.mem_iUnion₂.mp hv'
    rw [Finset.mem_coe] at hmem
    exact (bracketed h hx hy hmem).symm
  obtain ⟨hinf, hsup⟩ :=
    sInf_eq_sInf_of_brackets (candPow_subset) (fun v hv => (hbr v hv).1) (fun v hv => (hbr v hv).2)
  have hinf_mem : (candPow I E).inf id ∈ candPow I E := by
    have hmem := Finset.inf_mem_of_nonempty (f := id) hcne
    rw [← Finset.coe_image] at hmem
    obtain ⟨x, hx, hxid⟩ := Finset.mem_image.mp hmem
    rw [← hxid]
    exact hx
  have hsup_mem : (candPow I E).sup id ∈ candPow I E := by
    have hmem := Finset.sup_mem_of_nonempty (f := id) hcne
    rw [← Finset.coe_image] at hmem
    obtain ⟨x, hx, hxid⟩ := Finset.mem_image.mp hmem
    rw [← hxid]
    exact hx
  rw [pow_of_admissible h, hullSet, dite_eq_left hne]
  have h2 := hullSet_eq (S := (candPow I E : Set EReal)) hcne (sInf_le_sSup hne)
    (by rw [hinf]; exact Finset.mem_coe.mpr hinf_mem)
    (by rw [hsup]; exact Finset.mem_coe.mpr hsup_mem)
    (fun d hd => by rw [hinf]; exact Finset.inf_le (f := id) (Finset.mem_coe.mp hd))
    (fun d hd => by rw [hsup]; exact Finset.le_sup (f := id) (Finset.mem_coe.mp hd))
  rw [h2]

/-- **Paper Proposition 4.8 (attainment)**: the endpoints of `I ^ E` are values of `𝒱̂` at
critical pairs. -/
theorem pow_endpoints_mem {I E : IntervalNumber} (h : Admissible I E) {R : IntervalNumber}
    (hR : pow I E = some R) :
    ∃ x₁ ∈ xcand I, ∃ y₁ ∈ ycand E, R.lo ∈ Vhat x₁ y₁ ∧
      ∃ x₂ ∈ xcand I, ∃ y₂ ∈ ycand E, R.hi ∈ Vhat x₂ y₂ := by
  have hcne : (candPow I E).Nonempty := candPow_nonempty h
  have h1 : hullSet (candPow I E) = some R := by rw [← pow_eq_hullSet_candPow h, hR]
  have hlo : R.lo = sInf (candPow I E : Set EReal) := hullSet_lo h1 hcne
  have hhi : R.hi = sSup (candPow I E : Set EReal) := hullSet_hi h1 hcne
  have hmem_lo := Finset.inf_mem_of_nonempty (f := id) hcne
  have hmem_hi := Finset.sup_mem_of_nonempty (f := id) hcne
  rw [← Finset.coe_image] at hmem_lo hmem_hi
  obtain ⟨x, hx, hxid⟩ := Finset.mem_image.mp hmem_lo
  obtain ⟨x', hx', hx'id⟩ := Finset.mem_image.mp hmem_hi
  obtain ⟨x₁, hx₁, y₁, hy₁, hmem⟩ := mem_candPow_iff.mp (Finset.mem_coe.mp hx)
  obtain ⟨x₂, hx₂, y₂, hy₂, hmem'⟩ := mem_candPow_iff.mp (Finset.mem_coe.mp hx')
  refine ⟨x₁, hx₁, y₁, hy₁, ?_, x₂, hx₂, y₂, hy₂, ?_⟩
  · rw [hlo, ← Finset.inf_id_eq_sInf, ← hxid]
    exact hmem
  · rw [hhi, ← Finset.sup_id_eq_sSup, ← hx'id]
    exact hmem'

end IntervalNumber

end
