module

public import IntervalNumbers.Limits
public import IntervalNumbers.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

/-!
# The classical indeterminate forms as limit sets (paper §4.7, §6.3, §6.4)

For each classical indeterminate form, this file defines the set of limits of the sequences that
fit the form and proves that this set is exactly the interval the paper assigns to it (paper
Theorem 6.1). Together with `Limits.lean` (the two foundation rules, paper Proposition 3.5) this
is the precise content of the paper's claim that, for every single classical form, the assigned
intervals are the exact ranges of admissible limit values.

| Form | Limit set | Result |
| --- | --- | --- |
| `0 / 0` | `a n → 0`, `b n → 0`, `b n ≠ 0` eventually | `L = [-∞, ∞]` |
| `∞ - ∞` | `a n → ∞`, `b n → ∞` | `L = [-∞, ∞]` |
| `∞ / ∞`, `(-∞) / (-∞)` | both diverge with the stated signs | `L = [0, ∞]` |
| `(-∞) / ∞`, `∞ / (-∞)` | both diverge with the stated signs | `L = [-∞, 0]` |
| `0 ^ 0` | `a n → 0⁺`, `b n → 0` | `L = [0, ∞]` |
| `1 ^ ∞`, `1 ^ (-∞)` | `a n → 1`, `b n → ±∞` | `L = [0, ∞]` |
| `∞ ^ 0` | `a n → ∞`, `b n → 0` | `L = [0, ∞]` |
| `(-∞) ^ 0` | `a n → -∞`, integer `m n → 0` | `L = {1}` |

In each row the assigned interval is `Hull L`, and the paper's limit witnesses are instances of
the attainment proofs.

## Main declarations

* `IntervalNumber.LzeroDivZero`, `IntervalNumber.LtopSubTop`, `IntervalNumber.Ldiv`,
  `IntervalNumber.Lpow`, `IntervalNumber.LpowInt`: the limit sets;
* `IntervalNumber.LzeroDivZero_eq`, `IntervalNumber.LtopSubTop_eq`,
  `IntervalNumber.Ldiv_top_top_eq`, …, `IntervalNumber.Lpow_one_neg_top_eq`,
  `IntervalNumber.LpowInt_bot_zero_eq`: the equalities of the limit sets with intervals;
* `IntervalNumber.hullSet_LzeroDivZero`, `IntervalNumber.hullSet_Ldiv_top_bot`, …,
  `IntervalNumber.hullSet_Lpow_one_neg_top`, `IntervalNumber.hullSet_LpowInt_bot_zero`: the
  assigned interval is the hull of the limit set.
-/

open Filter Topology

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Limit sets -/

/-- The set of limits of `a n / b n` over real sequences with `a n → 0`, `b n → 0` and
`b n ≠ 0` eventually: the form `0 / 0`. -/
def LzeroDivZero : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, b n ≠ 0) ∧ Tendsto (fun n => ((a n / b n : ℝ) : EReal)) atTop (𝓝 l)}

/-- The set of limits of `a n - b n` over real sequences with `a n → ∞` and `b n → ∞`: the form
`∞ - ∞`. -/
def LtopSubTop : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    Tendsto (fun n => ((a n - b n : ℝ) : EReal)) atTop (𝓝 l)}

/-- The set of limits of `a n / b n` over real sequences with `a n → fa` and `b n → fb`, where
`fa`, `fb` are `atTop` (`∞`) or `atBot` (`-∞`): the four forms `±∞ / ±∞`. -/
def Ldiv (fa fb : Filter ℝ) : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, Tendsto a atTop fa ∧ Tendsto b atTop fb ∧
    Tendsto (fun n => ((a n / b n : ℝ) : EReal)) atTop (𝓝 l)}

/-- The set of limits of `a n ^ b n` over real sequences with `a n > 0` eventually, `a n → xa` and
`b n → fb`: the forms `0 ^ 0`, `1 ^ ±∞` and `∞ ^ 0`, with `xa` the limit of the base. -/
def Lpow (xa : Filter ℝ) (fb : Filter ℝ) : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, (∀ᶠ n in atTop, 0 < a n) ∧ Tendsto a atTop xa ∧ Tendsto b atTop fb ∧
    Tendsto (fun n => (((a n : ℝ) ^ (b n : ℝ) : ℝ) : EReal)) atTop (𝓝 l)}

/-- The set of limits of `a n ^ m n` over real sequences with `a n → fa` and integer sequences with
`m n → fb`: the form `x ^ y` at a base that need not be positive. A real power of a negative number
exists for integer exponents only (the table of defined powers), so the exponent is an integer
sequence; `(-∞) ^ 0` is the case `fa = atBot`, `fb = 𝓝 0`. -/
def LpowInt (fa : Filter ℝ) (fb : Filter ℤ) : Set EReal :=
  {l | ∃ a : ℕ → ℝ, ∃ m : ℕ → ℤ, Tendsto a atTop fa ∧ Tendsto m atTop fb ∧
    Tendsto (fun n => ((a n ^ (m n : ℤ) : ℝ) : EReal)) atTop (𝓝 l)}

/-! ### Tendencies of the witness sequences -/

theorem tendsto_add_two_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, M - 2 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (M - 2)
  filter_upwards [h2] with n hn
  linarith

theorem tendsto_sq_add_two_atTop : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, max 1 M - 2 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (max 1 M - 2)
  filter_upwards [h2] with n hn
  have hle : max 1 M ≤ (n : ℝ) + 2 := by linarith
  calc
    M ≤ max 1 M := le_max_right _ _
    _ ≤ (n : ℝ) + 2 := hle
    _ = ((n : ℝ) + 2) * 1 := (_root_.mul_one _).symm
    _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hle) (by positivity)
    _ = ((n : ℝ) + 2) ^ 2 := (_root_.pow_two _).symm

theorem tendsto_neg_sq_add_two_atBot :
    Tendsto (fun n : ℕ => -(((n : ℝ) + 2) ^ 2)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, -M ≤ ((n : ℝ) + 2) ^ 2 :=
    (tendsto_atTop.1 tendsto_sq_add_two_atTop) (-M)
  exact h2.mono fun n hn => by linarith

theorem tendsto_neg_add_two_atBot : Tendsto (fun n : ℕ => -((n : ℝ) + 2)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, -M - 2 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (-M - 2)
  filter_upwards [h2] with n hn
  linarith

theorem tendsto_log_add_two_atTop : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_add_two_atTop

theorem tendsto_sqrt_log_add_two_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n : ℝ) + 2))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_add_two_atTop

/-- `1 / √(log (n + 2)) → 0`. -/
theorem tendsto_inv_sqrt_log_add_two :
    Tendsto (fun n : ℕ => (Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_sqrt_log_add_two_atTop

/-- `-(1 / √(log (n + 2))) → 0`. -/
theorem tendsto_neg_inv_sqrt_log_add_two :
    Tendsto (fun n : ℕ => -(Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) atTop (𝓝 0) := by
  have h := tendsto_inv_sqrt_log_add_two.neg
  rwa [neg_zero] at h

/-- `log (n + 2) > 0`. -/
theorem log_add_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) :=
  Real.log_pos (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)

/-- `c / log (n + 2) → 0`. -/
theorem tendsto_div_log_add_two (c : ℝ) :
    Tendsto (fun n : ℕ => c * (Real.log ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (Real.log ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_add_two_atTop
  have h2 := h1.const_mul c
  rwa [mul_zero c] at h2

/-- `-(c / log (n + 2)) → 0`. -/
theorem tendsto_neg_div_log_add_two (c : ℝ) :
    Tendsto (fun n : ℕ => -(c * (Real.log ((n : ℝ) + 2))⁻¹)) atTop (𝓝 0) := by
  have h := (tendsto_div_log_add_two c).neg
  rwa [neg_zero] at h

theorem tendsto_coe_add_two_atTop :
    Tendsto (fun n : ℕ => (((n : ℝ) + 2 : ℝ) : EReal)) atTop (𝓝 ⊤) :=
  EReal.tendsto_coe_nhds_top_iff.2 tendsto_add_two_atTop

theorem tendsto_neg_inv_add_one : Tendsto (fun n : ℕ => -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
  have h := tendsto_inv_add_one.neg
  rwa [neg_zero] at h

/-- A sequence that agrees with a convergent one converges to the same limit. -/
theorem tendsto_coe_eq {f g : ℕ → ℝ} (h : ∀ n, f n = g n) {l : EReal}
    (hg : Tendsto (fun n => ((g n : ℝ) : EReal)) atTop (𝓝 l)) :
    Tendsto (fun n => ((f n : ℝ) : EReal)) atTop (𝓝 l) := by
  have h2 : (fun n => ((f n : ℝ) : EReal)) = fun n => ((g n : ℝ) : EReal) := by
    funext n
    rw [h n]
  rw [h2]
  exact hg

/-- A real sequence with constant value `c` tends to `c`. -/
theorem tendsto_coe_const (c : ℝ) :
    Tendsto (fun _ : ℕ => ((c : ℝ) : EReal)) atTop (𝓝 (c : EReal)) :=
  tendsto_const_nhds

theorem tendsto_neg_atBot {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => -f n) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have h2 : ∀ᶠ n in atTop, -M ≤ f n := (tendsto_atTop.1 h) (-M)
  exact h2.mono fun n hn => by linarith

theorem tendsto_neg_atTop {f : ℕ → ℝ} (h : Tendsto f atTop atBot) :
    Tendsto (fun n => -f n) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n in atTop, f n ≤ -M := (tendsto_atBot.1 h) (-M)
  exact h2.mono fun n hn => by linarith

theorem tendsto_add_const_atTop (c : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + 2) + c) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, M - c - 2 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (M - c - 2)
  filter_upwards [h2] with n hn
  linarith

theorem tendsto_sq_sub_add_two_atTop :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 2)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, max 1 (M + 1) - 2 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (max 1 (M + 1) - 2)
  filter_upwards [h2] with n hn
  have hle : max 1 (M + 1) ≤ (n : ℝ) + 2 := by linarith
  have hs : (n : ℝ) + 2 - 1 ≤ ((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 2) := by
    nlinarith [sq_nonneg ((n : ℝ) + 2 - 1)]
  have hm : M + 1 ≤ (n : ℝ) + 2 := le_trans (le_max_right _ _) hle
  linarith

theorem div_nonpos' {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) : a / b ≤ 0 := by
  have h : (0 : ℝ) ≤ a / (-b) := div_nonneg ha (neg_nonneg.mpr hb)
  rwa [div_neg, neg_nonneg] at h

/-- The hull of an interval is that interval. -/
theorem hullSet_Icc {a b : EReal} (hab : a ≤ b) : hullSet (Set.Icc a b) = some I[a, b] := by
  rw [ofPair_eq hab]
  exact hullSet_eq ⟨a, Set.mem_Icc.mpr ⟨le_rfl, hab⟩⟩ hab (Set.mem_Icc.mpr ⟨le_rfl, hab⟩)
    (Set.mem_Icc.mpr ⟨hab, le_rfl⟩) (fun c hc => (Set.mem_Icc.mp hc).1)
    (fun c hc => (Set.mem_Icc.mp hc).2)

/-! ### Membership in the limit sets -/

theorem mem_LzeroDivZero_of_tendsto {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, b n ≠ 0) {l : EReal}
    (h : Tendsto (fun n => ((a n / b n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ LzeroDivZero :=
  ⟨a, b, ha, hb, hne, h⟩

theorem mem_LtopSubTop_of_tendsto {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) {l : EReal}
    (h : Tendsto (fun n => ((a n - b n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ LtopSubTop :=
  ⟨a, b, ha, hb, h⟩

theorem mem_Ldiv_of_tendsto {fa fb : Filter ℝ} {a b : ℕ → ℝ} (ha : Tendsto a atTop fa)
    (hb : Tendsto b atTop fb) {l : EReal}
    (h : Tendsto (fun n => ((a n / b n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ Ldiv fa fb :=
  ⟨a, b, ha, hb, h⟩

theorem mem_Lpow_of_tendsto {xa fb : Filter ℝ} {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (ha' : Tendsto a atTop xa) (hb : Tendsto b atTop fb) {l : EReal}
    (h : Tendsto (fun n => (((a n : ℝ) ^ (b n : ℝ) : ℝ) : EReal)) atTop (𝓝 l)) :
    l ∈ Lpow xa fb :=
  ⟨a, b, ha, ha', hb, h⟩

/-! ### The form `0 / 0` -/

/-- **Paper Theorem 6.1.** The limits of `0 / 0` fill the whole extended line, which is the assigned interval. -/
theorem LzeroDivZero_eq : LzeroDivZero = Set.Icc ⊥ ⊤ := by
  refine subset_antisymm (fun l _ => Set.mem_Icc.mpr ⟨bot_le, le_top⟩) ?_
  rintro c -
  rcases eq_or_ne c ⊤ with rfl | hct
  · refine mem_LzeroDivZero_of_tendsto (a := fun n => ((n : ℝ) + 1)⁻¹)
      (b := fun n => (((n : ℝ) + 1) ^ 2)⁻¹) tendsto_inv_add_one
      (tendsto_inv_atTop_zero.comp tendsto_add_one_sq_atTop)
      (Eventually.of_forall fun n => by positivity) ?_
    exact tendsto_coe_eq (fun n => by field_simp) tendsto_coe_add_one_atTop
  · rcases eq_or_ne c ⊥ with rfl | hcb
    · refine mem_LzeroDivZero_of_tendsto (a := fun n => -(((n : ℝ) + 1)⁻¹))
        (b := fun n => (((n : ℝ) + 1) ^ 2)⁻¹) tendsto_neg_inv_add_one
        (tendsto_inv_atTop_zero.comp tendsto_add_one_sq_atTop)
        (Eventually.of_forall fun n => by positivity) ?_
      exact tendsto_coe_eq (fun n => by field_simp)
        (EReal.tendsto_coe_nhds_bot_iff.2 tendsto_neg_add_one_atBot)
    · lift c to ℝ using ⟨hct, hcb⟩
      refine mem_LzeroDivZero_of_tendsto (a := fun n => c * ((n : ℝ) + 1)⁻¹)
        (b := fun n => ((n : ℝ) + 1)⁻¹) (tendsto_const_mul_inv_add_one c) tendsto_inv_add_one
        (Eventually.of_forall fun n => by positivity) ?_
      exact tendsto_coe_eq (fun n => by field_simp) (tendsto_coe_const c)

/-- **`0 / 0`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_LzeroDivZero : hullSet LzeroDivZero = some (point 0 / point 0) := by
  rw [LzeroDivZero_eq, hullSet_Icc bot_le, zero_div_zero]
  simp only [EReal.neg_top]

/-! ### The form `∞ - ∞` -/

/-- **Paper Theorem 6.1.** The limits of `∞ - ∞` fill the whole extended line, which is the assigned interval. -/
theorem LtopSubTop_eq : LtopSubTop = Set.Icc ⊥ ⊤ := by
  refine subset_antisymm (fun l _ => Set.mem_Icc.mpr ⟨bot_le, le_top⟩) ?_
  rintro c -
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact mem_LtopSubTop_of_tendsto tendsto_sq_add_two_atTop tendsto_add_two_atTop
      (tendsto_coe_eq (fun n => by ring)
        (EReal.tendsto_coe_nhds_top_iff.2 tendsto_sq_sub_add_two_atTop))
  · rcases eq_or_ne c ⊥ with rfl | hcb
    · exact mem_LtopSubTop_of_tendsto tendsto_add_two_atTop tendsto_sq_add_two_atTop
        (tendsto_coe_eq (fun n => by ring)
          (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_neg_atBot tendsto_sq_sub_add_two_atTop)))
    · lift c to ℝ using ⟨hct, hcb⟩
      exact mem_LtopSubTop_of_tendsto (tendsto_add_const_atTop c) tendsto_add_two_atTop
        (tendsto_coe_eq (fun n => by ring) (tendsto_coe_const c))

/-- **`∞ - ∞`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_LtopSubTop : hullSet LtopSubTop = some (point ∞ - point ∞) := by
  rw [LtopSubTop_eq, hullSet_Icc bot_le, top_sub_top]
  simp only [EReal.neg_top]

/-! ### The forms `±∞ / ±∞` -/

theorem Ldiv_top_top_subset : Ldiv atTop atTop ⊆ Set.Icc 0 ⊤ := by
  rintro l ⟨a, b, ha, hb, h⟩
  refine ⟨ge_of_tendsto h ?_, le_top⟩
  have h1 : ∀ᶠ n in atTop, 1 ≤ a n := (tendsto_atTop.1 ha) 1
  have h2 : ∀ᶠ n in atTop, 1 ≤ b n := (tendsto_atTop.1 hb) 1
  filter_upwards [h1, h2] with n h1n h2n
  exact_mod_cast div_nonneg (zero_le_one.trans h1n) (zero_le_one.trans h2n)

theorem Ldiv_top_bot_subset : Ldiv atTop atBot ⊆ Set.Icc ⊥ 0 := by
  rintro l ⟨a, b, ha, hb, h⟩
  refine ⟨bot_le, le_of_tendsto h ?_⟩
  have h1 : ∀ᶠ n in atTop, 1 ≤ a n := (tendsto_atTop.1 ha) 1
  have h2 : ∀ᶠ n in atTop, b n ≤ -1 := (tendsto_atBot.1 hb) (-1)
  filter_upwards [h1, h2] with n h1n h2n
  exact_mod_cast div_nonpos' (zero_le_one.trans h1n) (h2n.trans (by norm_num))

/-- **Paper Theorem 6.1.** The limits of `∞ / ∞` fill `I[0, ∞]`: the quotient of two sequences diverging to `∞` is
eventually positive, and every value of `I[0, ∞]` is attained (`a n = c (n + 1)`, `b n = n + 1`,
and the witnesses `0` and `∞`). -/
theorem Ldiv_top_top_eq : Ldiv atTop atTop = Set.Icc 0 ⊤ := by
  refine subset_antisymm Ldiv_top_top_subset ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact mem_Ldiv_of_tendsto tendsto_add_one_sq_atTop tendsto_add_one_atTop
      (tendsto_coe_eq (fun n => by field_simp) tendsto_coe_add_one_atTop)
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hc.1) with rfl | hpos
    · exact mem_Ldiv_of_tendsto tendsto_add_one_atTop tendsto_add_one_sq_atTop
        (tendsto_coe_eq (fun n => by field_simp) (EReal.tendsto_coe.2 tendsto_inv_add_one))
    · exact mem_Ldiv_of_tendsto (tendsto_add_one_atTop.const_mul_atTop hpos)
        tendsto_add_one_atTop (tendsto_coe_eq (fun n => by field_simp) (tendsto_coe_const c))

/-- **Paper Theorem 6.1.** The limits of `∞ / (-∞)` fill `I[-∞, 0]`: this is the content of the signed zero `0⁻` of
Rule II. -/
theorem Ldiv_top_bot_eq : Ldiv atTop atBot = Set.Icc ⊥ 0 := by
  refine subset_antisymm Ldiv_top_bot_subset ?_
  rintro c hc
  rcases eq_or_ne c ⊥ with rfl | hcb
  · exact mem_Ldiv_of_tendsto tendsto_add_one_sq_atTop tendsto_neg_add_one_atBot
      (tendsto_coe_eq (fun n => by field_simp)
        (EReal.tendsto_coe_nhds_bot_iff.2 tendsto_neg_add_one_atBot))
  · lift c to ℝ using ⟨ne_of_lt (lt_of_le_of_lt hc.2 (EReal.coe_lt_top 0)), hcb⟩
    rcases lt_or_eq_of_le (EReal.coe_nonpos.mp hc.2) with hneg | rfl
    · exact mem_Ldiv_of_tendsto (tendsto_add_one_atTop.const_mul_atTop (neg_pos.mpr hneg))
        tendsto_neg_add_one_atBot (tendsto_coe_eq (fun n => by field_simp) (tendsto_coe_const c))
    · exact mem_Ldiv_of_tendsto tendsto_add_one_atTop tendsto_neg_add_one_sq_atBot
        (tendsto_coe_eq (fun n => by field_simp) (EReal.tendsto_coe.2 tendsto_neg_inv_add_one))

/-- **Paper Theorem 6.1.** The limits of `(-∞) / ∞` fill `I[-∞, 0]`: sign symmetry of `∞ / (-∞)`,
since flipping both signs leaves the quotient unchanged. -/
theorem Ldiv_bot_top_eq : Ldiv atBot atTop = Set.Icc ⊥ 0 := by
  have h : Ldiv atBot atTop = Ldiv atTop atBot := by
    refine Set.ext fun l => ⟨fun ⟨a, b, ha, hb, hl⟩ => ⟨-a, -b, tendsto_neg_atTop ha,
      tendsto_neg_atBot hb, tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩, ?_⟩
    rintro ⟨a, b, ha, hb, hl⟩
    exact ⟨-a, -b, tendsto_neg_atBot ha, tendsto_neg_atTop hb,
      tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩
  rw [h]
  exact Ldiv_top_bot_eq

/-- **Paper Theorem 6.1.** The limits of `(-∞) / (-∞)` fill `I[0, ∞]`: sign symmetry of `∞ / ∞`. -/
theorem Ldiv_bot_bot_eq : Ldiv atBot atBot = Set.Icc 0 ⊤ := by
  have h : Ldiv atBot atBot = Ldiv atTop atTop := by
    refine Set.ext fun l => ⟨fun ⟨a, b, ha, hb, hl⟩ => ⟨-a, -b, tendsto_neg_atTop ha,
      tendsto_neg_atTop hb, tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩, ?_⟩
    rintro ⟨a, b, ha, hb, hl⟩
    exact ⟨-a, -b, tendsto_neg_atBot ha, tendsto_neg_atBot hb,
      tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩
  rw [h]
  exact Ldiv_top_top_eq

/-- **`∞ / ∞`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Ldiv_top_top : hullSet (Ldiv atTop atTop) = some (point ∞ / point ∞) := by
  rw [Ldiv_top_top_eq, hullSet_Icc le_top, top_div_top]

/-- **`∞ / (-∞) = -Ω`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Ldiv_top_bot :
    hullSet (Ldiv atTop atBot) = some (point ∞ / point (-∞)) := by
  rw [Ldiv_top_bot_eq, hullSet_Icc bot_le, top_div_neg_top]
  simp only [EReal.neg_top]

/-- **`(-∞) / ∞ = -Ω`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Ldiv_bot_top :
    hullSet (Ldiv atBot atTop) = some (point (-∞) / point ∞) := by
  rw [Ldiv_bot_top_eq, hullSet_Icc bot_le, neg_top_div_top]
  simp only [EReal.neg_top]

/-- **`(-∞) / (-∞) = Ω`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Ldiv_bot_bot :
    hullSet (Ldiv atBot atBot) = some (point (-∞) / point (-∞)) := by
  rw [Ldiv_bot_bot_eq, hullSet_Icc le_top, neg_top_div_neg_top]

/-! ### The power forms: the witnesses -/

/-- Every limit of a power form is nonnegative, as the base is eventually positive. -/
theorem Lpow_subset (xa fb : Filter ℝ) : Lpow xa fb ⊆ Set.Icc 0 ⊤ := by
  rintro l ⟨a, b, ha, -, -, h⟩
  refine ⟨ge_of_tendsto h ?_, le_top⟩
  filter_upwards [ha] with n hn
  exact_mod_cast (Real.rpow_pos_of_pos hn _).le

theorem rpow_pos_exp {x : ℝ} (hx : 0 < x) (y : ℝ) : x ^ y = Real.exp (Real.log x * y) :=
  Real.rpow_def_of_pos hx y

theorem rpow_inv_pos_exp {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x⁻¹ ^ y = Real.exp (-(Real.log x) * y) := by
  rw [Real.rpow_def_of_pos (inv_pos.mpr hx), Real.log_inv]

/-- For `x > 1`, the exponent `1 / √(log x)` rescales the logarithm to its square root. -/
theorem log_inv_sqrt {x : ℝ} (hx : 1 < x) :
    Real.log x * (Real.sqrt (Real.log x))⁻¹ = Real.sqrt (Real.log x) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, Real.log x = s ^ 2 ∧ 0 ≤ s :=
    ⟨_, (Real.sq_sqrt hlog.le).symm, Real.sqrt_nonneg _⟩
  rw [hs, Real.sqrt_sq hs0]
  field_simp

theorem one_lt_add_two (n : ℕ) : 1 < (n : ℝ) + 2 := by
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The parametric witness for `0 ^ 0` and `c > 0`: `(1 / (n + 2)) ^ (-log c / log (n + 2)) = c`. -/
theorem rpow_inv_const (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (((n : ℝ) + 2)⁻¹ : ℝ) ^ (-(Real.log c * (Real.log ((n : ℝ) + 2))⁻¹)) = c := by
  rw [rpow_inv_pos_exp (by positivity)]
  rw [show -Real.log ((n : ℝ) + 2) * -(Real.log c * (Real.log ((n : ℝ) + 2))⁻¹) = Real.log c by
    field_simp [ne_of_gt (log_add_two_pos n)]]
  exact Real.exp_log hc

/-- The parametric witness for `∞ ^ 0` and `c > 0`: `(n + 2) ^ (log c / log (n + 2)) = c`. -/
theorem rpow_const (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ((n : ℝ) + 2 : ℝ) ^ (Real.log c * (Real.log ((n : ℝ) + 2))⁻¹) = c := by
  rw [rpow_pos_exp (by positivity)]
  rw [show Real.log ((n : ℝ) + 2) * (Real.log c * (Real.log ((n : ℝ) + 2))⁻¹) = Real.log c by
    field_simp [ne_of_gt (log_add_two_pos n)]]
  exact Real.exp_log hc

/-- The endpoint `0` of `0 ^ 0`: `(1 / (n + 2)) ^ (1 / √(log (n + 2))) = exp (-√(log (n + 2)))`. -/
theorem rpow_inv_exp_neg_sqrt (n : ℕ) :
    (((n : ℝ) + 2)⁻¹ : ℝ) ^ ((Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) =
      Real.exp (-(Real.sqrt (Real.log ((n : ℝ) + 2)))) := by
  rw [rpow_inv_pos_exp (by positivity), neg_mul, log_inv_sqrt (one_lt_add_two n)]

/-- The endpoint `∞` of `0 ^ 0`. -/
theorem rpow_inv_exp_sqrt (n : ℕ) :
    (((n : ℝ) + 2)⁻¹ : ℝ) ^ (-(Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) =
      Real.exp (Real.sqrt (Real.log ((n : ℝ) + 2))) := by
  rw [rpow_inv_pos_exp (by positivity), neg_mul, mul_neg, _root_.neg_neg,
    log_inv_sqrt (one_lt_add_two n)]

/-- The endpoint `∞` of `∞ ^ 0`. -/
theorem rpow_exp_sqrt (n : ℕ) :
    ((n : ℝ) + 2 : ℝ) ^ ((Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) =
      Real.exp (Real.sqrt (Real.log ((n : ℝ) + 2))) := by
  rw [rpow_pos_exp (by positivity), log_inv_sqrt (one_lt_add_two n)]

/-- The endpoint `0` of `∞ ^ 0`. -/
theorem rpow_exp_neg_sqrt (n : ℕ) :
    ((n : ℝ) + 2 : ℝ) ^ (-(Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹) =
      Real.exp (-(Real.sqrt (Real.log ((n : ℝ) + 2)))) := by
  rw [rpow_pos_exp (by positivity), mul_neg, log_inv_sqrt (one_lt_add_two n)]

/-- `exp (-√(log (n + 2))) → 0`. -/
theorem tendsto_exp_neg_sqrt_log_add_two :
    Tendsto (fun n : ℕ => Real.exp (-(Real.sqrt (Real.log ((n : ℝ) + 2))))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atBot tendsto_sqrt_log_add_two_atTop)

/-- `exp (√(log (n + 2))) → ∞`. -/
theorem tendsto_exp_sqrt_log_add_two :
    Tendsto (fun n : ℕ => Real.exp (Real.sqrt (Real.log ((n : ℝ) + 2)))) atTop atTop :=
  Real.tendsto_exp_atTop.comp tendsto_sqrt_log_add_two_atTop

theorem tendsto_inv_add_two : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_add_two_atTop

/-! ### The forms `0 ^ 0` and `∞ ^ 0` -/

/-- **Paper Theorem 6.1.** The limits of `0 ^ 0` fill `I[0, ∞]`: powers of positive numbers are positive, and every value
of `I[0, ∞]` is attained. -/
theorem Lpow_zero_zero_eq : Lpow (𝓝 0) (𝓝 0) = Set.Icc 0 ⊤ := by
  refine subset_antisymm (Lpow_subset _ _) ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact mem_Lpow_of_tendsto (a := fun n => ((n : ℝ) + 2)⁻¹)
      (b := fun n => -(Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹)
      (Eventually.of_forall fun n => by positivity) tendsto_inv_add_two
      tendsto_neg_inv_sqrt_log_add_two
      (tendsto_coe_eq (fun n => rpow_inv_exp_sqrt n)
        (EReal.tendsto_coe_nhds_top_iff.2 tendsto_exp_sqrt_log_add_two))
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hc.1) with rfl | hpos
    · exact mem_Lpow_of_tendsto (a := fun n => ((n : ℝ) + 2)⁻¹)
        (b := fun n => (Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹)
        (Eventually.of_forall fun n => by positivity) tendsto_inv_add_two
        tendsto_inv_sqrt_log_add_two
        (tendsto_coe_eq (fun n => rpow_inv_exp_neg_sqrt n)
          (EReal.tendsto_coe.2 tendsto_exp_neg_sqrt_log_add_two))
    · exact mem_Lpow_of_tendsto (a := fun n => ((n : ℝ) + 2)⁻¹)
        (b := fun n => -(Real.log c * (Real.log ((n : ℝ) + 2))⁻¹))
        (Eventually.of_forall fun n => by positivity) tendsto_inv_add_two
        (tendsto_neg_div_log_add_two (Real.log c))
        (tendsto_coe_eq (fun n => rpow_inv_const n hpos) (tendsto_coe_const c))

/-- **Paper Theorem 6.1.** The limits of `∞ ^ 0` fill `I[0, ∞]`. -/
theorem Lpow_top_zero_eq : Lpow atTop (𝓝 0) = Set.Icc 0 ⊤ := by
  refine subset_antisymm (Lpow_subset _ _) ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact mem_Lpow_of_tendsto (a := fun n => (n : ℝ) + 2)
      (b := fun n => (Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹)
      (Eventually.of_forall fun n => by positivity) tendsto_add_two_atTop
      tendsto_inv_sqrt_log_add_two
      (tendsto_coe_eq (fun n => rpow_exp_sqrt n)
        (EReal.tendsto_coe_nhds_top_iff.2 tendsto_exp_sqrt_log_add_two))
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hc.1) with rfl | hpos
    · exact mem_Lpow_of_tendsto (a := fun n => (n : ℝ) + 2)
        (b := fun n => -(Real.sqrt (Real.log ((n : ℝ) + 2)))⁻¹)
        (Eventually.of_forall fun n => by positivity) tendsto_add_two_atTop
        tendsto_neg_inv_sqrt_log_add_two
        (tendsto_coe_eq (fun n => rpow_exp_neg_sqrt n)
          (EReal.tendsto_coe.2 tendsto_exp_neg_sqrt_log_add_two))
    · exact mem_Lpow_of_tendsto (a := fun n => (n : ℝ) + 2)
        (b := fun n => Real.log c * (Real.log ((n : ℝ) + 2))⁻¹)
        (Eventually.of_forall fun n => by positivity) tendsto_add_two_atTop
        (tendsto_div_log_add_two (Real.log c))
        (tendsto_coe_eq (fun n => rpow_const n hpos) (tendsto_coe_const c))

/-- **`0 ^ 0`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Lpow_zero_zero : hullSet (Lpow (𝓝 0) (𝓝 0)) = pow (point 0) (point 0) := by
  rw [Lpow_zero_zero_eq, hullSet_Icc le_top, zero_pow_zero]

/-- **`∞ ^ 0`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Lpow_top_zero : hullSet (Lpow atTop (𝓝 0)) = pow (point ∞) (point 0) := by
  rw [Lpow_top_zero_eq, hullSet_Icc le_top, top_pow_zero]

/-! ### The forms `1 ^ ∞` and `1 ^ (-∞)` -/

theorem tendsto_inv_sqrt_add_one :
    Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_add_one_atTop)

theorem tendsto_one_const : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds

theorem tendsto_one_add_inv_sqrt :
    Tendsto (fun n : ℕ => 1 + (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
  have h := tendsto_one_const.add tendsto_inv_sqrt_add_one
  rwa [_root_.add_zero] at h

theorem tendsto_one_sub_inv_sqrt :
    Tendsto (fun n : ℕ => 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
  have h := tendsto_one_const.sub tendsto_inv_sqrt_add_one
  rwa [_root_.sub_zero] at h

theorem tendsto_natCast_sq_add_one_atTop :
    Tendsto (fun n : ℕ => (((n + 1) ^ 2 : ℕ) : ℝ)) atTop atTop := by
  have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ 2) =ᶠ[atTop] (fun n : ℕ => (((n + 1) ^ 2 : ℕ) : ℝ)) :=
    Eventually.of_forall fun n => by simp
  exact (tendsto_congr' heq).mp tendsto_add_one_sq_atTop

theorem tendsto_neg_sq_add_one_atBot : Tendsto (fun n : ℕ => -(((n + 1) ^ 2 : ℕ) : ℝ)) atTop atBot :=
  tendsto_neg_atBot tendsto_natCast_sq_add_one_atTop

theorem eventually_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1

/-- Inversion reverses non-strict inequalities of positive numbers. -/
theorem inv_le_inv' {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have h2 := one_div_le_one_div_of_le ha h
  rwa [one_div, one_div] at h2

/-- Inversion reverses strict inequalities of positive numbers. -/
theorem inv_lt_inv' {a b : ℝ} (ha : 0 < a) (h : a < b) : b⁻¹ < a⁻¹ := by
  have h2 := one_div_lt_one_div_of_lt ha h
  rwa [one_div, one_div] at h2

/-- For `n ≥ 1`, `√(n + 1) > 1`. -/
theorem one_lt_sqrt_add_one {n : ℕ} (hn : 1 ≤ n) : 1 < Real.sqrt ((n : ℝ) + 1) := by
  have hs2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := by
    refine Real.sq_sqrt ?_
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hnn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Bernoulli's inequality gives a lower bound for `(1 + 1/√(n + 1)) ^ ((n + 1)²)`. -/
theorem mul_inv_sqrt_ge (n : ℕ) :
    ((n : ℝ) + 1) ≤ (((n + 1) ^ 2 : ℕ) : ℝ) * (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hx : (0 : ℝ) < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one h1
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    refine (Real.sqrt_le_left (by linarith)).mpr ?_
    have hmul : (0 : ℝ) ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) :=
      mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one h1)) (sub_nonneg.mpr h1)
    nlinarith
  have hinv : ((n : ℝ) + 1)⁻¹ ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
    inv_le_inv' hpos hle
  have hcast : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by simp
  rw [hcast]
  calc
    (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1)⁻¹ := by
      rw [sq, mul_assoc, mul_inv_cancel₀ (by linarith), _root_.mul_one]
    _ ≤ ((n : ℝ) + 1) ^ 2 * (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (sq_nonneg _)

theorem le_rpow_one_add_inv_sqrt (n : ℕ) :
    (1 : ℝ) + ((n : ℝ) + 1) ≤
      (1 + (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ (((n + 1) ^ 2 : ℕ) : ℝ) := by
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)
  have hinvpos : 0 < (Real.sqrt ((n : ℝ) + 1))⁻¹ := inv_pos.2 hpos
  rw [Real.rpow_natCast]
  exact le_trans (add_le_add le_rfl (mul_inv_sqrt_ge n))
    (one_add_mul_le_pow (by linarith) ((n + 1) ^ 2 : ℕ))

/-- **The endpoint `∞` of `1 ^ ∞`**: `(1 + 1/√(n + 1)) ^ ((n + 1)²) → ∞`. -/
theorem tendsto_rpow_one_add_inv_sqrt_atTop :
    Tendsto (fun n : ℕ => (1 + (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ (((n + 1) ^ 2 : ℕ) : ℝ))
      atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, M - 1 - 1 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (M - 1 - 1)
  filter_upwards [h2] with n hn
  exact le_trans (by linarith) (le_rpow_one_add_inv_sqrt n)

theorem nonneg_one_sub_inv_sqrt (n : ℕ) : 0 ≤ 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 h1
  have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hs1
  have hinv : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 1 := by
    have h := inv_le_inv' (show (0 : ℝ) < 1 by linarith) hs1
    rwa [inv_one] at h
  linarith

/-- For `n ≥ 1`, an upper bound for `(1 - 1/√(n + 1)) ^ ((n + 1)²)`. -/
theorem rpow_one_sub_inv_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    (1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ (((n + 1) ^ 2 : ℕ) : ℝ) ≤
      Real.exp (-((n : ℝ) + 1)) := by
  have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)
  have hlt : 1 < Real.sqrt ((n : ℝ) + 1) := one_lt_sqrt_add_one hn
  have hinv1 : (Real.sqrt ((n : ℝ) + 1))⁻¹ < 1 := by
    have h := inv_lt_inv' (show (0 : ℝ) < 1 by linarith) hlt
    rwa [inv_one] at h
  have hbase : 0 < 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹ := by linarith
  rw [rpow_pos_exp hbase]
  refine Real.exp_le_exp.2 ?_
  have h1' : Real.log (1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) ≤
      -(Real.sqrt ((n : ℝ) + 1))⁻¹ := by
    have := Real.log_le_sub_one_of_pos hbase
    linarith
  calc
    Real.log (1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) * (((n + 1) ^ 2 : ℕ) : ℝ) ≤
        -(Real.sqrt ((n : ℝ) + 1))⁻¹ * (((n + 1) ^ 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right h1' (by positivity)
    _ = -((((n + 1) ^ 2 : ℕ) : ℝ) * (Real.sqrt ((n : ℝ) + 1))⁻¹) := by ring
    _ ≤ -((n : ℝ) + 1) := neg_le_neg (mul_inv_sqrt_ge n)

/-- **The endpoint `0` of `1 ^ ∞`**: `(1 - 1/√(n + 1)) ^ ((n + 1)²) → 0`. -/
theorem tendsto_rpow_one_sub_inv_sqrt :
    Tendsto (fun n : ℕ => (1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ (((n + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hh : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot tendsto_add_one_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (a := (0 : ℝ)) (b := atTop) hg hh ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    show (0 : ℝ) ≤ _
    rw [Real.rpow_natCast]
    exact pow_nonneg (nonneg_one_sub_inv_sqrt n) _
  · filter_upwards [eventually_ge_one] with n hn
    exact rpow_one_sub_inv_sqrt_le n hn

theorem eventually_pos_one_sub_inv_sqrt :
    ∀ᶠ n : ℕ in atTop, 0 < 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  filter_upwards [eventually_ge_one] with n hn
  have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)
  have hlt : 1 < Real.sqrt ((n : ℝ) + 1) := one_lt_sqrt_add_one hn
  have hinv : (Real.sqrt ((n : ℝ) + 1))⁻¹ < 1 := by
    have h := inv_lt_inv' (show (0 : ℝ) < 1 by linarith) hlt
    rwa [inv_one] at h
  linarith

/-- The base of the parametric witness of `1 ^ ∞` converges to `1`. -/
theorem tendsto_one_add_div_log_add_one (c : ℝ) :
    Tendsto (fun n : ℕ => 1 + Real.log c / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ => 1 + Real.log c * ((n : ℝ) + 1)⁻¹) =ᶠ[atTop]
      (fun n : ℕ => 1 + Real.log c / ((n : ℝ) + 1)) :=
    Eventually.of_forall fun n => by simp only [div_eq_mul_inv]
  have h := tendsto_one_const.add (tendsto_const_mul_inv_add_one (Real.log c))
  rw [_root_.add_zero] at h
  exact (tendsto_congr' heq).mp h

theorem eventually_pos_one_add_div_log (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < 1 + Real.log c / ((n : ℝ) + 1) := by
  have heq : (fun n : ℕ => Real.log c * ((n : ℝ) + 1)⁻¹) =ᶠ[atTop]
      (fun n : ℕ => Real.log c / ((n : ℝ) + 1)) :=
    Eventually.of_forall fun n => by simp only [div_eq_mul_inv]
  have h : Tendsto (fun n : ℕ => Real.log c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_congr' heq).mp (tendsto_const_mul_inv_add_one (Real.log c))
  have hball : ∀ᶠ n : ℕ in atTop, Real.log c / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) (1 / 2) :=
    h.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hball] with n hn
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
  linarith

/-- **The parametric witness of `1 ^ ∞`**: `(1 + log c / (n + 1)) ^ (n + 1) → c`. -/
theorem tendsto_rpow_one_add_div_log (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (1 + Real.log c / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1 : ℝ)) atTop (𝓝 c) := by
  have h := Real.tendsto_one_add_div_rpow_exp (Real.log c) |>.comp tendsto_add_one_atTop
  rw [Real.exp_log hc] at h
  exact h

/-- **Paper Theorem 6.1.** The limits of `1 ^ ∞` fill `I[0, ∞]`. -/
theorem Lpow_one_top_eq : Lpow (𝓝 1) atTop = Set.Icc 0 ⊤ := by
  refine subset_antisymm (Lpow_subset _ _) ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact mem_Lpow_of_tendsto (a := fun n => 1 + (Real.sqrt ((n : ℝ) + 1))⁻¹)
      (b := fun n => (((n + 1) ^ 2 : ℕ) : ℝ)) (Eventually.of_forall fun n => by positivity)
      tendsto_one_add_inv_sqrt tendsto_natCast_sq_add_one_atTop
      (EReal.tendsto_coe_nhds_top_iff.2 tendsto_rpow_one_add_inv_sqrt_atTop)
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hc.1) with rfl | hpos
    · exact mem_Lpow_of_tendsto (a := fun n => 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹)
        (b := fun n => (((n + 1) ^ 2 : ℕ) : ℝ)) eventually_pos_one_sub_inv_sqrt
        tendsto_one_sub_inv_sqrt tendsto_natCast_sq_add_one_atTop
        (EReal.tendsto_coe.2 tendsto_rpow_one_sub_inv_sqrt)
    · exact mem_Lpow_of_tendsto (a := fun n => 1 + Real.log c / ((n : ℝ) + 1))
        (b := fun n => ((n : ℝ) + 1 : ℝ)) (eventually_pos_one_add_div_log c)
        (tendsto_one_add_div_log_add_one c) tendsto_add_one_atTop
        (EReal.tendsto_coe.2 (tendsto_rpow_one_add_div_log c hpos))

/-- **`1 ^ ∞`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Lpow_one_top : hullSet (Lpow (𝓝 1) atTop) = pow (point 1) (point ∞) := by
  rw [Lpow_one_top_eq, hullSet_Icc le_top, one_pow_top]

/-! ### The form `1 ^ (-∞)` -/

/-- A positive sequence tending to `0` has an inverse tending to `∞`. -/
theorem tendsto_inv_atTop_of_tendsto_nhds_zero_pos {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0))
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) : Tendsto (fun n => (f n)⁻¹) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hr : 0 < (max (1 : ℝ) (M + 1))⁻¹ := by positivity
  have hb : ∀ᶠ n : ℕ in atTop, f n ∈ Metric.ball (0 : ℝ) ((max (1 : ℝ) (M + 1))⁻¹) :=
    h.eventually (Metric.ball_mem_nhds 0 hr)
  filter_upwards [hb, hf] with n hn hfn
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
  have h1 : (max (1 : ℝ) (M + 1))⁻¹⁻¹ < (f n)⁻¹ := inv_lt_inv' hfn hn.2
  rw [inv_inv] at h1
  have hmax : M + 1 ≤ max (1 : ℝ) (M + 1) := le_max_right _ _
  exact le_of_lt (by linarith)

/-- A sequence tending to `∞` has an inverse tending to `0`. -/
theorem tendsto_inv_nhds_zero_of_tendsto_atTop {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => (f n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp h

/-- `1 ^ (-∞) = I[0, ∞]`: the signed variant of `1 ^ ∞` in the value table. -/
theorem one_pow_neg_top : pow (point 1) (point (-∞)) = some I[0, ∞] := by
  rw [pow_point_point]
  have h : Vhat 1 (-∞) = {0, ∞} := by simp [Vhat, one_ne_top]
  rw [h]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hullSet_pair le_top, ofPair_eq le_top]

/-- **Paper Theorem 6.1.** The limits of `1 ^ (-∞)` fill `I[0, ∞]`: the witnesses of `1 ^ ∞` with the exponent negated. -/
theorem Lpow_one_neg_top_eq : Lpow (𝓝 1) atBot = Set.Icc 0 ⊤ := by
  refine subset_antisymm (Lpow_subset _ _) ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · have hbase : ∀ n : ℕ, 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
      fun n => Real.one_le_sqrt.2 (by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)
    have hpospow : ∀ᶠ n : ℕ in atTop,
        0 < (1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ (((n + 1) ^ 2 : ℕ) : ℝ) := by
      filter_upwards [eventually_pos_one_sub_inv_sqrt] with n hn
      exact Real.rpow_pos_of_pos hn _
    refine mem_Lpow_of_tendsto (a := fun n => 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹)
      (b := fun n => -(((n + 1) ^ 2 : ℕ) : ℝ)) eventually_pos_one_sub_inv_sqrt
      tendsto_one_sub_inv_sqrt tendsto_neg_sq_add_one_atBot
      (EReal.tendsto_coe_nhds_top_iff.2 ?_)
    refine Tendsto.congr'
      (Eventually.of_forall fun n =>
        (Real.rpow_neg (x := 1 - (Real.sqrt ((n : ℝ) + 1))⁻¹) (nonneg_one_sub_inv_sqrt n) _).symm) ?_
    exact tendsto_inv_atTop_of_tendsto_nhds_zero_pos tendsto_rpow_one_sub_inv_sqrt hpospow
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hc.1) with rfl | hpos
    · refine mem_Lpow_of_tendsto (a := fun n => 1 + (Real.sqrt ((n : ℝ) + 1))⁻¹)
        (b := fun n => -(((n + 1) ^ 2 : ℕ) : ℝ)) (Eventually.of_forall fun n => by positivity)
        tendsto_one_add_inv_sqrt tendsto_neg_sq_add_one_atBot (EReal.tendsto_coe.2 ?_)
      refine Tendsto.congr'
        (Eventually.of_forall fun n => (Real.rpow_neg (by positivity) _).symm) ?_
      exact tendsto_inv_nhds_zero_of_tendsto_atTop tendsto_rpow_one_add_inv_sqrt_atTop
    · have hc' : 0 < c⁻¹ := inv_pos.mpr hpos
      refine mem_Lpow_of_tendsto (a := fun n => 1 + Real.log c⁻¹ / ((n : ℝ) + 1))
        (b := fun n => -((n : ℝ) + 1 : ℝ)) (eventually_pos_one_add_div_log c⁻¹)
        (tendsto_one_add_div_log_add_one c⁻¹) (tendsto_neg_add_one_atBot)
        (EReal.tendsto_coe.2 ?_)
      refine Tendsto.congr' (Eventually.mp (eventually_pos_one_add_div_log c⁻¹)
        (Eventually.of_forall fun n hposn => (Real.rpow_neg hposn.le _).symm)) ?_
      exact (Filter.Tendsto.inv₀ (tendsto_rpow_one_add_div_log c⁻¹ hc') (by positivity)).mono_right
        (by rw [inv_inv])

/-- **`1 ^ (-∞)`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_Lpow_one_neg_top : hullSet (Lpow (𝓝 1) atBot) = pow (point 1) (point (-∞)) := by
  rw [Lpow_one_neg_top_eq, hullSet_Icc le_top, one_pow_neg_top]

/-! ### The form `(-∞) ^ 0` -/

/-- **Paper Theorem 6.1.** The limits of `(-∞) ^ 0` form the singleton `{1}`: an integer exponent that
tends to `0` is `0` eventually, and `x ^ 0 = 1` for a real `x`. -/
theorem LpowInt_bot_zero_eq : LpowInt atBot (𝓝 0) = {1} := by
  refine subset_antisymm ?_ ?_
  · rintro l ⟨a, m, ha, hm, hl⟩
    have hmem : ({0} : Set ℤ) ∈ 𝓝 (0 : ℤ) := mem_nhds_discrete.mpr rfl
    have h0 : ∀ᶠ n in atTop, m n = 0 :=
      (hm.eventually_mem hmem).mono fun n hn => Set.mem_singleton_iff.mp hn
    have h1 : Tendsto (fun _ : ℕ => (1 : EReal)) atTop (𝓝 l) :=
      hl.congr' (h0.mono fun n hn => by rw [hn, zpow_zero]; simp)
    have hl1 : l = (1 : EReal) := tendsto_nhds_unique h1 tendsto_const_nhds
    subst hl1
    simp
  · rintro l hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨fun n => -((n : ℝ) + 1), fun _ => 0, tendsto_neg_add_one_atBot, tendsto_const_nhds, ?_⟩
    simp

/-- **`(-∞) ^ 0`**: the assigned interval is the hull of the limit set. -/
theorem hullSet_LpowInt_bot_zero :
    hullSet (LpowInt atBot (𝓝 0)) = pow (point (-∞)) (point 0) := by
  rw [LpowInt_bot_zero_eq, bot_pow_zero]
  have h : hullSet ({1} : Set EReal) = some ⟨1, 1, le_rfl⟩ :=
    hullSet_eq ⟨1, rfl⟩ le_rfl rfl rfl
      (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc).symm)
      (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc))
  rw [h, ofPair_eq (le_refl (1 : EReal))]

end IntervalNumber

end
