module

public import IntervalNumbers.Limits
public import IntervalNumbers.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# The classical indeterminate forms as limit sets (paper §4.7, §6.3, §6.4)

For each classical indeterminate form, this file defines the set of limits of the sequences that
fit the form and proves that this set is exactly the interval the paper assigns to it. Together
with `Limits.lean` (the two foundation rules) this is the precise content of the paper's claim that
the assigned intervals are the ranges of admissible limit values (Limitation~5 of the paper).

| Form | Limit set | Result |
| --- | --- | --- |
| `0 / 0` | `a n → 0`, `b n → 0`, `b n ≠ 0` eventually | `L = [-∞, ∞]` |
| `∞ - ∞` | `a n → ∞`, `b n → ∞` | `L = [-∞, ∞]` |
| `∞ / ∞`, `(-∞) / (-∞)` | both diverge with the stated signs | `L = [0, ∞]` |
| `(-∞) / ∞`, `∞ / (-∞)` | both diverge with the stated signs | `L = [-∞, 0]` |
| `0 ^ 0` | `a n → 0⁺`, `b n → 0` | `L = [0, ∞]` |
| `1 ^ ∞`, `1 ^ (-∞)` | `a n → 1`, `b n → ±∞` | `L = [0, ∞]` |
| `∞ ^ 0` | `a n → ∞`, `b n → 0` | `L = [0, ∞]` |

In each row the assigned interval is `Hull L`, and the paper's limit witnesses are instances of
the attainment proofs.

## Main declarations

* `IntervalNumber.LzeroDivZero`, `LtopSubTop`, `Ldiv`, `LpowZeroZero`, `LpowOneTop`,
  `LpowOneNegTop`, `LpowTopZero`: the limit sets;
* `IntervalNumber.LzeroDivZero_eq`, …: the equalities with intervals;
* `IntervalNumber.hullSet_LzeroDivZero`, …: the assigned interval is the hull of the limit set.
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

/-- The set of limits of `a n ^ b n` over real sequences with `a n > 0`, `a n → xa` and
`b n → fb`: the forms `0 ^ 0`, `1 ^ ±∞` and `∞ ^ 0`, with `xa` the limit of the base. -/
def Lpow (xa : Filter ℝ) (fb : Filter ℝ) : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop xa ∧ Tendsto b atTop fb ∧
    Tendsto (fun n => (((a n : ℝ) ^ (b n : ℝ) : ℝ) : EReal)) atTop (𝓝 l)}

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

theorem mem_Lpow_of_tendsto {xa fb : Filter ℝ} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ha' : Tendsto a atTop xa) (hb : Tendsto b atTop fb) {l : EReal}
    (h : Tendsto (fun n => (((a n : ℝ) ^ (b n : ℝ) : ℝ) : EReal)) atTop (𝓝 l)) :
    l ∈ Lpow xa fb :=
  ⟨a, b, ha, ha', hb, h⟩

/-! ### The form `0 / 0` -/

/-- The limits of `0 / 0` fill the whole extended line, which is the assigned interval. -/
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

/-- The limits of `∞ - ∞` fill the whole extended line, which is the assigned interval. -/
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

/-- The limits of `∞ / ∞` fill `I[0, ∞]`: the quotient of two sequences diverging to `∞` is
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

/-- The limits of `∞ / (-∞)` fill `I[-∞, 0]`: this is the content of the signed zero `0⁻` of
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

/-- Sign symmetry: flipping both signs leaves the quotient unchanged. -/
theorem Ldiv_bot_top_eq : Ldiv atBot atTop = Set.Icc ⊥ 0 := by
  have h : Ldiv atBot atTop = Ldiv atTop atBot := by
    refine Set.ext fun l => ⟨fun ⟨a, b, ha, hb, hl⟩ => ⟨-a, -b, tendsto_neg_atTop ha,
      tendsto_neg_atBot hb, tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩, ?_⟩
    rintro ⟨a, b, ha, hb, hl⟩
    exact ⟨-a, -b, tendsto_neg_atBot ha, tendsto_neg_atTop hb,
      tendsto_coe_eq (fun n => by simp only [Pi.neg_apply, neg_div_neg_eq]) hl⟩
  rw [h]
  exact Ldiv_top_bot_eq

/-- Sign symmetry again. -/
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

end IntervalNumber

end
