module

public import IntervalNumbers.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
# Tightness of the foundation intervals (paper §3.6, Proposition 3.5)

Let `L⁺` be the set of limits, in the extended real line, of the products `a n * b n` over real
sequences with `a n ≥ 0`, `a n → 0` and `b n → +∞`, and let `L⁻` be defined analogously with
`b n → -∞`. This file proves **Proposition 3.5**: `L⁺ = [0, ∞]` and `L⁻ = [-∞, 0]`, so that the
hulls of the two limit sets are exactly the foundation intervals `Ω = I[0, ∞]` and
`-Ω = I[-∞, 0]`, and no smaller closed interval contains all the admissible limits.

## Main declarations

* `IntervalNumber.Lpos`, `IntervalNumber.Lneg`: the limit sets `L⁺` and `L⁻`;
* `IntervalNumber.Lpos_eq`, `IntervalNumber.Lneg_eq`: the two equalities with intervals;
* `IntervalNumber.hullSet_Lpos`, `IntervalNumber.hullSet_Lneg`: Proposition 3.5.
-/

open Filter Topology

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- The set `L⁺` of the limits of `a n * b n` over all real sequences `a`, `b` with `a n ≥ 0`,
`a n → 0` and `b n → +∞` (paper Proposition 3.5). -/
def Lpos : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop atTop ∧
    Tendsto (fun n => ((a n * b n : ℝ) : EReal)) atTop (𝓝 l)}

/-- The set `L⁻` of the limits of `a n * b n` over all real sequences `a`, `b` with `a n ≥ 0`,
`a n → 0` and `b n → -∞` (paper Proposition 3.5). -/
def Lneg : Set EReal :=
  {l | ∃ a b : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop atBot ∧
    Tendsto (fun n => ((a n * b n : ℝ) : EReal)) atTop (𝓝 l)}

/-! ### Containment: the limits stay inside the foundation interval -/

theorem Lpos_subset : Lpos ⊆ Set.Icc 0 ⊤ := by
  rintro l ⟨a, b, ha, _, hb, h⟩
  refine ⟨ge_of_tendsto h ?_, le_top⟩
  have hb1 : ∀ᶠ n in atTop, 1 ≤ b n := (tendsto_atTop.1 hb) 1
  filter_upwards [hb1] with n hb1n
  exact_mod_cast mul_nonneg (ha n) (zero_le_one.trans hb1n)

theorem Lneg_subset : Lneg ⊆ Set.Icc ⊥ 0 := by
  rintro l ⟨a, b, ha, _, hb, h⟩
  refine ⟨bot_le, le_of_tendsto h ?_⟩
  have hb1 : ∀ᶠ n in atTop, b n ≤ -1 := (tendsto_atBot.1 hb) (-1)
  filter_upwards [hb1] with n hb1n
  exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (ha n) (hb1n.trans (by norm_num))

/-! ### Attainment: every point of the foundation interval is a limit -/

/-- `n + 1 → +∞` in the reals. -/
theorem tendsto_add_one_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, M - 1 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (M - 1)
  filter_upwards [h2] with n hn
  linarith

/-- `-(n + 1) → -∞`. -/
theorem tendsto_neg_add_one_atBot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, -M - 1 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (-M - 1)
  filter_upwards [h2] with n hn
  linarith

/-- `(n + 1)² → +∞`. -/
theorem tendsto_add_one_sq_atTop : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, max 1 M - 1 ≤ (n : ℝ) :=
    (tendsto_atTop.1 tendsto_natCast_atTop_atTop) (max 1 M - 1)
  filter_upwards [h2] with n hn
  have hle : max 1 M ≤ (n : ℝ) + 1 := by linarith
  calc
    M ≤ max 1 M := le_max_right _ _
    _ ≤ (n : ℝ) + 1 := hle
    _ = ((n : ℝ) + 1) * 1 := (_root_.mul_one _).symm
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hle) (by positivity)
    _ = ((n : ℝ) + 1) ^ 2 := (_root_.pow_two _).symm

/-- `-(n + 1)² → -∞`. -/
theorem tendsto_neg_add_one_sq_atBot : Tendsto (fun n : ℕ => -(((n : ℝ) + 1) ^ 2)) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have h2 : ∀ᶠ n : ℕ in atTop, -M ≤ ((n : ℝ) + 1) ^ 2 :=
    (tendsto_atTop.1 tendsto_add_one_sq_atTop) (-M)
  exact h2.mono fun n hn => by linarith

/-- `1 / (n + 1) → 0`. -/
theorem tendsto_inv_add_one : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_add_one_atTop

/-- `c / (n + 1) → 0`. -/
theorem tendsto_const_mul_inv_add_one (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h3 := tendsto_inv_add_one.const_mul c
  rwa [mul_zero c] at h3

/-- `n + 1 → +∞` in the extended reals. -/
theorem tendsto_coe_add_one_atTop :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : EReal)) atTop (𝓝 ⊤) :=
  EReal.tendsto_coe_nhds_top_iff.2 tendsto_add_one_atTop

/-- `-(n + 1) → -∞` in the extended reals. -/
theorem tendsto_coe_neg_add_one_atBot :
    Tendsto (fun n : ℕ => (-(((n : ℝ) + 1 : ℝ)) : EReal)) atTop (𝓝 ⊥) :=
  EReal.tendsto_coe_nhds_bot_iff.2 tendsto_neg_add_one_atBot

/-- Membership in `L⁺`: a pair of sequences with the required limit. -/
theorem mem_Lpos_of_tendsto {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) {l : EReal}
    (h : Tendsto (fun n => ((a n * b n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ Lpos :=
  ⟨a, b, ha, ha0, hb, h⟩

/-- Membership in `L⁻`: a pair of sequences with the required limit. -/
theorem mem_Lneg_of_tendsto {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop atBot) {l : EReal}
    (h : Tendsto (fun n => ((a n * b n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ Lneg :=
  ⟨a, b, ha, ha0, hb, h⟩

/-- Every finite `c ≥ 0` is a limit of the products of a pair of admissible sequences: the
parametric witness `a n = c / (n + 1)`, `b n = n + 1`, whose product is `c` for every `n`. -/
theorem coe_mem_Lpos {c : ℝ} (hc : 0 ≤ c) : (c : EReal) ∈ Lpos := by
  have hprod : ∀ n : ℕ,
      ((c * ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) : ℝ) : EReal) = (c : EReal) := by
    intro n
    rw [_root_.mul_assoc, inv_mul_cancel₀ (by positivity), _root_.mul_one]
  refine mem_Lpos_of_tendsto (a := fun n => c * ((n : ℝ) + 1)⁻¹) (b := fun n => (n : ℝ) + 1)
    (fun n => mul_nonneg hc (by positivity)) (tendsto_const_mul_inv_add_one c)
    tendsto_add_one_atTop ?_
  exact Tendsto.congr' (Eventually.of_forall fun n => (hprod n).symm) tendsto_const_nhds

/-- `+∞` is a limit of admissible products: `a n = 1 / (n + 1)`, `b n = (n + 1)²`. -/
theorem top_mem_Lpos : (⊤ : EReal) ∈ Lpos := by
  have hprod : ∀ n : ℕ,
      ((((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ 2 : ℝ) : EReal) = (((n : ℝ) + 1 : ℝ) : EReal) := by
    intro n
    rw [_root_.pow_two, ← _root_.mul_assoc, inv_mul_cancel₀ (by positivity), _root_.one_mul]
  refine mem_Lpos_of_tendsto (a := fun n => ((n : ℝ) + 1)⁻¹) (b := fun n => ((n : ℝ) + 1) ^ 2)
    (fun n => by positivity) tendsto_inv_add_one tendsto_add_one_sq_atTop ?_
  exact Tendsto.congr' (Eventually.of_forall fun n => (hprod n).symm) tendsto_coe_add_one_atTop

/-- Every finite `c ≤ 0` is a limit of the products of a pair of admissible sequences with
`b n → -∞`: the parametric witness `a n = -c / (n + 1)`, `b n = -(n + 1)`. -/
theorem coe_mem_Lneg {c : ℝ} (hc : c ≤ 0) : (c : EReal) ∈ Lneg := by
  have hprod : ∀ n : ℕ,
      (((-c * ((n : ℝ) + 1)⁻¹) * -((n : ℝ) + 1) : ℝ) : EReal) = (c : EReal) := by
    intro n
    rw [_root_.mul_neg, _root_.mul_assoc, inv_mul_cancel₀ (by positivity), _root_.mul_one,
      _root_.neg_neg]
  refine mem_Lneg_of_tendsto (a := fun n => -c * ((n : ℝ) + 1)⁻¹) (b := fun n => -((n : ℝ) + 1))
    (fun n => mul_nonneg (neg_nonneg.mpr hc) (by positivity)) (tendsto_const_mul_inv_add_one (-c))
    tendsto_neg_add_one_atBot ?_
  exact Tendsto.congr' (Eventually.of_forall fun n => (hprod n).symm) tendsto_const_nhds

/-- `-∞` is a limit of admissible products with `b n → -∞`: `a n = 1 / (n + 1)`,
`b n = -(n + 1)²`. -/
theorem bot_mem_Lneg : (⊥ : EReal) ∈ Lneg := by
  have hprod : ∀ n : ℕ,
      ((((n : ℝ) + 1)⁻¹ * -(((n : ℝ) + 1) ^ 2) : ℝ) : EReal) = (-(((n : ℝ) + 1 : ℝ)) : EReal) := by
    intro n
    rw [_root_.pow_two, _root_.mul_neg, ← _root_.mul_assoc, inv_mul_cancel₀ (by positivity),
      _root_.one_mul, EReal.coe_neg]
  refine mem_Lneg_of_tendsto (a := fun n => ((n : ℝ) + 1)⁻¹) (b := fun n => -(((n : ℝ) + 1) ^ 2))
    (fun n => by positivity) tendsto_inv_add_one tendsto_neg_add_one_sq_atBot ?_
  exact Tendsto.congr' (Eventually.of_forall fun n => (hprod n).symm) tendsto_coe_neg_add_one_atBot

/-! ### Proposition 3.5 -/

/-- **Proposition 3.5**, for Rule I: `L⁺` is exactly the foundation interval `Ω = I[0, ∞]`
(paper Def. 3.4). -/
theorem Lpos_eq : Lpos = Set.Icc 0 ⊤ := by
  refine subset_antisymm Lpos_subset ?_
  rintro c hc
  rcases eq_or_ne c ⊤ with rfl | hct
  · exact top_mem_Lpos
  · lift c to ℝ using ⟨hct, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hc.1)⟩
    exact coe_mem_Lpos (EReal.coe_nonneg.mp hc.1)

/-- **Proposition 3.5**, for Rule II: `L⁻` is exactly the foundation interval `-Ω = I[-∞, 0]`
(paper Def. 3.4). -/
theorem Lneg_eq : Lneg = Set.Icc ⊥ 0 := by
  refine subset_antisymm Lneg_subset ?_
  rintro c hc
  rcases eq_or_ne c ⊥ with rfl | hcb
  · exact bot_mem_Lneg
  · lift c to ℝ using ⟨ne_of_lt (lt_of_le_of_lt hc.2 (EReal.coe_lt_top 0)), hcb⟩
    exact coe_mem_Lneg (EReal.coe_nonpos.mp hc.2)

/-- **Proposition 3.5 (tightness of the foundation intervals)**: the hull of `L⁺` is `Ω`. -/
theorem hullSet_Lpos : hullSet Lpos = some I[0, ∞] := by
  rw [ofPair_eq le_top]
  exact hullSet_eq ⟨0, coe_mem_Lpos le_rfl⟩ le_top (coe_mem_Lpos le_rfl) top_mem_Lpos
    (fun c hc => (Lpos_subset hc).1) (fun c hc => (Lpos_subset hc).2)

/-- **Proposition 3.5 (tightness of the foundation intervals)**: the hull of `L⁻` is `-Ω`. -/
theorem hullSet_Lneg : hullSet Lneg = some I[-∞, 0] := by
  rw [EReal.neg_top, ofPair_eq bot_le]
  exact hullSet_eq ⟨⊥, bot_mem_Lneg⟩ bot_le bot_mem_Lneg (coe_mem_Lneg le_rfl)
    (fun c hc => (Lneg_subset hc).1) (fun c hc => (Lneg_subset hc).2)

end IntervalNumber

end
