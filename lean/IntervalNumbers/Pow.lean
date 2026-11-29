module

public import IntervalNumbers.Div
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Exponentiation of interval numbers (paper §4.7)

## Main declarations

* `IntervalNumber.epow`: exponentiation `b ^ e` in the extended real line, `none` where it is
  undefined;
* `IntervalNumber.Vhat`: the exponentiation value map `𝒱̂`;
* `IntervalNumber.Admissible`: the admissible domain of paper Def. 4.7, and
  `IntervalNumber.admissible_iff`: the domain consists exactly of the pairs `(I, E)` on which
  every point of `I × E` has a defined power;
* `IntervalNumber.pow`: `I ^ E`, the hull of the image set on the admissible domain and `none`
  outside it (`IntervalNumber.pow_eq_none_iff`).

## Note on `epow`

Paper Def. 4.7 uses the value `{b ^ e}` "if `b ^ e` is defined in the extended real line"; the
table of defined powers is stated right before the definition, and `epow` is that table:
positive bases carry every exponent, `0 ^ e` is
`0` for `e > 0` (including `e = ∞`) and undefined otherwise, negative bases carry integer exponents
only (so `(-∞) ^ 0 = 1`, as for every nonzero real base), and the indeterminate-form points `(0, 0)`,
`(1, ±∞)` and `(+∞, 0)` are undefined. The point `(-∞, 0)` is not indeterminate: a real power of a
negative base has an integer exponent, integer exponents tending to `0` are `0` eventually, and
`x ^ 0 = 1` for a real `x` (paper Theorem 6.1, `LpowInt_bot_zero_eq` in `ClassicalLimits.lean`).
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- Exponentiation in the extended real line. It is `none` where the power is undefined, which
includes the indeterminate-form points `(0, 0)`, `(1, ±∞)` and `(+∞, 0)`. -/
def epow : EReal → EReal → Option EReal
  | (b : ℝ), (e : ℝ) =>
      if 0 < b then some ((b ^ e : ℝ) : EReal)
      else if b = 0 then if 0 < e then some 0 else none
      else if e = ⌊e⌋ then some ((b ^ ⌊e⌋ : ℝ) : EReal) else none
  | (b : ℝ), ⊤ => if 1 < b then some ⊤ else if b < 1 ∧ 0 ≤ b then some 0 else none
  | (b : ℝ), ⊥ => if 1 < b then some 0 else if 0 < b ∧ b < 1 then some ⊤ else none
  | ⊤, (e : ℝ) => if 0 < e then some ⊤ else if e < 0 then some 0 else none
  | ⊥, (e : ℝ) =>
      if e = ⌊e⌋ then
        if 0 < e then some (if Even ⌊e⌋ then ⊤ else ⊥)
        else if e < 0 then some 0 else some 1
      else none
  | ⊤, ⊤ => some ⊤
  | ⊤, ⊥ => some 0
  | ⊥, ⊤ => none
  | ⊥, ⊥ => none

/-! ### The table of defined powers -/

/-- The defining equation of `epow` on real arguments (the table of defined powers of
Section 4.7). -/
theorem epow_of_real (b e : ℝ) :
    epow ((b : ℝ) : EReal) ((e : ℝ) : EReal) =
      (if 0 < b then some ((b ^ e : ℝ) : EReal)
      else if b = 0 then if 0 < e then some 0 else none
      else if e = ⌊e⌋ then some ((b ^ ⌊e⌋ : ℝ) : EReal) else none) := rfl

/-- The table of defined powers at the base `+∞`. -/
theorem epow_top_coe (e : ℝ) :
    epow ⊤ ((e : ℝ) : EReal) = if 0 < e then some ⊤ else if e < 0 then some 0 else none := rfl

/-- The table of defined powers at the base `-∞`: integer exponents only, and `(-∞) ^ 0 = 1`. -/
theorem epow_bot_coe (e : ℝ) :
    epow ⊥ ((e : ℝ) : EReal) =
      (if e = ⌊e⌋ then
        (if 0 < e then some (if Even ⌊e⌋ then ⊤ else ⊥)
        else if e < 0 then some 0 else some 1)
      else none) := rfl

/-- The table of defined powers at the base `-∞` and the exponent `0`: `(-∞) ^ 0 = 1`. -/
theorem epow_bot_zero : epow ⊥ ((0 : ℝ) : EReal) = some 1 := by
  rw [epow_bot_coe, Int.floor_zero]
  norm_num

/-- The table of defined powers at a real base and the exponent `+∞`. -/
theorem epow_coe_top (b : ℝ) :
    epow ((b : ℝ) : EReal) ⊤ =
      if 1 < b then some ⊤ else if b < 1 ∧ 0 ≤ b then some 0 else none := rfl

/-- The table of defined powers at a real base and the exponent `-∞`. -/
theorem epow_coe_bot (b : ℝ) :
    epow ((b : ℝ) : EReal) ⊥ =
      if 1 < b then some 0 else if 0 < b ∧ b < 1 then some ⊤ else none := rfl

/-- The table of defined powers at an infinite base and an infinite exponent. -/
theorem epow_top_top : epow ⊤ ⊤ = some ⊤ := rfl

theorem epow_top_bot : epow ⊤ ⊥ = some 0 := rfl

theorem epow_bot_top : epow ⊥ ⊤ = none := rfl

theorem epow_bot_bot : epow ⊥ ⊥ = none := rfl

/-! ### The value map -/

/-- The exponentiation **value map** `𝒱̂` (paper Def. 4.7). It returns `{0, ∞}` at the
indeterminate-form points `(0, 0)`, `(1, ±∞)` and `(+∞, 0)`, the singleton `{b ^ e}` where the
power is defined, and the empty set elsewhere. -/
def Vhat (b e : EReal) : Finset EReal :=
  if (b = 0 ∧ e = 0) ∨ (b = 1 ∧ (e = ⊤ ∨ e = ⊥)) ∨ (b = ⊤ ∧ e = 0) then {0, ⊤}
  else match epow b e with
    | some c => {c}
    | none => ∅

/-- The indeterminate-form points of exponentiation: `(0, 0)`, `(1, ±∞)` and `(+∞, 0)`. -/
@[reducible] def PowIndet (b e : EReal) : Prop :=
  (b = 0 ∧ e = 0) ∨ (b = 1 ∧ (e = ⊤ ∨ e = ⊥)) ∨ (b = ⊤ ∧ e = 0)

theorem zero_coe : ((0 : ℝ) : EReal) = (0 : EReal) := by exact_mod_cast rfl

theorem one_coe : ((1 : ℝ) : EReal) = (1 : EReal) := by exact_mod_cast rfl

theorem Vhat_eq (b e : EReal) :
    Vhat b e = if PowIndet b e then {0, ⊤} else match epow b e with
      | some c => {c}
      | none => ∅ := rfl

theorem Vhat_nonempty_of_indet {b e : EReal} (h : PowIndet b e) : (Vhat b e).Nonempty := by
  rw [Vhat_eq, ite_eq_left h]
  exact ⟨0, by simp⟩

theorem Vhat_eq_empty_of_not_indet {b e : EReal} (h : ¬ PowIndet b e) (he : epow b e = none) :
    Vhat b e = ∅ := by
  rw [Vhat_eq, ite_eq_right h, he]

theorem Vhat_nonempty_of_epow {b e c : EReal} (he : epow b e = some c) : (Vhat b e).Nonempty := by
  rw [Vhat_eq]
  split_ifs with hi
  · exact ⟨0, by simp⟩
  · rw [he]
    exact ⟨c, by simp⟩

theorem not_PowIndet_coe_coe {r e : ℝ} (hr : r ≠ 0) (hr1 : r ≠ 1) :
    ¬ PowIndet ((r : ℝ) : EReal) ((e : ℝ) : EReal) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hr (by exact_mod_cast h1)
  · exact hr1 (by exact_mod_cast h1)
  · exact EReal.coe_ne_top r h1

theorem not_PowIndet_coe_top {r : ℝ} (hr : r ≠ 0) (hr1 : r ≠ 1) :
    ¬ PowIndet ((r : ℝ) : EReal) ⊤ := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hr (by exact_mod_cast h1)
  · exact hr1 (by exact_mod_cast h1)
  · exact EReal.coe_ne_top r h1

theorem not_PowIndet_coe_bot {r : ℝ} (hr : r ≠ 0) (hr1 : r ≠ 1) :
    ¬ PowIndet ((r : ℝ) : EReal) ⊥ := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hr (by exact_mod_cast h1)
  · exact hr1 (by exact_mod_cast h1)
  · exact EReal.coe_ne_top r h1

/-- No point `(-∞, e)` with a real `e` is indeterminate; in particular `(-∞) ^ 0 = 1`. -/
theorem not_PowIndet_bot_coe {e : ℝ} : ¬ PowIndet ⊥ ((e : ℝ) : EReal) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (0 : ℝ))
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (1 : ℝ))
  · exact absurd h1 bot_ne_top

theorem not_PowIndet_bot_top : ¬ PowIndet ⊥ ⊤ := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (0 : ℝ))
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (1 : ℝ))
  · exact absurd h1 bot_ne_top

theorem not_PowIndet_bot_bot : ¬ PowIndet ⊥ ⊥ := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (0 : ℝ))
  · exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (1 : ℝ))
  · exact absurd h1 bot_ne_top

theorem not_PowIndet_zero_coe {e : ℝ} (he : e ≠ 0) :
    ¬ PowIndet ((0 : ℝ) : EReal) ((e : ℝ) : EReal) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact he (by exact_mod_cast h2)
  · exact (by norm_num : (0 : ℝ) ≠ 1) (by exact_mod_cast h1)
  · exact EReal.coe_ne_top 0 h1

theorem not_PowIndet_zero_bot : ¬ PowIndet ((0 : ℝ) : EReal) ⊥ := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact absurd h2 (by exact_mod_cast EReal.bot_ne_coe (0 : ℝ))
  · exact (by norm_num : (0 : ℝ) ≠ 1) (by exact_mod_cast h1)
  · exact EReal.coe_ne_top 0 h1

/-! ### Defined powers on the admissible domain -/

/-- A positive base has a power for every exponent. -/
theorem Vhat_nonempty_of_pos {x y : EReal} (hx : (0 : EReal) < x) : (Vhat x y).Nonempty := by
  induction x using EReal.rec
  · exact absurd hx (by simp)
  · rename_i r
    have hr : 0 < r := EReal.coe_pos.mp hx
    induction y using EReal.rec
    · by_cases h1 : 1 < r
      · exact Vhat_nonempty_of_epow (by rw [epow_coe_bot, ite_eq_left h1])
      · by_cases h2 : 0 < r ∧ r < 1
        · exact Vhat_nonempty_of_epow (by rw [epow_coe_bot, ite_eq_right h1, ite_eq_left h2])
        · have hr1 : r = 1 := by
            rcases lt_trichotomy r 1 with h | h | h
            · exact absurd ⟨hr, h⟩ h2
            · exact h
            · exact absurd h h1
          subst hr1
          rw [one_coe]
          exact Vhat_nonempty_of_indet (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    · rename_i e
      exact Vhat_nonempty_of_epow (c := ((r ^ e : ℝ) : EReal))
        (by rw [epow_of_real, ite_eq_left hr])
    · by_cases h1 : 1 < r
      · exact Vhat_nonempty_of_epow (by rw [epow_coe_top, ite_eq_left h1])
      · by_cases h2 : r < 1 ∧ 0 ≤ r
        · exact Vhat_nonempty_of_epow (by rw [epow_coe_top, ite_eq_right h1, ite_eq_left h2])
        · have hr1 : r = 1 := by
            rcases lt_trichotomy r 1 with h | h | h
            · exact absurd ⟨h, hr.le⟩ h2
            · exact h
            · exact absurd h h1
          subst hr1
          rw [one_coe]
          exact Vhat_nonempty_of_indet (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  · induction y using EReal.rec
    · exact Vhat_nonempty_of_epow epow_top_bot
    · rename_i e
      by_cases h1 : 0 < e
      · exact Vhat_nonempty_of_epow (by rw [epow_top_coe, ite_eq_left h1])
      · by_cases h2 : e < 0
        · exact Vhat_nonempty_of_epow (by rw [epow_top_coe, ite_eq_right h1, ite_eq_left h2])
        · have he0 : e = 0 := by
            rcases lt_trichotomy e 0 with h | h | h
            · exact absurd h h2
            · exact h
            · exact absurd h h1
          subst he0
          rw [zero_coe]
          exact Vhat_nonempty_of_indet (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Vhat_nonempty_of_epow epow_top_top

/-- A nonnegative base has a power for every nonnegative exponent. -/
theorem Vhat_nonempty_of_nonneg {x y : EReal} (hx : (0 : EReal) ≤ x) (hy : (0 : EReal) ≤ y) :
    (Vhat x y).Nonempty := by
  induction x using EReal.rec
  · exact absurd hx (by simp)
  · rename_i r
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hx
    rcases lt_or_eq_of_le hr with hr | hr
    · exact Vhat_nonempty_of_pos (EReal.coe_pos.mpr hr)
    · induction y using EReal.rec
      · exact absurd hy (by simp)
      · rename_i e
        have he : 0 ≤ e := EReal.coe_nonneg.mp hy
        rcases lt_or_eq_of_le he with he | he
        · subst hr
          exact Vhat_nonempty_of_epow (c := (0 : EReal))
            (by rw [epow_of_real, ite_eq_right (by linarith : ¬ (0 : ℝ) < 0), ite_eq_left rfl,
              ite_eq_left he])
        · rw [← hr, ← he, zero_coe]
          exact Vhat_nonempty_of_indet (Or.inl ⟨rfl, rfl⟩)
      · subst hr
        exact Vhat_nonempty_of_epow (c := (0 : EReal))
          (by rw [epow_coe_top, ite_eq_right (by linarith : ¬ (1 : ℝ) < 0),
            ite_eq_left ⟨by linarith, le_rfl⟩])
  · induction y using EReal.rec
    · exact absurd hy (by simp)
    · rename_i e
      have he : 0 ≤ e := EReal.coe_nonneg.mp hy
      rcases lt_or_eq_of_le he with he | he
      · exact Vhat_nonempty_of_epow (by rw [epow_top_coe, ite_eq_left he])
      · rw [← he, zero_coe]
        exact Vhat_nonempty_of_indet (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Vhat_nonempty_of_epow epow_top_top

/-- A point `{n}` with a natural exponent `n` is admissible with every base. -/
theorem Vhat_nonempty_of_coe_nat {x : EReal} {n : ℕ} (y : EReal) (hy : y = ((n : ℝ) : EReal)) :
    (Vhat x y).Nonempty := by
  subst hy
  have hnR : ((n : ℝ) : ℝ) = ⌊((n : ℝ) : ℝ)⌋ := by exact_mod_cast (Int.floor_natCast n).symm
  induction x using EReal.rec
  · by_cases h : (0 : ℝ) < (n : ℝ)
    · exact Vhat_nonempty_of_epow
        (by rw [epow_bot_coe, ite_eq_left hnR, ite_eq_left h])
    · have hn0 : n = 0 := Nat.cast_eq_zero.mp (le_antisymm (not_lt.mp h) (Nat.cast_nonneg n))
      subst hn0
      rw [Nat.cast_zero]
      exact Vhat_nonempty_of_epow epow_bot_zero
  · rename_i r
    by_cases hr : 0 < r
    · exact Vhat_nonempty_of_pos (EReal.coe_pos.mpr hr)
    · by_cases hr0 : r = 0
      · subst hr0
        by_cases h : (0 : ℝ) < (n : ℝ)
        · exact Vhat_nonempty_of_epow (c := (0 : EReal))
            (by rw [epow_of_real, ite_eq_right (by linarith : ¬ (0 : ℝ) < 0), ite_eq_left rfl,
              ite_eq_left h])
        · have hn0 : n = 0 :=
            Nat.cast_eq_zero.mp (le_antisymm (not_lt.mp h) (Nat.cast_nonneg n))
          subst hn0
          rw [Nat.cast_zero, zero_coe]
          exact Vhat_nonempty_of_indet (Or.inl ⟨rfl, rfl⟩)
      · exact Vhat_nonempty_of_epow
          (by rw [epow_of_real, ite_eq_right hr, ite_eq_right hr0, ite_eq_left hnR])
  · by_cases h : (0 : ℝ) < (n : ℝ)
    · exact Vhat_nonempty_of_epow (by rw [epow_top_coe, ite_eq_left h])
    · have hn0 : n = 0 := Nat.cast_eq_zero.mp (le_antisymm (not_lt.mp h) (Nat.cast_nonneg n))
      subst hn0
      rw [Nat.cast_zero, zero_coe]
      exact Vhat_nonempty_of_indet (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- A point `{n}` with a negative integer exponent `n` is admissible with every base that does
not contain `0`. -/
theorem Vhat_nonempty_of_coe_zneg {x : EReal} {n : ℤ} (y : EReal) (hy : y = ((n : ℝ) : EReal))
    (hn : (n : ℝ) < 0) (hx : x ≠ (0 : EReal)) : (Vhat x y).Nonempty := by
  subst hy
  have hnR : ((n : ℝ) : ℝ) = ⌊((n : ℝ) : ℝ)⌋ := by exact_mod_cast (Int.floor_intCast (n : ℤ)).symm
  induction x using EReal.rec
  · exact Vhat_nonempty_of_epow
      (by rw [epow_bot_coe, ite_eq_left hnR, ite_eq_right (by linarith), ite_eq_left hn])
  · rename_i r
    by_cases hr : 0 < r
    · exact Vhat_nonempty_of_epow (by rw [epow_of_real, ite_eq_left hr])
    · have hr0 : r ≠ 0 := fun hr0 => hx (by rw [hr0]; exact zero_coe)
      exact Vhat_nonempty_of_epow
        (by rw [epow_of_real, ite_eq_right hr, ite_eq_right hr0, ite_eq_left hnR])
  · exact Vhat_nonempty_of_epow
      (by rw [epow_top_coe, ite_eq_right (by linarith), ite_eq_left hn])

/-! ### The admissible domain -/

/-- The **admissible domain** of exponentiation (paper Def. 4.7): the base is strictly positive,
or the base and the exponent are nonnegative, or the exponent is a single nonnegative integer, or
the exponent is a single negative integer and the base does not contain `0`. -/
def Admissible (I E : IntervalNumber) : Prop :=
  (0 : EReal) < I.lo ∨ ((0 : EReal) ≤ I.lo ∧ (0 : EReal) ≤ E.lo) ∨
    (E.lo = E.hi ∧ ∃ n : ℕ, E.lo = (n : EReal)) ∨
    (E.lo = E.hi ∧ ∃ n : ℤ, (n : ℝ) < 0 ∧ E.lo = ((n : ℝ) : EReal) ∧ (0 : EReal) ∉ I.toSet)

theorem mem_toSet_lo (I : IntervalNumber) : I.lo ∈ I.toSet :=
  Set.mem_Icc.mpr ⟨le_rfl, I.lo_le_hi⟩

theorem mem_toSet_hi (I : IntervalNumber) : I.hi ∈ I.toSet :=
  Set.mem_Icc.mpr ⟨I.lo_le_hi, le_rfl⟩

/-- **Paper Def. 4.7**: on the admissible domain, every point of `I × E` lies in the domain of
`𝒱̂`, so the image set is nonempty. -/
theorem Vhat_nonempty_of_admissible {I E : IntervalNumber} (h : Admissible I E) {x y : EReal}
    (hx : x ∈ I.toSet) (hy : y ∈ E.toSet) : (Vhat x y).Nonempty := by
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
  rcases h with h | ⟨h1, h2⟩ | ⟨hE, n, hn⟩ | ⟨hE, n, hn0, hn, h0⟩
  · exact Vhat_nonempty_of_pos (lt_of_lt_of_le h hx1)
  · exact Vhat_nonempty_of_nonneg (h1.trans hx1) (h2.trans hy1)
  · have hyE : y = E.lo := by rw [hE]; exact le_antisymm hy2 (hE.symm.le.trans hy1)
    rw [hyE, hn]
    exact Vhat_nonempty_of_coe_nat _ rfl
  · have hyE : y = E.lo := by rw [hE]; exact le_antisymm hy2 (hE.symm.le.trans hy1)
    rw [hyE, hn]
    exact Vhat_nonempty_of_coe_zneg _ rfl hn0 (fun hx0 => h0 (hx0 ▸ hx))

/-! ### Off the admissible domain -/

/-- A point of the extended line below `0` is `-∞` or a negative real. -/
theorem eq_bot_or_neg_coe_of_lt_zero {x : EReal} (h : x < (0 : EReal)) :
    x = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ x = (r : EReal) := by
  induction x using EReal.rec
  · exact Or.inl rfl
  · rename_i r
    exact Or.inr ⟨r, by exact_mod_cast h, rfl⟩
  · exact absurd h (by simp)

/-- A point of the extended line that is neither `-∞` nor `+∞` is a real. -/
theorem exists_coe_of_ne_bot_of_ne_top {x : EReal} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ∃ r : ℝ, x = (r : EReal) := by
  induction x using EReal.rec
  · exact absurd rfl hb
  · rename_i r
    exact ⟨r, rfl⟩
  · exact absurd rfl ht

/-- `0` has no negative power. -/
theorem Vhat_zero_eq_empty_of_neg {y : EReal} (hy : y < (0 : EReal)) :
    Vhat ((0 : ℝ) : EReal) y = ∅ := by
  rcases eq_bot_or_neg_coe_of_lt_zero hy with rfl | ⟨e, he, rfl⟩
  · exact Vhat_eq_empty_of_not_indet not_PowIndet_zero_bot
      (by rw [epow_coe_bot]; norm_num)
  · exact Vhat_eq_empty_of_not_indet (not_PowIndet_zero_coe he.ne)
      (by rw [epow_of_real, ite_eq_right (by linarith : ¬ (0 : ℝ) < 0), ite_eq_left rfl,
        ite_eq_right (show ¬ (0 : ℝ) < e by linarith)])

/-- A negative real is not `1`. -/
theorem ne_one_of_neg {r : ℝ} (hr : r < 0) : r ≠ 1 := by
  intro h1
  rw [h1] at hr
  linarith

/-- A negative real base, or `-∞`, has no power at a real exponent that is not an integer. -/
theorem Vhat_eq_empty_of_lt_zero_of_not_int {x : EReal}
    (hx : x = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ x = (r : EReal)) {e : ℝ}
    (he : ∀ n : ℤ, e ≠ (n : ℝ)) : Vhat x ((e : ℝ) : EReal) = ∅ := by
  have hfloor : (e : ℝ) ≠ ⌊(e : ℝ)⌋ := fun h => he ⌊e⌋ h
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact Vhat_eq_empty_of_not_indet not_PowIndet_bot_coe
      (by rw [epow_bot_coe, ite_eq_right hfloor])
  · exact Vhat_eq_empty_of_not_indet (not_PowIndet_coe_coe (ne_of_lt hr) (ne_one_of_neg hr))
      (by rw [epow_of_real, ite_eq_right (lt_asymm hr), ite_eq_right (ne_of_lt hr),
        ite_eq_right hfloor])

/-- A negative real base, or `-∞`, has no power at the exponent `+∞`. -/
theorem Vhat_eq_empty_of_lt_zero_top {x : EReal}
    (hx : x = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ x = (r : EReal)) : Vhat x ⊤ = ∅ := by
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact Vhat_eq_empty_of_not_indet not_PowIndet_bot_top epow_bot_top
  · exact Vhat_eq_empty_of_not_indet (not_PowIndet_coe_top (ne_of_lt hr) (ne_one_of_neg hr))
      (by rw [epow_coe_top, ite_eq_right (fun h1 => lt_irrefl r
          (hr.trans_le (zero_le_one.trans h1.le))),
        ite_eq_right (fun h2 => lt_irrefl r (hr.trans_le h2.2))])

/-- A negative real base, or `-∞`, has no power at the exponent `-∞`. -/
theorem Vhat_eq_empty_of_lt_zero_bot {x : EReal}
    (hx : x = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ x = (r : EReal)) : Vhat x ⊥ = ∅ := by
  rcases hx with rfl | ⟨r, hr, rfl⟩
  · exact Vhat_eq_empty_of_not_indet not_PowIndet_bot_bot epow_bot_bot
  · exact Vhat_eq_empty_of_not_indet (not_PowIndet_coe_bot (ne_of_lt hr) (ne_one_of_neg hr))
      (by rw [epow_coe_bot, ite_eq_right (fun h1 => lt_irrefl r
          (hr.trans_le (zero_le_one.trans h1.le))),
        ite_eq_right (fun h2 => lt_irrefl r (hr.trans_le h2.1.le))])

/-- The lower endpoint of a base interval whose lower endpoint is negative is `-∞` or a negative
real. -/
theorem lo_eq_bot_or_neg_coe_of_lt_zero {I : IntervalNumber} (h : I.lo < (0 : EReal)) :
    I.lo = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ I.lo = (r : EReal) :=
  eq_bot_or_neg_coe_of_lt_zero h

/-- **Paper Def. 4.7**: off the admissible domain, some point of `I × E` has no power. -/
theorem exists_vhat_eq_empty_of_not_admissible {I E : IntervalNumber} (h : ¬ Admissible I E) :
    ∃ x ∈ I.toSet, ∃ y ∈ E.toSet, Vhat x y = ∅ := by
  by_cases h1 : (0 : EReal) < I.lo
  · exact absurd (show Admissible I E from Or.inl h1) h
  by_cases h2 : (0 : EReal) ≤ I.lo ∧ (0 : EReal) ≤ E.lo
  · exact absurd (show Admissible I E from Or.inr (Or.inl h2)) h
  by_cases h3 : E.lo = E.hi ∧ ∃ n : ℕ, E.lo = (n : EReal)
  · exact absurd (show Admissible I E from Or.inr (Or.inr (Or.inl h3))) h
  have h4 : ¬ (E.lo = E.hi ∧ ∃ n : ℤ, (n : ℝ) < 0 ∧ E.lo = ((n : ℝ) : EReal) ∧
      (0 : EReal) ∉ I.toSet) := fun h4 =>
        h (show Admissible I E from Or.inr (Or.inr (Or.inr h4)))
  have hlo : I.lo ≤ (0 : EReal) := not_lt.mp h1
  -- The base contains `0`: the lower endpoint of the exponent is negative.
  by_cases hlo0 : I.lo = (0 : EReal)
  · have h0mem : (0 : EReal) ∈ I.toSet := by
      rw [← hlo0]; exact mem_toSet_lo I
    have hE : E.lo < (0 : EReal) := by
      have hE0 : ¬ (0 : EReal) ≤ E.lo := fun hE0 => h2 ⟨hlo0.symm.le, hE0⟩
      exact not_le.mp hE0
    refine ⟨(0 : EReal), h0mem, E.lo, mem_toSet_lo E, ?_⟩
    rw [← zero_coe]
    exact Vhat_zero_eq_empty_of_neg hE
  have hlt : I.lo < (0 : EReal) := lt_of_le_of_ne hlo hlo0
  obtain hneg : I.lo = ⊥ ∨ ∃ r : ℝ, r < 0 ∧ I.lo = (r : EReal) :=
    lo_eq_bot_or_neg_coe_of_lt_zero hlt
  -- The exponent reaches `+∞`.
  by_cases htop : E.hi = ⊤
  · have hhi : E.hi ∈ E.toSet := mem_toSet_hi E
    rw [htop] at hhi
    refine ⟨I.lo, mem_toSet_lo I, ⊤, hhi, ?_⟩
    rcases hneg with hb | ⟨r, hr, hrE⟩
    · rw [hb]; exact Vhat_eq_empty_of_lt_zero_top (Or.inl rfl)
    · rw [hrE]; exact Vhat_eq_empty_of_lt_zero_top (Or.inr ⟨r, hr, rfl⟩)
  -- The exponent reaches `-∞`.
  by_cases hbot : E.lo = ⊥
  · have hlo' : E.lo ∈ E.toSet := mem_toSet_lo E
    rw [hbot] at hlo'
    refine ⟨I.lo, mem_toSet_lo I, ⊥, hlo', ?_⟩
    rcases hneg with hb | ⟨r, hr, hrE⟩
    · rw [hb]; exact Vhat_eq_empty_of_lt_zero_bot (Or.inl rfl)
    · rw [hrE]; exact Vhat_eq_empty_of_lt_zero_bot (Or.inr ⟨r, hr, rfl⟩)
  -- The exponent is a real interval `[e0, e1]`.
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, E.lo = (e0 : EReal) :=
    exists_coe_of_ne_bot_of_ne_top hbot
      (fun ht => htop (top_le_iff.mp (by rw [← ht]; exact E.lo_le_hi)))
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, E.hi = (e1 : EReal) :=
    exists_coe_of_ne_bot_of_ne_top
      (fun hb => hbot (le_bot_iff.mp (by rw [← hb]; exact E.lo_le_hi))) htop
  have hle : (e0 : EReal) ≤ (e1 : EReal) := by rw [← he0, ← he1]; exact E.lo_le_hi
  have he0le : e0 ≤ e1 := EReal.coe_le_coe_iff.mp hle
  -- An undefined point `(I.lo, e)` for a non-integer real `e` of the exponent interval.
  have key (e : ℝ) (he : ∀ n : ℤ, e ≠ (n : ℝ)) (hemem : (e : EReal) ∈ E.toSet) :
      ∃ x ∈ I.toSet, ∃ y ∈ E.toSet, Vhat x y = ∅ := by
    refine ⟨I.lo, mem_toSet_lo I, (e : EReal), hemem, ?_⟩
    rcases hneg with hb | ⟨r, hr, hrE⟩
    · rw [hb]; exact Vhat_eq_empty_of_lt_zero_of_not_int (Or.inl rfl) he
    · rw [hrE]; exact Vhat_eq_empty_of_lt_zero_of_not_int (Or.inr ⟨r, hr, rfl⟩) he
  by_cases he0int : ∃ n : ℤ, e0 = (n : ℝ)
  · obtain ⟨n, hn⟩ := he0int
    by_cases hpt : E.lo = E.hi
    · -- the exponent is the point `{n}`
      by_cases hn0 : (0 : ℝ) ≤ (n : ℝ)
      · have hnN : (n : ℝ) = ((Int.toNat n : ℕ) : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ) (Int.toNat n),
            Int.toNat_of_nonneg (a := n) (by exact_mod_cast hn0)]
        refine absurd (Or.inr (Or.inr (Or.inl ⟨hpt, Int.toNat n, ?_⟩)) : Admissible I E) h
        rw [he0, hn, hnN]
        exact_mod_cast (rfl : (Int.toNat n : ℕ) = Int.toNat n)
      · have hnn : (n : ℝ) < 0 := lt_of_not_ge hn0
        by_cases h0mem : (0 : EReal) ∈ I.toSet
        · refine ⟨(0 : EReal), h0mem, E.lo, mem_toSet_lo E, ?_⟩
          rw [he0, hn, ← zero_coe]
          exact Vhat_zero_eq_empty_of_neg (by exact_mod_cast hnn)
        · exact absurd (show Admissible I E from Or.inr (Or.inr (Or.inr
            ⟨hpt, n, hnn, by rw [he0, hn], h0mem⟩))) h
    · -- the exponent interval is not a point: it contains a real that is not an integer
      have he0lt : e0 < e1 := by
        rcases lt_or_eq_of_le he0le with h | h
        · exact h
        · exact absurd (show E.lo = E.hi by rw [he0, he1, h]) hpt
      obtain ⟨e, hemem, heint⟩ :
          ∃ e : ℝ, (e : EReal) ∈ E.toSet ∧ ∀ m : ℤ, e ≠ (m : ℝ) := by
        by_cases he1int : ∃ m : ℤ, e1 = (m : ℝ)
        · obtain ⟨m, hm⟩ := he1int
          have hnm : n < m := by rw [hn, hm] at he0lt; exact_mod_cast he0lt
          refine ⟨e0 + 1 / 2, ?_, ?_⟩
          · show ((e0 + 1 / 2 : ℝ) : EReal) ∈ Set.Icc E.lo E.hi
            rw [he0, he1]
            refine Set.mem_Icc.mpr ⟨EReal.coe_le_coe (by linarith), EReal.coe_le_coe ?_⟩
            have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
              exact_mod_cast (show n + 1 ≤ m by omega)
            rw [hn, hm]
            linarith
          · intro k hk
            rw [hn] at hk
            have hz : ((2 * (k - n) : ℤ) : ℝ) = 1 := by push_cast; linarith
            have h1 : (2 * (k - n) : ℤ) = 1 := by exact_mod_cast hz
            omega
        · refine ⟨e1, ?_, fun k hk => he1int ⟨k, hk⟩⟩
          show ((e1 : ℝ) : EReal) ∈ Set.Icc E.lo E.hi
          rw [he0, he1]
          exact Set.mem_Icc.mpr ⟨EReal.coe_le_coe he0le, le_rfl⟩
      exact key e heint hemem
  · exact key e0 (fun m hm => he0int ⟨m, hm⟩)
      (by show ((e0 : ℝ) : EReal) ∈ Set.Icc E.lo E.hi
          have h1 : (e0 : EReal) ≤ E.hi := by rw [← he0]; exact E.lo_le_hi
          exact Set.mem_Icc.mpr ⟨he0.le, h1⟩)

/-- **Paper Def. 4.7**: the admissible domain consists exactly of the pairs on which every point
of `I × E` has a defined power. -/
theorem admissible_iff (I E : IntervalNumber) :
    Admissible I E ↔ ∀ x ∈ I.toSet, ∀ y ∈ E.toSet, (Vhat x y).Nonempty := by
  refine ⟨fun h x hx y hy => Vhat_nonempty_of_admissible h hx hy, fun h => ?_⟩
  by_contra hn
  obtain ⟨x, hx, y, hy, hempty⟩ := exists_vhat_eq_empty_of_not_admissible hn
  exact (h x hx y hy).ne_empty hempty

/-! ### The power of two interval numbers -/

open Classical in
/-- The power of two interval numbers (paper Def. 4.7): on the admissible domain, the hull of
the image set `𝒮(I, E) = ⋃_{x ∈ I, y ∈ E} 𝒱̂(x, y)`; `none` outside the admissible domain. -/
def pow (I E : IntervalNumber) : Option IntervalNumber :=
  if Admissible I E then hullSet (imageWith Vhat I E) else none

/-- On the admissible domain the image set is nonempty. -/
theorem imageWith_pow_nonempty {I E : IntervalNumber} (h : Admissible I E) :
    (imageWith Vhat I E).Nonempty := by
  obtain ⟨a, ha⟩ := Vhat_nonempty_of_admissible h (mem_toSet_lo I) (mem_toSet_lo E)
  exact ⟨a, mem_imageWith (mem_toSet_lo I) (mem_toSet_lo E) ha⟩

theorem pow_of_admissible {I E : IntervalNumber} (h : Admissible I E) :
    pow I E = hullSet (imageWith Vhat I E) := by
  rw [pow, ite_eq_left h]

/-- **Paper Def. 4.7**: `I ^ E` is defined exactly on the admissible domain. -/
theorem pow_eq_none_iff (I E : IntervalNumber) : pow I E = none ↔ ¬ Admissible I E := by
  rw [pow]
  split_ifs with h
  · rw [hullSet, dite_eq_left (imageWith_pow_nonempty h)]
    simp [h]
  · simp [h]

theorem pow_isSome_of_admissible {I E : IntervalNumber} (h : Admissible I E) :
    ∃ R, pow I E = some R := by
  rw [pow_of_admissible h, hullSet, dite_eq_left (imageWith_pow_nonempty h)]
  exact ⟨_, rfl⟩

/-- On point intervals, the power is the hull of the value map at the single point. -/
theorem pow_point_point (a b : EReal) :
    pow (point a) (point b) = hullSet ((Vhat a b : Set EReal)) := by
  rw [pow]
  split_ifs with h
  · simp [imageWith, toSet]
  · obtain ⟨x, hx, y, hy, hempty⟩ := exists_vhat_eq_empty_of_not_admissible h
    have hxa : x = a := le_antisymm ((Set.mem_Icc.mp hx).2) (Set.mem_Icc.mp hx).1
    have hyb : y = b := le_antisymm ((Set.mem_Icc.mp hy).2) (Set.mem_Icc.mp hy).1
    rw [← hxa, ← hyb, hempty] at *
    simp [hullSet]

theorem Vhat_zero_zero : Vhat 0 0 = {0, ∞} := by simp [Vhat]

theorem Vhat_one_top : Vhat 1 ∞ = {0, ∞} := by
  simp [Vhat, one_ne_top]

theorem Vhat_top_zero : Vhat ∞ 0 = {0, ∞} := by simp [Vhat]

/-- `(-∞) ^ 0 = 1`: the point `(-∞, 0)` is not an indeterminate form. -/
theorem Vhat_bot_zero : Vhat ⊥ (0 : EReal) = {1} := by
  rw [← zero_coe, Vhat_eq, ite_eq_right not_PowIndet_bot_coe, epow_bot_zero]

end IntervalNumber

end
