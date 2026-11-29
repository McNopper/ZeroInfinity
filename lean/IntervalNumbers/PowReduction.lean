module

public import IntervalNumbers.Pow
public import IntervalNumbers.Order

@[expose] public section

/-!
# Reduction formulas for integer exponents (paper §4.7)

After Definition 4.7 the paper reduces the power `I ^ E` to formulas in the endpoints of `I` when
`E` is the point `{n}` of an integer `n`. This file proves those formulas, together with the rows
of the table of defined powers for real bases.

* Exponent `0`: `I[0, ∞]` if `I` contains `0` or `+∞` (the pairs `(0, 0)` and `(+∞, 0)` are
  indeterminate), and `I[1, 1]` otherwise; in particular `(-∞) ^ 0 = 1`.
* Positive exponent and base in `I[0, ∞]`: the endpoint powers. Odd positive exponent and any
  base: the endpoint powers.
* Positive even exponent and base in `I[-∞, 0]`: the endpoint powers, exchanged.
* Positive even exponent and base strictly containing `0`: `I[0, max]`. The lower endpoint `0` is
  attained in the interior of `I`, which is why Definition 4.7 takes the hull of the image set
  and not of the corners.
* Negative exponent and base not containing `0`: the endpoint powers, ordered by the sign of the
  base and the parity of the exponent.

## Main declarations

* `IntervalNumber.powk`, `IntervalNumber.powi`: the powers `x ^ k` (`k : ℕ`) and `x ^ n`
  (`n : ℤ`) of the table of defined powers, on the extended real line;
* `IntervalNumber.epow_coe_int`, `IntervalNumber.epow_coe_nat`: the rows of the table of defined
  powers for integer exponents (its defining equations are in `Pow.lean`);
* `IntervalNumber.pow_zero_exponent`, `IntervalNumber.pow_mono_nonneg`,
  `IntervalNumber.pow_odd`, `IntervalNumber.pow_even_nonpos`, `IntervalNumber.pow_even_span`,
  `IntervalNumber.pow_zneg_pos`, `IntervalNumber.pow_zneg_neg_odd`,
  `IntervalNumber.pow_zneg_neg_even`: the reduction formulas.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The table of defined powers -/

/-! ### The table of defined powers at integer exponents

The defining equations of `epow` are stated in `Pow.lean` (`epow_of_real`, `epow_top_coe`,
`epow_bot_coe`). Here are the instances for integer exponents. -/

/-- **Table of defined powers, integer exponents**: a nonzero real base has the power `b ^ n`
for every integer `n`, negative bases included. -/
theorem epow_coe_int {x : ℝ} {n : ℤ} (hx : x ≠ 0) :
    epow ((x : ℝ) : EReal) ((n : ℝ) : EReal) = some (((x ^ n : ℝ) : EReal)) := by
  rw [epow_of_real]
  by_cases h1 : 0 < x
  · rw [ite_eq_left h1]
    exact congrArg some (congrArg (fun r : ℝ => (r : EReal)) (Real.rpow_intCast x n))
  · rw [ite_eq_right h1, ite_eq_right hx,
      ite_eq_left (by exact_mod_cast (Int.floor_intCast (n : ℤ)).symm), Int.floor_intCast]

/-- **Table of defined powers, natural exponents**: for `k > 0`, every real base has the power
`x ^ k`. -/
theorem epow_coe_nat {x : ℝ} {k : ℕ} (hk : 0 < k) :
    epow ((x : ℝ) : EReal) ((k : ℝ) : EReal) = some (((x ^ k : ℝ) : EReal)) := by
  by_cases hx : x = 0
  · subst hx
    rw [epow_of_real, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl,
      ite_eq_left (by exact_mod_cast hk), zero_pow hk.ne']
    rfl
  · have hkz : ((k : ℝ) : EReal) = (((k : ℤ) : ℝ) : EReal) :=
      congrArg (fun r : ℝ => (r : EReal)) (Int.cast_natCast k)
    rw [hkz, epow_coe_int hx, zpow_natCast]

/-! ### Powers on the extended real line -/

/-- The power `x ^ k` with natural exponent `k` on the extended real line (the table of defined
powers): the real power on `ℝ`, `(+∞) ^ k = +∞`, and `(-∞) ^ k = +∞` for even `k > 0`, `-∞` for odd
`k`. For `k = 0` an infinite base returns an infinite value, whereas the table has `(-∞) ^ 0 = 1`
and no value at `(+∞, 0)`; this return value is never used, since the exponent `0` is read off
`epow` (`epow_bot_zero`). -/
def powk (k : ℕ) : EReal → EReal
  | (r : ℝ) => ((r ^ k : ℝ) : EReal)
  | ⊥ => if Even (k : ℤ) then ⊤ else ⊥
  | ⊤ => ⊤

/-- The power `x ^ n` with integer exponent `n` on the extended real line (the table of defined
powers). For `n = 0` an infinite base returns an infinite value, whereas the table has
`(-∞) ^ 0 = 1` and no value at `(+∞, 0)`; this return value is never used, since the exponent `0`
is read off `epow` (`epow_bot_zero`). -/
def powi (n : ℤ) : EReal → EReal
  | (r : ℝ) => ((r ^ n : ℝ) : EReal)
  | ⊥ => if 0 < n then (if Even n then ⊤ else ⊥) else if n < 0 then 0 else ⊥
  | ⊤ => if 0 < n then ⊤ else if n < 0 then 0 else ⊤

@[simp] theorem powk_coe (k : ℕ) (r : ℝ) : powk k ((r : ℝ) : EReal) = ((r ^ k : ℝ) : EReal) := rfl
@[simp] theorem powk_bot (k : ℕ) : powk k ⊥ = if Even (k : ℤ) then ⊤ else ⊥ := rfl
@[simp] theorem powk_top (k : ℕ) : powk k ⊤ = ⊤ := rfl

@[simp] theorem powi_coe (n : ℤ) (r : ℝ) : powi n ((r : ℝ) : EReal) = ((r ^ n : ℝ) : EReal) := rfl
@[simp] theorem powi_bot (n : ℤ) :
    powi n ⊥ = if 0 < n then (if Even n then ⊤ else ⊥) else if n < 0 then 0 else ⊥ := rfl
@[simp] theorem powi_top (n : ℤ) : powi n ⊤ = if 0 < n then ⊤ else if n < 0 then 0 else ⊤ := rfl

/-! ### The value map at real exponents -/

/-- At a real base and a real exponent other than the indeterminate point `(0, 0)`, the value
map is the singleton of the defined power. -/
theorem Vhat_coe_coe {x e : ℝ} (h : x ≠ 0 ∨ e ≠ 0) {c : EReal}
    (he : epow ((x : ℝ) : EReal) ((e : ℝ) : EReal) = some c) :
    Vhat ((x : ℝ) : EReal) ((e : ℝ) : EReal) = {c} := by
  have hne : ¬ ((((x : ℝ) : EReal) = 0 ∧ ((e : ℝ) : EReal) = 0) ∨
      (((x : ℝ) : EReal) = 1 ∧ (((e : ℝ) : EReal) = ⊤ ∨ ((e : ℝ) : EReal) = ⊥)) ∨
      (((x : ℝ) : EReal) = ⊤ ∧ ((e : ℝ) : EReal) = 0)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h with h | h
      · exact h (by exact_mod_cast h1)
      · exact h (by exact_mod_cast h2)
    · rcases h2 with h2 | h2
      · exact EReal.coe_ne_top e h2
      · exact EReal.coe_ne_bot e h2
    · exact EReal.coe_ne_top x h1
  unfold Vhat
  rw [ite_eq_right hne, he]

/-- At an infinite base and a nonzero real exponent, the value map is the singleton of the
defined power. -/
theorem Vhat_mem_top_bot {x : EReal} {e : ℝ} (he : e ≠ 0) (hx : x = ⊤ ∨ x = ⊥) {c : EReal}
    (h : epow x ((e : ℝ) : EReal) = some c) : Vhat x ((e : ℝ) : EReal) = {c} := by
  have hne : ¬ ((x = 0 ∧ ((e : ℝ) : EReal) = 0) ∨
      (x = 1 ∧ (((e : ℝ) : EReal) = ⊤ ∨ ((e : ℝ) : EReal) = ⊥)) ∨
      (x = ⊤ ∧ ((e : ℝ) : EReal) = 0)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases hx with hx | hx
      · subst hx
        exact absurd h1 (by exact_mod_cast EReal.top_ne_coe (0 : ℝ))
      · subst hx
        exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (0 : ℝ))
    · rcases hx with hx | hx
      · subst hx
        exact absurd h1 (by exact_mod_cast EReal.top_ne_coe (1 : ℝ))
      · subst hx
        exact absurd h1 (by exact_mod_cast EReal.bot_ne_coe (1 : ℝ))
    · exact he (by exact_mod_cast h2)
  unfold Vhat
  rw [ite_eq_right hne, h]

/-- **The value map at a natural exponent**: for `k > 0`, `𝒱̂(x, k)` is the singleton of the
defined power `x ^ k`, for every `x`. -/
theorem Vhat_coe_nat {k : ℕ} (hk : 0 < k) (x : EReal) :
    Vhat x ((k : ℝ) : EReal) = {powk k x} := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfloor : (k : ℝ) = ⌊(k : ℝ)⌋ := by exact_mod_cast (Int.floor_natCast k).symm
  induction x using EReal.rec
  · refine Vhat_mem_top_bot hk0 (Or.inr rfl) ?_
    rw [epow_bot_coe, ite_eq_left hfloor, ite_eq_left hkpos, Int.floor_natCast]
    rfl
  · exact Vhat_coe_coe (Or.inr hk0) (epow_coe_nat hk)
  · refine Vhat_mem_top_bot hk0 (Or.inl rfl) ?_
    rw [epow_top_coe, ite_eq_left hkpos]
    rfl

/-! ### The image set of a natural exponent -/

/-- A natural number has the same image in the extended reals along both cast paths. -/
theorem nat_coe (k : ℕ) : ((k : ℝ) : EReal) = (k : EReal) := by exact_mod_cast rfl

/-- A point `{k}` with a natural exponent `k` is admissible with every base. -/
theorem admissible_nat (I : IntervalNumber) (k : ℕ) : Admissible I (point (k : EReal)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, k, (nat_coe k).symm⟩))

theorem admissible_nat' (I : IntervalNumber) (k : ℕ) :
    Admissible I (point ((k : ℝ) : EReal)) := by
  rw [nat_coe]
  exact admissible_nat I k

/-- The point `{0}` is admissible with every base. -/
theorem admissible_zero (I : IntervalNumber) : Admissible I (point (0 : EReal)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, 0, by exact_mod_cast rfl⟩))

/-- A point `{n}` with a negative integer exponent `n` is admissible with every base that does
not contain `0`. -/
theorem admissible_zneg (I : IntervalNumber) {n : ℤ} (hn : (n : ℝ) < 0)
    (h0 : (0 : EReal) ∉ I.toSet) : Admissible I (point ((n : ℝ) : EReal)) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, n, hn, rfl, h0⟩))

/-- For a natural exponent `k > 0`, the image set is the image of the base interval under
`x ↦ x ^ k`. -/
theorem imageWith_pow_nat (I : IntervalNumber) {k : ℕ} (hk : 0 < k) :
    imageWith Vhat I (point ((k : ℝ) : EReal)) = Set.image (powk k) I.toSet := by
  ext c
  constructor
  · intro hc
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨y, hy, hc⟩ := Set.mem_iUnion₂.mp hxy
    have hyk : y = ((k : ℝ) : EReal) := by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hy
      exact le_antisymm h2 h1
    subst hyk
    rw [Vhat_coe_nat hk, Finset.mem_coe, Finset.mem_singleton] at hc
    exact ⟨x, hx, hc.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine mem_imageWith (y := ((k : ℝ) : EReal)) hx ?_ ?_
    · exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    · rw [Vhat_coe_nat hk]
      exact Finset.mem_singleton_self _

theorem pow_nat_eq (I : IntervalNumber) {k : ℕ} (hk : 0 < k) :
    pow I (point ((k : ℝ) : EReal)) = hullSet (Set.image (powk k) I.toSet) := by
  rw [pow_of_admissible (admissible_nat' I k), imageWith_pow_nat I hk]

/-- If `a` and `b` lie in `S` and their images under `f` bracket the image of `S`, the hull of
the image is the interval number with those images as endpoints. -/
theorem hullSet_image_eq {S : Set EReal} {f : EReal → EReal} {a b : EReal} (hS : S.Nonempty)
    (ha : a ∈ S) (hb : b ∈ S) (hlo : ∀ x ∈ S, f a ≤ f x) (hhi : ∀ x ∈ S, f x ≤ f b) :
    hullSet (Set.image f S) = some I[f a, f b] := by
  have hma : f a ∈ Set.image f S := by
    show ∃ x ∈ S, f x = f a
    exact ⟨a, ha, rfl⟩
  have hmb : f b ∈ Set.image f S := by
    show ∃ x ∈ S, f x = f b
    exact ⟨b, hb, rfl⟩
  have hlo' : ∀ c ∈ Set.image f S, f a ≤ c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact hlo x hx
  have hhi' : ∀ c ∈ Set.image f S, c ≤ f b := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact hhi x hx
  rw [hullSet_eq (Set.image_nonempty.mpr hS) (hlo b hb) hma hmb hlo' hhi']
  exact (congrArg some (ofPair_eq (hlo b hb))).symm

theorem toSet_nonempty (I : IntervalNumber) : I.toSet.Nonempty := ⟨I.lo, lo_mem_toSet I⟩

/-- Membership in the interval of an interval number, as the two endpoint inequalities. -/
theorem mem_toSet_iff {I : IntervalNumber} {x : EReal} :
    x ∈ I.toSet ↔ I.lo ≤ x ∧ x ≤ I.hi := Iff.rfl

/-! ### Monotonicity of the extended powers -/

/-- An odd natural number is not even. -/
theorem not_even_of_odd {k : ℕ} (hk : Odd k) : ¬ Even k := by
  rintro ⟨p, hp⟩
  obtain ⟨m, hm⟩ := hk
  omega

/-- `x ^ k` is increasing on `I[0, ∞]`, for every natural exponent `k`. -/
theorem powk_mono_of_nonneg (k : ℕ) {x y : EReal} (hx : (0 : EReal) ≤ x) (h : x ≤ y) :
    powk k x ≤ powk k y := by
  induction x using EReal.rec
  · exact absurd hx (by simp)
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      rw [powk_coe, powk_coe]
      exact EReal.coe_le_coe (pow_le_pow_left₀ (EReal.coe_nonneg.mp hx)
        (EReal.coe_le_coe_iff.mp h) k)
    · rw [powk_coe, powk_top]
      exact le_top
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rw [powk_top]

/-- `x ^ k` is increasing on the extended line for odd `k`, as `(-∞) ^ k = -∞`. -/
theorem powk_mono_odd {k : ℕ} (hk : Odd k) {x y : EReal} (h : x ≤ y) : powk k x ≤ powk k y := by
  induction x using EReal.rec
  · simp only [powk_bot, Int.even_natCast, not_even_of_odd hk, ite_false, bot_le]
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      rw [powk_coe, powk_coe]
      exact EReal.coe_le_coe ((Odd.pow_le_pow (n := k) hk).mpr (EReal.coe_le_coe_iff.mp h))
    · rw [powk_coe, powk_top]
      exact le_top
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rw [powk_top]

/-- `x ^ k` is decreasing on `I[-∞, 0]` for even `k`. -/
theorem powk_anti_of_nonpos {k : ℕ} (hk : Even k) {x y : EReal} (hy : y ≤ (0 : EReal))
    (h : x ≤ y) : powk k y ≤ powk k x := by
  induction x using EReal.rec
  · induction y using EReal.rec
    · rw [powk_bot]
    · rename_i b
      simp only [powk_coe, powk_bot, Int.even_natCast, hk, ite_true, le_top]
    · exact absurd hy (by simp)
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      have hle : a ≤ b := EReal.coe_le_coe_iff.mp h
      have hyn : b ≤ (0 : ℝ) := EReal.coe_nonpos.mp hy
      rw [powk_coe, powk_coe, ← Even.neg_pow hk b, ← Even.neg_pow hk a]
      exact EReal.coe_le_coe (pow_le_pow_left₀ (neg_nonneg.mpr hyn) (neg_le_neg hle) k)
    · exact absurd hy (by simp)
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hy (by simp)

/-- Even powers are nonnegative on the extended line. -/
theorem powk_nonneg {k : ℕ} (hk : Even k) (x : EReal) : (0 : EReal) ≤ powk k x := by
  induction x using EReal.rec
  · simp only [powk_bot, Int.even_natCast, hk, ite_true, le_top]
  · rename_i a
    rw [powk_coe]
    exact EReal.coe_nonneg.mpr (Even.pow_nonneg hk a)
  · rw [powk_top]
    exact le_top

/-! ### The reduction formulas for natural exponents -/

/-- **Reduction formula, positive exponent, nonnegative base** (paper §4.7): for `I ⊆ I[0, ∞]`,
the power is the interval of the endpoint powers. -/
theorem pow_mono_nonneg (I : IntervalNumber) {k : ℕ} (hk : 0 < k) (h : (0 : EReal) ≤ I.lo) :
    pow I (point ((k : ℝ) : EReal)) = some I[powk k I.lo, powk k I.hi] := by
  rw [pow_nat_eq I hk]
  refine hullSet_image_eq (toSet_nonempty I) (lo_mem_toSet I) (hi_mem_toSet I) ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powk_mono_of_nonneg k h hx1
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powk_mono_of_nonneg k (h.trans hx1) hx2

/-- **Reduction formula, odd positive exponent** (paper §4.7): for every `I`, the power is the
interval of the endpoint powers. -/
theorem pow_odd (I : IntervalNumber) {k : ℕ} (hk : Odd k) :
    pow I (point ((k : ℝ) : EReal)) = some I[powk k I.lo, powk k I.hi] := by
  rw [pow_nat_eq I hk.pos]
  refine hullSet_image_eq (toSet_nonempty I) (lo_mem_toSet I) (hi_mem_toSet I) ?_ ?_
  · intro x hx
    exact powk_mono_odd hk (mem_toSet_iff.mp hx).1
  · intro x hx
    exact powk_mono_odd hk (mem_toSet_iff.mp hx).2

/-- **Reduction formula, even positive exponent, nonpositive base** (paper §4.7): for
`I ⊆ I[-∞, 0]`, the power is the interval of the endpoint powers with exchanged endpoints. -/
theorem pow_even_nonpos (I : IntervalNumber) {k : ℕ} (hk : Even k) (hk0 : 0 < k)
    (h : I.hi ≤ (0 : EReal)) :
    pow I (point ((k : ℝ) : EReal)) = some I[powk k I.hi, powk k I.lo] := by
  rw [pow_nat_eq I hk0]
  refine hullSet_image_eq (toSet_nonempty I) (hi_mem_toSet I) (lo_mem_toSet I) ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powk_anti_of_nonpos hk h hx2
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powk_anti_of_nonpos hk (hx2.trans h) hx1

/-- **Reduction formula, even positive exponent, base containing `0`** (paper §4.7): the lower
endpoint is `0`, attained in the interior of `I`, and the upper endpoint is the greater endpoint
power. -/
theorem pow_even_span (I : IntervalNumber) {k : ℕ} (hk : Even k) (hk0 : 0 < k)
    (h0 : I.lo < (0 : EReal)) (h1 : (0 : EReal) < I.hi) :
    pow I (point ((k : ℝ) : EReal)) = some I[0, max (powk k I.lo) (powk k I.hi)] := by
  rw [pow_nat_eq I hk0]
  have hmem0 : (0 : EReal) ∈ Set.image (powk k) I.toSet := by
    refine ⟨0, Set.mem_Icc.mpr ⟨h0.le, h1.le⟩, ?_⟩
    show powk k ((0 : ℝ) : EReal) = 0
    rw [powk_coe, zero_pow hk0.ne']
    rfl
  have hmemmax : max (powk k I.lo) (powk k I.hi) ∈ Set.image (powk k) I.toSet := by
    rcases le_total (powk k I.lo) (powk k I.hi) with h | h
    · rw [max_eq_right h]
      exact ⟨I.hi, hi_mem_toSet I, rfl⟩
    · rw [max_eq_left h]
      exact ⟨I.lo, lo_mem_toSet I, rfl⟩
  rw [hullSet_eq (Set.image_nonempty.mpr (toSet_nonempty I))
    ((powk_nonneg hk I.lo).trans (le_max_left _ _)) hmem0 hmemmax ?_ ?_,
    ofPair_eq ((powk_nonneg hk I.lo).trans (le_max_left _ _))]
  · rintro c ⟨x, hx, rfl⟩
    exact powk_nonneg hk x
  · rintro c ⟨x, hx, rfl⟩
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    rcases le_total x (0 : EReal) with hx0 | hx0
    · exact le_trans (powk_anti_of_nonpos hk hx0 hx1) (le_max_left _ _)
    · exact le_trans (powk_mono_of_nonneg k hx0 hx2) (le_max_right _ _)

/-! ### The exponent `0` -/

/-- Every value of the value map at the exponent `0` is `1`, or `0` or `+∞` at one of the
indeterminate points `(0, 0)` and `(+∞, 0)`. -/
theorem mem_Vhat_zero {x c : EReal} (h : c ∈ Vhat x (0 : EReal)) :
    c = (1 : EReal) ∨ c = 0 ∨ c = ⊤ := by
  have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  induction x using EReal.rec
  · rw [Vhat_bot_zero, Finset.mem_singleton] at h
    exact Or.inl h
  · rename_i r
    rw [h0] at h
    by_cases hr : r = 0
    · subst hr
      rw [← h0, Vhat_zero_zero] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · have h1 : epow ((r : ℝ) : EReal) ((0 : ℝ) : EReal) = some ((1 : ℝ) : EReal) := by
        have h1 := epow_coe_int (x := r) (n := 0) hr
        rw [zpow_zero, Int.cast_zero] at h1
        exact h1
      rw [Vhat_coe_coe (Or.inl hr) h1, Finset.mem_singleton] at h
      exact Or.inl h
  · rw [Vhat_top_zero] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

open Classical in
/-- **Reduction formula, exponent `0`** (paper §4.7): `I ^ {0}` is `I[0, ∞]` if `I` contains `0`
or `+∞` (the pairs `(0, 0)` and `(+∞, 0)` are indeterminate), and `I[1, 1]` otherwise; in
particular `(-∞) ^ 0 = 1`. -/
theorem pow_zero_exponent (I : IntervalNumber) :
    pow I (point (0 : EReal)) =
      (if (0 : EReal) ∈ I.toSet ∨ ⊤ ∈ I.toSet then some I[0, ∞]
      else some I[1, 1]) := by
  by_cases h : (0 : EReal) ∈ I.toSet ∨ ⊤ ∈ I.toSet
  · rw [ite_eq_left h]
    have hx : ∃ x ∈ I.toSet, (0 : EReal) ∈ Vhat x (0 : EReal) ∧ (⊤ : EReal) ∈ Vhat x (0 : EReal) := by
      rcases h with h | h
      · exact ⟨0, h, by rw [Vhat_zero_zero]; simp, by rw [Vhat_zero_zero]; simp⟩
      · exact ⟨⊤, h, by rw [Vhat_top_zero]; simp, by rw [Vhat_top_zero]; simp⟩
    obtain ⟨x, hxI, hx0, hxt⟩ := hx
    have hmem : ∀ c ∈ Vhat x (0 : EReal), c ∈ imageWith Vhat I (point (0 : EReal)) := fun c hc =>
      mem_imageWith (y := (0 : EReal)) hxI (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) hc
    have hlo : ∀ c ∈ imageWith Vhat I (point (0 : EReal)), (0 : EReal) ≤ c := by
      intro c hc
      obtain ⟨x', hx', hxy⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨y, hy, hc⟩ := Set.mem_iUnion₂.mp hxy
      have hy0 : y = (0 : EReal) :=
        le_antisymm (Set.mem_Icc.mp hy).2 (Set.mem_Icc.mp hy).1
      subst hy0
      rw [Finset.mem_coe] at hc
      rcases mem_Vhat_zero hc with h' | h' | h' <;> rw [h'] <;> simp
    rw [pow_of_admissible (admissible_zero I), hullSet_eq ⟨⊤, hmem ⊤ hxt⟩ le_top (hmem 0 hx0) (hmem ⊤ hxt) hlo
      (fun c _ => le_top), ofPair_eq le_top]
  · rw [ite_eq_right h]
    have h' : (0 : EReal) ∉ I.toSet ∧ ⊤ ∉ I.toSet :=
      ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    have hone : ∀ x ∈ I.toSet, Vhat x (0 : EReal) = {(1 : EReal)} := by
      intro x hxI
      induction x using EReal.rec
      · exact Vhat_bot_zero
      · rename_i r
        have hr : r ≠ 0 := by
          intro hr
          subst hr
          exact h'.1 hxI
        have h1 : epow ((r : ℝ) : EReal) ((0 : ℝ) : EReal) = some ((1 : ℝ) : EReal) := by
          have h1 := epow_coe_int (x := r) (n := 0) hr
          rw [zpow_zero, Int.cast_zero] at h1
          exact h1
        exact Vhat_coe_coe (Or.inl hr) h1
      · exact absurd hxI h'.2
    have himg : imageWith Vhat I (point (0 : EReal)) = {(1 : EReal)} := by
      ext c
      constructor
      · simp only [imageWith, Set.mem_iUnion]
        rintro ⟨x, hxI, y, hy, hc⟩
        have hy0 : y = (0 : EReal) :=
          le_antisymm (Set.mem_Icc.mp hy).2 (Set.mem_Icc.mp hy).1
        subst hy0
        rw [hone x hxI, Finset.mem_coe] at hc
        exact Finset.mem_singleton.mp hc
      · intro hc
        refine mem_imageWith (x := I.lo) (y := (0 : EReal)) (lo_mem_toSet I) ?_ ?_
        · exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
        · rw [hone I.lo (lo_mem_toSet I)]
          have hc1 : c = (1 : EReal) := Set.mem_singleton_iff.mp hc
          subst hc1
          exact Finset.mem_singleton_self _
    have hne : ({(1 : EReal)} : Set EReal).Nonempty := ⟨1, Set.mem_singleton _⟩
    rw [pow_of_admissible (admissible_zero I), himg, hullSet_eq hne le_rfl (Set.mem_singleton _)
      (Set.mem_singleton _) (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc).symm)
      (fun c hc => le_of_eq (Set.mem_singleton_iff.mp hc)), ofPair_eq le_rfl]

/-! ### Negative integer exponents -/

/-- **The value map at a nonzero integer exponent**: on a base different from `0`, `𝒱̂(x, n)` is
the singleton of the defined power `x ^ n`. -/
theorem Vhat_coe_int {n : ℤ} (hn : n ≠ 0) {x : EReal} (hx : x ≠ (0 : EReal)) {c : EReal}
    (h : epow x ((n : ℝ) : EReal) = some c) : Vhat x ((n : ℝ) : EReal) = {c} := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  induction x using EReal.rec
  · exact Vhat_mem_top_bot hn0 (Or.inr rfl) h
  · rename_i r
    have hr : r ≠ 0 := fun hr => hx (by exact_mod_cast hr)
    exact Vhat_coe_coe (Or.inl hr) h
  · exact Vhat_mem_top_bot hn0 (Or.inl rfl) h

/-- **The value map at a negative integer exponent**: `𝒱̂(x, n)` is the singleton of the defined
power `x ^ n` for every `x` except `0`, where the power is undefined. -/
theorem Vhat_coe_neg {n : ℤ} (hn : n < 0) {x : EReal} (hx : x ≠ (0 : EReal)) :
    Vhat x ((n : ℝ) : EReal) = {powi n x} := by
  have hn0 : (n : ℝ) < 0 := by exact_mod_cast hn
  have hf : (n : ℝ) = ⌊(n : ℝ)⌋ := by exact_mod_cast (Int.floor_intCast (n : ℤ)).symm
  refine Vhat_coe_int hn.ne hx ?_
  induction x using EReal.rec
  · rw [epow_bot_coe, ite_eq_left hf, ite_eq_right (by linarith), ite_eq_left hn0, powi_bot,
    ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn]
  · rename_i r
    have hr : r ≠ 0 := fun hr => hx (by exact_mod_cast hr)
    exact epow_coe_int hr
  · rw [epow_top_coe, ite_eq_right (by linarith), ite_eq_left hn0, powi_top,
    ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn]

/-- For a negative integer exponent `n` and a base interval not containing `0`, the image set is
the image of the base interval under `x ↦ x ^ n`. -/
theorem imageWith_pow_int (I : IntervalNumber) {n : ℤ} (hn : n < 0)
    (h0 : (0 : EReal) ∉ I.toSet) :
    imageWith Vhat I (point ((n : ℝ) : EReal)) = Set.image (powi n) I.toSet := by
  ext c
  constructor
  · intro hc
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨y, hy, hc⟩ := Set.mem_iUnion₂.mp hxy
    have hyk : y = ((n : ℝ) : EReal) := by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hy
      exact le_antisymm h2 h1
    subst hyk
    rw [Vhat_coe_neg hn (fun hx0 => h0 (hx0 ▸ hx)), Finset.mem_coe, Finset.mem_singleton] at hc
    exact ⟨x, hx, hc.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine mem_imageWith (y := ((n : ℝ) : EReal)) hx ?_ ?_
    · exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    · rw [Vhat_coe_neg hn (fun hx0 => h0 (hx0 ▸ hx))]
      exact Finset.mem_singleton_self _

theorem pow_int_eq (I : IntervalNumber) {n : ℤ} (hn : n < 0) (h0 : (0 : EReal) ∉ I.toSet) :
    pow I (point ((n : ℝ) : EReal)) = hullSet (Set.image (powi n) I.toSet) := by
  rw [pow_of_admissible (admissible_zneg I (by exact_mod_cast hn) h0), imageWith_pow_int I hn h0]

/-- `x ^ n` is decreasing on `I[0, ∞]` for negative `n`. -/
theorem powi_anti_of_pos {n : ℤ} (hn : n < 0) {x y : EReal} (hx : (0 : EReal) < x) (h : x ≤ y) :
    powi n y ≤ powi n x := by
  induction x using EReal.rec
  · exact absurd hx (by simp)
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      have hapos : 0 < a := EReal.coe_pos.mp hx
      have hle : a ≤ b := EReal.coe_le_coe_iff.mp h
      rw [powi_coe, powi_coe, ← neg_neg n, zpow_neg b (-n), zpow_neg a (-n)]
      refine EReal.coe_le_coe ((inv_le_inv₀ (zpow_pos (lt_of_lt_of_le hapos hle) (-n))
        (zpow_pos hapos (-n))).mpr ?_)
      exact zpow_le_zpow_left₀ (neg_nonneg.mpr hn.le) hapos.le hle
    · rw [powi_coe, powi_top, ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn]
      exact EReal.coe_nonneg.mpr (le_of_lt (zpow_pos (EReal.coe_pos.mp hx) n))
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rw [powi_top, ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn]

/-- For `n = -(m + 1)`, the real power is the reciprocal of the natural power. -/
theorem zpow_neg_succ (r : ℝ) (m : ℕ) : (r : ℝ) ^ (-(m + 1) : ℤ) = (r ^ (m + 1))⁻¹ := by
  have h1 : (r : ℝ) ^ (-(((m + 1 : ℕ) : ℤ))) = (r ^ ((m + 1 : ℕ) : ℤ))⁻¹ :=
    zpow_neg r ((m + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at h1
  exact h1

/-- `x ^ n` is decreasing on `I[-∞, 0]` for `n = -(m + 1)` with odd `m + 1`. -/
theorem powi_anti_of_neg_odd {m : ℕ} (hm : Odd (m + 1)) {x y : EReal}
    (hy : y < (0 : EReal)) (h : x ≤ y) :
    powi (-(m + 1) : ℤ) y ≤ powi (-(m + 1) : ℤ) x := by
  have hn : (-(m + 1) : ℤ) < 0 := by
    rw [neg_lt_zero]
    exact_mod_cast Nat.succ_pos m
  induction x using EReal.rec
  · induction y using EReal.rec
    · rw [powi_bot]
    · rename_i b
      have hb : b < 0 := by exact_mod_cast hy
      rw [powi_coe, powi_bot, ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn, zpow_neg_succ]
      refine EReal.coe_nonpos.mpr ?_
      exact inv_nonpos.mpr ((Odd.pow_neg_iff hm).mpr hb).le
    · exact absurd hy (by simp)
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      have hle : a ≤ b := EReal.coe_le_coe_iff.mp h
      have hb : b < 0 := by exact_mod_cast hy
      have ha : a < 0 := lt_of_le_of_lt hle hb
      rw [powi_coe, powi_coe, zpow_neg_succ, zpow_neg_succ]
      refine EReal.coe_le_coe ?_
      refine (inv_le_inv_of_neg ((Odd.pow_neg_iff hm).mpr hb)
        ((Odd.pow_neg_iff hm).mpr ha)).mpr ?_
      exact (Odd.pow_le_pow hm).mpr hle
    · exact absurd hy (by simp)
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hy (by simp)

/-- `x ^ n` is increasing on `I[-∞, 0]` for `n = -(m + 1)` with even `m + 1`. -/
theorem powi_mono_of_neg_even {m : ℕ} (hm : Even (m + 1)) {x y : EReal}
    (hy : y < (0 : EReal)) (h : x ≤ y) :
    powi (-(m + 1) : ℤ) x ≤ powi (-(m + 1) : ℤ) y := by
  have hn : (-(m + 1) : ℤ) < 0 := by
    rw [neg_lt_zero]
    exact_mod_cast Nat.succ_pos m
  have hpos (r : ℝ) (hr : r < 0) : 0 < r ^ (m + 1) := by
    rw [← Even.neg_pow hm]
    exact pow_pos (neg_pos.mpr hr) _
  induction x using EReal.rec
  · induction y using EReal.rec
    · rw [powi_bot]
    · rename_i b
      have hb : b < 0 := by exact_mod_cast hy
      rw [powi_bot, ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn, powi_coe, zpow_neg_succ]
      exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (le_of_lt (hpos b hb)))
    · exact absurd hy (by simp)
  · rename_i a
    induction y using EReal.rec
    · exact absurd h (by simp)
    · rename_i b
      have hle : a ≤ b := EReal.coe_le_coe_iff.mp h
      have hb : b < 0 := by exact_mod_cast hy
      have ha : a < 0 := lt_of_le_of_lt hle hb
      rw [powi_coe, powi_coe, zpow_neg_succ, zpow_neg_succ]
      refine EReal.coe_le_coe ((inv_le_inv₀ (hpos a ha) (hpos b hb)).mpr ?_)
      rw [← Even.neg_pow hm b, ← Even.neg_pow hm a]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hb.le) (neg_le_neg hle) _
    · exact absurd hy (by simp)
  · induction y using EReal.rec
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd hy (by simp)

/-- **Reduction formula, negative integer exponent, positive base** (paper §4.7): for
`I ⊆ I[0, ∞]` with `0 ∉ I`, the power is the interval of the endpoint powers with exchanged
endpoints. -/
theorem pow_zneg_pos (I : IntervalNumber) {n : ℤ} (hn : n < 0) (h : (0 : EReal) < I.lo) :
    pow I (point ((n : ℝ) : EReal)) = some I[powi n I.hi, powi n I.lo] := by
  have h0 : (0 : EReal) ∉ I.toSet := fun hx =>
    absurd (mem_toSet_iff.mp hx).1 (not_le.mpr h)
  rw [pow_int_eq I hn h0]
  refine hullSet_image_eq (toSet_nonempty I) (hi_mem_toSet I) (lo_mem_toSet I) ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_anti_of_pos hn (lt_of_lt_of_le h hx1) hx2
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_anti_of_pos hn h hx1

/-- **Reduction formula, negative integer exponent, negative base, odd `-n`** (paper §4.7): for
`I ⊆ I[-∞, 0]`, the power is the interval of the endpoint powers with exchanged endpoints. -/
theorem pow_zneg_neg_odd (I : IntervalNumber) {m : ℕ} (hm : Odd (m + 1))
    (h : I.hi < (0 : EReal)) :
    pow I (point ((-(m + 1) : ℤ) : ℝ)) =
      some I[powi (-(m + 1) : ℤ) I.hi, powi (-(m + 1) : ℤ) I.lo] := by
  have hn : (-(m + 1) : ℤ) < 0 := by
    rw [neg_lt_zero]
    exact_mod_cast Nat.succ_pos m
  have h0 : (0 : EReal) ∉ I.toSet := fun hx =>
    absurd (mem_toSet_iff.mp hx).2 (not_le.mpr h)
  rw [pow_int_eq I hn h0]
  refine hullSet_image_eq (toSet_nonempty I) (hi_mem_toSet I) (lo_mem_toSet I) ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_anti_of_neg_odd hm h hx2
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_anti_of_neg_odd hm (hx2.trans_lt h) hx1

/-- **Reduction formula, negative integer exponent, negative base, even `-n`** (paper §4.7):
for `I ⊆ I[-∞, 0]`, the power is the interval of the endpoint powers. -/
theorem pow_zneg_neg_even (I : IntervalNumber) {m : ℕ} (hm : Even (m + 1))
    (h : I.hi < (0 : EReal)) :
    pow I (point ((-(m + 1) : ℤ) : ℝ)) =
      some I[powi (-(m + 1) : ℤ) I.lo, powi (-(m + 1) : ℤ) I.hi] := by
  have hn : (-(m + 1) : ℤ) < 0 := by
    rw [neg_lt_zero]
    exact_mod_cast Nat.succ_pos m
  have h0 : (0 : EReal) ∉ I.toSet := fun hx =>
    absurd (mem_toSet_iff.mp hx).2 (not_le.mpr h)
  rw [pow_int_eq I hn h0]
  refine hullSet_image_eq (toSet_nonempty I) (lo_mem_toSet I) (hi_mem_toSet I) ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_mono_of_neg_even hm (hx2.trans_lt h) hx1
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_toSet_iff.mp hx
    exact powi_mono_of_neg_even hm h hx2

end IntervalNumber

end
