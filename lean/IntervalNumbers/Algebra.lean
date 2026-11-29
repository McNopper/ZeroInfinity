module

public import IntervalNumbers.Examples

@[expose] public section

/-!
# Algebraic structure of the interval numbers (paper §5)

The paper characterizes `(ℐ, ·)` as a unital magma and analyses nothing else. This file establishes
the complete picture.

* Multiplication is **commutative**, so `(ℐ, ·, I[1, 1])` is a commutative unital magma.
* Addition has the closed form `I + J = ⟨x₀ + y₀, H(x₁, y₁)⟩`, where `H` is the sum of the upper
  endpoints except at an indeterminate pair, where it is `∞`. Associativity of `+` therefore
  reduces to `H(H(a, b), c) = H(a, H(b, c))`, a statement about three extended reals. Hence
  `(ℐ, +, I[0, 0])` is a **commutative monoid**.
* Negation `I ↦ -I` is an involution with `-I = (-1) · I` and `I - J = I + (-J)`.

## Main declarations

* `IntervalNumber.mul_comm`;
* `IntervalNumber.addHi`, `IntervalNumber.add_closed`: the closed form of addition;
* `IntervalNumber.add_comm`, `IntervalNumber.add_assoc`, `IntervalNumber.add_zero`, and the
  `AddCommMonoid` instance they induce;
* `IntervalNumber.neg`, `IntervalNumber.neg_add`, `IntervalNumber.sub_eq_add_neg`.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Multiplication is commutative -/

/-- Multiplication of interval numbers is commutative. -/
theorem mul_comm (I J : IntervalNumber) : I * J = J * I := by
  have h : cand I J = cand J I := by
    simp [cand, V_comm, Finset.union_comm, Finset.union_left_comm]
  exact IntervalNumber.ext (by rw [mul_lo, mul_lo, h]) (by rw [mul_hi, mul_hi, h])

/-! ### Sums of extended reals -/

/-- `a + c ≤ b + d` for the total addition of `EReal`; the convention `∞ + (-∞) = -∞` at the
indeterminate pairs preserves this. -/
theorem add_le_add' {a b c d : EReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction a <;> induction b <;> induction c <;> induction d <;>
    simp_all [EReal.coe_le_coe_iff, add_le_add]

/-- The pair `(a, b)` is an indeterminate sum: `∞ + (-∞)` or `(-∞) + ∞`. -/
def AddIndet (a b : EReal) : Prop := (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤)

theorem not_AddDefined_iff' {a b : EReal} : ¬ AddDefined a b ↔ AddIndet a b := by
  unfold AddDefined AddIndet
  constructor
  · intro h
    rcases not_and_or.mp h with h | h
    · exact Or.inl (not_not.mp h)
    · exact Or.inr (not_not.mp h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ⟨h1, h2⟩
    · exact h1 ⟨rfl, rfl⟩
    · exact h2 ⟨rfl, rfl⟩

open Classical in
/-- The upper endpoint of a sum: the sum itself, or `∞` at an indeterminate pair. -/
def addHi (a b : EReal) : EReal := if AddIndet a b then ⊤ else a + b

theorem addHi_comm (a b : EReal) : addHi a b = addHi b a := by
  induction a <;> induction b <;> simp [addHi, AddIndet, add_comm]

theorem addHi_assoc (a b c : EReal) : addHi (addHi a b) c = addHi a (addHi b c) := by
  induction a <;> induction b <;> induction c <;> simp [addHi, AddIndet, add_assoc]

theorem addHi_zero (a : EReal) : addHi a 0 = a := by
  induction a <;> simp [addHi, AddIndet]

theorem zero_addHi (a : EReal) : addHi 0 a = a := by
  induction a <;> simp [addHi, AddIndet]

/-- `addHi` is monotone in both arguments. -/
theorem addHi_mono {a a' b b' : EReal} (h1 : a ≤ a') (h2 : b ≤ b') :
    addHi a b ≤ addHi a' b' := by
  induction a <;> induction a' <;> induction b <;> induction b' <;>
    simp_all [addHi, AddIndet, EReal.coe_le_coe_iff, add_le_add]

/-- `a + b ≤ addHi a' b'` whenever `a ≤ a'` and `b ≤ b'`. -/
theorem add_le_addHi {a a' b b' : EReal} (h1 : a ≤ a') (h2 : b ≤ b') : a + b ≤ addHi a' b' := by
  by_cases hc : AddIndet a' b'
  · simp only [addHi, hc, ite_true]
    exact le_top
  · simp only [addHi, hc, ite_false]
    exact add_le_add' h1 h2

theorem addHi_top (b : EReal) : addHi ⊤ b = ⊤ := by
  by_cases h : AddIndet ⊤ b
  · simp only [addHi, h, ite_true]
  · simp only [addHi, h, ite_false]
    exact EReal.top_add_of_ne_bot (fun hb => h (Or.inl ⟨rfl, hb⟩))

/-! ### The closed form of addition -/

theorem addHi_of_not_indet {a b : EReal} (h : ¬ AddIndet a b) : addHi a b = a + b := by
  simp only [addHi, h, ite_false]

theorem addHi_of_indet {a b : EReal} (h : AddIndet a b) : addHi a b = ⊤ := by
  simp only [addHi, h, ite_true]

theorem mem_candAdd_iff {I J : IntervalNumber} {c : EReal} :
    c ∈ candAdd I J ↔ c = I.lo + J.lo ∨ (AddIndet I.lo J.lo ∧ c = ⊤) ∨ c = I.hi + J.hi ∨
      (AddIndet I.hi J.hi ∧ c = ⊤) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases mem_Vadd_iff.mp h with rfl | ⟨hl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hl, rfl⟩)
    · rcases mem_Vadd_iff.mp h with rfl | ⟨hl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨hl, rfl⟩))
  · rintro (rfl | ⟨hl, rfl⟩ | rfl | ⟨hl, rfl⟩)
    · exact Finset.mem_union_left _ (mem_Vadd_iff.mpr (Or.inl rfl))
    · exact Finset.mem_union_left _ (mem_Vadd_iff.mpr (Or.inr ⟨hl, rfl⟩))
    · exact Finset.mem_union_right _ (mem_Vadd_iff.mpr (Or.inl rfl))
    · exact Finset.mem_union_right _ (mem_Vadd_iff.mpr (Or.inr ⟨hl, rfl⟩))

/-- If the lower endpoints form an indeterminate pair, the upper endpoint of the sum is `∞`. -/
theorem addHi_eq_top_of_indet_lo {I J : IntervalNumber} (h : AddIndet I.lo J.lo) :
    addHi I.hi J.hi = ⊤ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hhi : I.hi = ⊤ := top_le_iff.mp (by rw [← h1]; exact I.lo_le_hi)
    rw [hhi]
    exact addHi_top _
  · have hhi : J.hi = ⊤ := top_le_iff.mp (by rw [← h2]; exact J.lo_le_hi)
    rw [hhi, addHi_comm]
    exact addHi_top _

/-- **The closed form of addition**: the lower endpoint is the sum of the lower endpoints and the
upper endpoint is `H(x₁, y₁)`. -/
theorem add_closed (I J : IntervalNumber) :
    I + J = ⟨I.lo + J.lo, addHi I.hi J.hi, add_le_addHi I.lo_le_hi J.lo_le_hi⟩ := by
  rw [add_def]
  refine IntervalNumber.ext ?_ ?_
  · refine le_antisymm (Finset.inf_le (mem_candAdd_iff.mpr (Or.inl rfl))) ?_
    refine Finset.le_inf ?_
    intro c hc
    rcases mem_candAdd_iff.mp hc with h | ⟨_, h⟩ | h | ⟨_, h⟩
    · rw [h]
      exact le_rfl
    · rw [h]
      exact le_top
    · rw [h]
      exact add_le_add' I.lo_le_hi J.lo_le_hi
    · rw [h]
      exact le_top
  · by_cases hhi : AddIndet I.hi J.hi
    · simp only [addHi, hhi, ite_true]
      exact le_antisymm le_top
        (Finset.le_sup (f := id) (mem_candAdd_iff (c := ⊤).mpr (Or.inr (Or.inr (Or.inr ⟨hhi, rfl⟩)))))
    · simp only [addHi, hhi, ite_false]
      have hlo : I.lo + J.lo ≤ I.hi + J.hi := add_le_add' I.lo_le_hi J.lo_le_hi
      refine le_antisymm (Finset.sup_le ?_)
        (Finset.le_sup (f := id) (mem_candAdd_iff (c := I.hi + J.hi).mpr (Or.inr (Or.inr (Or.inl rfl)))))
      intro c hc
      rcases mem_candAdd_iff.mp hc with h | ⟨hl, h⟩ | h | ⟨hc, h⟩
      · rw [h]
        exact hlo
      · rw [h]
        have ht := addHi_eq_top_of_indet_lo hl
        rw [addHi_of_not_indet hhi] at ht
        rw [← ht]
        exact le_rfl
      · rw [h]
        exact le_rfl
      · rw [h]
        exact absurd hc hhi

/-! ### Addition is a commutative monoid -/

/-- Addition of interval numbers is commutative. -/
theorem add_comm (I J : IntervalNumber) : I + J = J + I := by
  rw [add_closed, add_closed]
  simp [addHi_comm, _root_.add_comm]

/-- Addition of interval numbers is associative. -/
theorem add_assoc (I J K : IntervalNumber) : I + J + K = I + (J + K) := by
  rw [add_closed, add_closed, add_closed, add_closed]
  simp [addHi_assoc, _root_.add_assoc]

/-- `I[0, 0]` is a right identity of addition. -/
theorem add_zero (I : IntervalNumber) : I + point 0 = I := by
  rw [add_closed]
  simp [addHi_zero, point_lo, point_hi, add_zero]

/-- `I[0, 0]` is a left identity of addition. -/
theorem zero_add (I : IntervalNumber) : point 0 + I = I := by
  rw [add_closed]
  simp [zero_addHi, point_lo, point_hi, zero_add]

instance : Zero IntervalNumber := ⟨point 0⟩

/-- Under `+` and `I[0, 0]`, the interval numbers form a commutative monoid. -/
instance instAddCommMonoidIntervalNumber : AddCommMonoid IntervalNumber where
  add := (· + ·)
  zero := 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec

theorem zero_eq_point_zero : (0 : IntervalNumber) = point 0 := rfl

/-! ### Negation -/

/-- Negation of an interval number: `-I = I[-x₁, -x₀]`, that is, `(-1) · I`. -/
def neg (I : IntervalNumber) : IntervalNumber := I[-I.hi, -I.lo]

instance : Neg IntervalNumber := ⟨neg⟩

@[simp] theorem neg_lo (I : IntervalNumber) : (-I).lo = -I.hi := by
  show (I[-I.hi, -I.lo]).lo = -I.hi
  rw [ofPair_lo]
  exact min_eq_left (EReal.neg_le_neg_iff.mpr I.lo_le_hi)

@[simp] theorem neg_hi (I : IntervalNumber) : (-I).hi = -I.lo := by
  show (I[-I.hi, -I.lo]).hi = -I.lo
  rw [ofPair_hi]
  exact max_eq_right (EReal.neg_le_neg_iff.mpr I.lo_le_hi)

theorem neg_neg (I : IntervalNumber) : -(-I) = I := by
  ext <;> simp

theorem neg_one_mul (x : EReal) : ((-1 : ℝ) : EReal) * x = -x := by
  rw [EReal.coe_neg, EReal.coe_one, neg_mul, _root_.one_mul]

theorem neg_eq_scalar (I : IntervalNumber) : -I = point ((-1 : ℝ) : EReal) * I := by
  have hle : -I.hi ≤ -I.lo := EReal.neg_le_neg_iff.mpr I.lo_le_hi
  rw [smul_eq_of_ne_zero (by norm_num) I]
  ext <;>
    simp only [neg_lo, neg_hi, ofPair_lo, ofPair_hi, neg_one_mul, min_eq_right hle,
      min_eq_left hle, max_eq_left hle, max_eq_right hle]

theorem top_add_bot : (⊤ : EReal) + ⊥ = ⊥ := EReal.add_eq_bot_iff.mpr (Or.inr rfl)

theorem bot_add_top : (⊥ : EReal) + ⊤ = ⊥ := EReal.add_eq_bot_iff.mpr (Or.inl rfl)


/-- Negation of the lower endpoint of a sum. -/
theorem neg_addHi (a b : EReal) : -(addHi a b) = -b + -a := by
  by_cases h : AddIndet a b
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [addHi_of_indet (Or.inl ⟨rfl, rfl⟩), EReal.neg_top, EReal.neg_bot, top_add_bot]
    · rw [addHi_of_indet (Or.inr ⟨rfl, rfl⟩), EReal.neg_top, EReal.neg_bot, bot_add_top]
  · have h1 : a ≠ ⊥ ∨ b ≠ ⊤ := by
      by_cases ha : a = ⊥
      · exact Or.inr (fun hb => h (Or.inr ⟨ha, hb⟩))
      · exact Or.inl ha
    have h2 : a ≠ ⊤ ∨ b ≠ ⊥ := by
      by_cases ha : a = ⊤
      · exact Or.inr (fun hb => h (Or.inl ⟨ha, hb⟩))
      · exact Or.inl ha
    rw [addHi_of_not_indet h, EReal.neg_add h1 h2]
    exact (sub_eq_add_neg _ _).trans (_root_.add_comm _ _)

/-- Negation of the upper endpoint of a sum. -/
theorem neg_add_addHi (a b : EReal) : -(a + b) = addHi (-b) (-a) := by
  by_cases h : AddIndet a b
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [top_add_bot, EReal.neg_bot, EReal.neg_top, addHi_of_indet (Or.inl ⟨rfl, rfl⟩)]
    · rw [bot_add_top, EReal.neg_bot, EReal.neg_top, addHi_of_indet (Or.inr ⟨rfl, rfl⟩)]
  · have hn : ¬ AddIndet (-b) (-a) := by
      rintro (⟨hb, ha⟩ | ⟨hb, ha⟩)
      · exact h (Or.inl ⟨EReal.neg_eq_bot_iff.mp ha, EReal.neg_eq_top_iff.mp hb⟩)
      · exact h (Or.inr ⟨EReal.neg_eq_top_iff.mp ha, EReal.neg_eq_bot_iff.mp hb⟩)
    have h1 : a ≠ ⊥ ∨ b ≠ ⊤ := by
      by_cases ha : a = ⊥
      · exact Or.inr (fun hb => h (Or.inr ⟨ha, hb⟩))
      · exact Or.inl ha
    have h2 : a ≠ ⊤ ∨ b ≠ ⊥ := by
      by_cases ha : a = ⊤
      · exact Or.inr (fun hb => h (Or.inl ⟨ha, hb⟩))
      · exact Or.inl ha
    rw [addHi_of_not_indet hn, EReal.neg_add h1 h2]
    exact (sub_eq_add_neg _ _).trans (_root_.add_comm _ _)

/-- Negation reverses sums. -/
theorem neg_add (I J : IntervalNumber) : -(I + J) = -J + -I := by
  rw [add_closed, add_closed]
  ext <;> simp only [neg_lo, neg_hi, neg_addHi, neg_add_addHi]

theorem Vsub_eq_Vadd_neg (a b : EReal) : Vsub a b = Vadd a (-b) := by
  unfold Vsub Vadd
  rw [sub_eq_add_neg]
  rcases eq_or_ne a b with rfl | hab
  · by_cases ht : a = ⊤
    · subst ht
      rw [if_pos ⟨rfl, Or.inl rfl⟩, if_pos (Or.inl ⟨rfl, EReal.neg_top⟩)]
    · by_cases hb : a = ⊥
      · subst hb
        rw [if_pos ⟨rfl, Or.inr rfl⟩, if_pos (Or.inr ⟨rfl, EReal.neg_bot⟩)]
      · rw [if_neg (fun h => h.2.elim ht hb),
          if_neg (fun h => h.elim (fun h1 => ht h1.1) (fun h1 => hb h1.1))]
  · rw [if_neg (fun h => hab h.1),
      if_neg (fun h => h.elim (fun h1 => hab (h1.1.trans (EReal.neg_eq_bot_iff.mp h1.2).symm))
        (fun h1 => hab (h1.1.trans (EReal.neg_eq_top_iff.mp h1.2).symm)))]

/-- Subtraction is addition of the negation. -/
theorem sub_eq_add_neg (I J : IntervalNumber) : I - J = I + (-J) := by
  have h : candSub I J = candAdd I (-J) := by
    simp only [candSub, candAdd, neg_lo, neg_hi, Vsub_eq_Vadd_neg]
  rw [sub_def, add_def]
  refine IntervalNumber.ext ?_ ?_
  · show (candSub I J).inf id = (candAdd I (-J)).inf id
    rw [h]
  · show (candSub I J).sup id = (candAdd I (-J)).sup id
    rw [h]
end IntervalNumber

end
