module

public import IntervalNumbers.Examples

@[expose] public section

/-!
# Algebraic structure of the interval numbers (paper §5.1, §5.3)

The first version of the paper characterized `(ℐ, ·)` as a unital magma and analysed nothing
else. This file proves the laws that do hold on all of `ℐ`.

* Multiplication is **commutative** (Theorem 5.1), so `(ℐ, ·, I[1, 1])` is a commutative unital
  magma.
* Addition has the closed form `I + J = ⟨x₀ + y₀, H(x₁, y₁)⟩`, where `H` is the sum of the upper
  endpoints except at an indeterminate pair, where it is `∞`. Associativity of `+` therefore
  reduces to `H(H(a, b), c) = H(a, H(b, c))`, a statement about three extended reals. Hence
  `(ℐ, +, I[0, 0])` is a **commutative monoid** (Proposition 5.6).
* Negation `I ↦ -I` is an involution with `-I = (-1) · I`, `-(I + J) = -J + -I` and
  `I - J = I + (-J)` (Proposition 5.7).
* Join makes `ℐ` a join-semilattice; the meet of two interval numbers exists exactly when they
  intersect, so `ℐ` is not a lattice, but commutativity, associativity, idempotence and the
  absorption laws hold wherever the meets exist (Proposition 5.8).

## Main declarations

* `IntervalNumber.mul_comm`;
* `IntervalNumber.addHi`, `IntervalNumber.add_closed`: the closed form of addition;
* `IntervalNumber.add_comm`, `IntervalNumber.add_assoc`, `IntervalNumber.add_zero`, and the
  `AddCommMonoid` instance they induce;
* `IntervalNumber.neg`, `IntervalNumber.neg_add`, `IntervalNumber.sub_eq_add_neg`;
* `IntervalNumber.join`, `IntervalNumber.meet` and their laws (join-semilattice, partial
  meet, absorption);
* `IntervalNumber.pair_lo_hi`, `IntervalNumber.abs_neg`: an interval number is the interval
  between its own endpoints, and `|-I| = |I|` (not a paper item; the conformance tests of the
  implementation check the second).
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
        (Finset.le_sup (f := id)
          (mem_candAdd_iff (c := ⊤).mpr (Or.inr (Or.inr (Or.inr ⟨hhi, rfl⟩)))))
    · simp only [addHi, hhi, ite_false]
      have hlo : I.lo + J.lo ≤ I.hi + J.hi := add_le_add' I.lo_le_hi J.lo_le_hi
      refine le_antisymm (Finset.sup_le ?_)
        (Finset.le_sup (f := id)
          (mem_candAdd_iff (c := I.hi + J.hi).mpr (Or.inr (Or.inr (Or.inl rfl)))))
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
  simp [addHi_zero, point_lo, point_hi]

/-- `I[0, 0]` is a left identity of addition. -/
theorem zero_add (I : IntervalNumber) : point 0 + I = I := by
  rw [add_closed]
  simp [zero_addHi, point_lo, point_hi]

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
    simp only [neg_lo, neg_hi, ofPair_lo, ofPair_hi, neg_one_mul, min_eq_right hle, max_eq_left hle]

/-- An interval number is the interval between its own endpoints. -/
theorem pair_lo_hi (I : IntervalNumber) : I[I.lo, I.hi] = I :=
  IntervalNumber.ext (min_eq_left I.lo_le_hi) (max_eq_right I.lo_le_hi)

/-- Negation does not change the absolute value: `|-I| = |I|`. Not stated in the paper; the
conformance tests of the implementation check it. -/
theorem abs_neg (I : IntervalNumber) : abs (-I) = abs I := by
  have e1 : (0 : EReal) ≤ -I.hi ↔ I.hi ≤ 0 := by
    constructor
    · intro h
      exact EReal.neg_le_neg_iff.mp (by simpa [neg_zero] using h)
    · intro h
      simpa [neg_zero] using EReal.neg_le_neg_iff.mpr h
  have e2 : (-I.lo : EReal) ≤ 0 ↔ 0 ≤ I.lo := by
    constructor
    · intro h
      simpa [neg_zero] using EReal.neg_le_neg_iff.mp (by simpa [neg_zero] using h)
    · intro h
      simpa [neg_zero] using EReal.neg_le_neg_iff.mpr h
  unfold abs
  rw [neg_lo, neg_hi]
  by_cases h1 : 0 ≤ I.lo
  · by_cases h2 : I.hi ≤ 0
    · -- `I` is the point `0`
      have hlo : I.lo = 0 := le_antisymm (I.lo_le_hi.trans h2) h1
      have hhi : I.hi = 0 := le_antisymm h2 (h1.trans I.lo_le_hi)
      have e : (-I : IntervalNumber) = I :=
        IntervalNumber.ext (by rw [neg_lo, hhi, neg_zero, hlo])
          (by rw [neg_hi, hlo, neg_zero, hhi])
      rw [ite_eq_left (show (0 : EReal) ≤ -I.hi from e1.mpr hhi.le), ite_eq_left h1]
      exact e
    · -- `I` is nonnegative and not the point `0`, so `-I` is nonpositive and not the point `0`
      rw [ite_eq_right (show ¬ (0 : EReal) ≤ -I.hi from fun h => h2 (e1.mp h)),
        ite_eq_left (show (-I.lo : EReal) ≤ 0 from e2.mpr h1), ite_eq_left h1,
        _root_.neg_neg, _root_.neg_neg]
      exact pair_lo_hi I
  · by_cases h2 : I.hi ≤ 0
    · -- `I` is nonpositive and not the point `0`, so `-I` is nonnegative
      rw [ite_eq_left (show (0 : EReal) ≤ -I.hi from e1.mpr h2), ite_eq_right h1, ite_eq_left h2]
      rfl
    · -- `I` contains `0` strictly, and so does `-I`
      rw [ite_eq_right (show ¬ (0 : EReal) ≤ -I.hi from fun h => h2 (e1.mp h)),
        ite_eq_right (show ¬ (-I.lo : EReal) ≤ 0 from fun h => h1 (e2.mp h)),
        ite_eq_right h1, ite_eq_right h2]
      simp [max_comm]

theorem top_add_bot : (⊤ : EReal) + ⊥ = ⊥ := EReal.add_eq_bot_iff.mpr (Or.inr rfl)

theorem bot_add_top : (⊥ : EReal) + ⊤ = ⊥ := EReal.add_eq_bot_iff.mpr (Or.inl rfl)


/-- The negated upper endpoint of a sum, `-H(a, b) = (-b) + (-a)`: the lower endpoint of the
negated sum. -/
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

/-- The negated lower endpoint of a sum, `-(a + b) = H(-b, -a)`: the upper endpoint of the
negated sum. -/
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
      rw [ite_eq_left ⟨rfl, Or.inl rfl⟩, ite_eq_left (Or.inl ⟨rfl, EReal.neg_top⟩)]
    · by_cases hb : a = ⊥
      · subst hb
        rw [ite_eq_left ⟨rfl, Or.inr rfl⟩, ite_eq_left (Or.inr ⟨rfl, EReal.neg_bot⟩)]
      · rw [ite_eq_right (fun h => h.2.elim ht hb),
          ite_eq_right (fun h => h.elim (fun h1 => ht h1.1) (fun h1 => hb h1.1))]
  · rw [ite_eq_right (fun h => hab h.1),
      ite_eq_right (fun h => h.elim (fun h1 => hab (h1.1.trans (EReal.neg_eq_bot_iff.mp h1.2).symm))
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

/-! ### Join-semilattice and partial meet

Under inclusion, `ℐ` has least upper bounds (`join`) but not greatest lower bounds for all
pairs: two disjoint interval numbers have no common nonempty lower bound, so `meet` is a
partial operation (it returns `none` for such pairs). -/

/-- The **join** of two interval numbers: the least interval number containing both. -/
def join (I J : IntervalNumber) : IntervalNumber :=
  ⟨min I.lo J.lo, max I.hi J.hi,
    le_trans (min_le_left I.lo J.lo) (le_trans I.lo_le_hi (le_max_left I.hi J.hi))⟩

instance : Max IntervalNumber := ⟨join⟩

/-- Two interval numbers contained in each other are equal. -/
theorem eq_of_le_of_le {I J : IntervalNumber} (h1 : I ≤ J) (h2 : J ≤ I) : I = J := by
  obtain ⟨a, b⟩ := le_iff.mp h1
  obtain ⟨a', b'⟩ := le_iff.mp h2
  exact IntervalNumber.ext (le_antisymm a' a) (le_antisymm b b')

@[simp]
theorem join_lo (I J : IntervalNumber) : (I ⊔ J).lo = min I.lo J.lo := rfl

@[simp] theorem join_hi (I J : IntervalNumber) : (I ⊔ J).hi = max I.hi J.hi := rfl

theorem le_join_left (I J : IntervalNumber) : I ≤ I ⊔ J := by
  rw [le_iff, join_lo, join_hi]
  exact ⟨min_le_left I.lo J.lo, le_max_left I.hi J.hi⟩

theorem le_join_right (I J : IntervalNumber) : J ≤ I ⊔ J := by
  rw [le_iff, join_lo, join_hi]
  exact ⟨min_le_right I.lo J.lo, le_max_right I.hi J.hi⟩

/-- The join is the least interval number containing both operands. -/
theorem join_le {I J K : IntervalNumber} (hI : I ≤ K) (hJ : J ≤ K) : I ⊔ J ≤ K := by
  obtain ⟨h1, h2⟩ := le_iff.mp hI
  obtain ⟨h1', h2'⟩ := le_iff.mp hJ
  rw [le_iff, join_lo, join_hi]
  exact ⟨le_min h1 h1', max_le h2 h2'⟩

/-- Join is commutative. -/
theorem join_comm (I J : IntervalNumber) : I ⊔ J = J ⊔ I :=
  IntervalNumber.ext (min_comm I.lo J.lo) (max_comm I.hi J.hi)

/-- Join is associative. -/
theorem join_assoc (I J K : IntervalNumber) : (I ⊔ J) ⊔ K = I ⊔ (J ⊔ K) :=
  IntervalNumber.ext (min_assoc I.lo J.lo K.lo) (max_assoc I.hi J.hi K.hi)

/-- Join is idempotent. -/
theorem join_idem (I : IntervalNumber) : I ⊔ I = I :=
  IntervalNumber.ext (min_self I.lo) (max_self I.hi)

/-- The join is the convex hull of the union of the two intervals. -/
theorem hullSet_union (I J : IntervalNumber) : hullSet (I.toSet ∪ J.toSet) = some (I ⊔ J) := by
  refine hullSet_eq (S := I.toSet ∪ J.toSet) (a := min I.lo J.lo) (b := max I.hi J.hi)
    ⟨I.lo, Set.mem_union_left _ (lo_mem_toSet I)⟩ (join I J).lo_le_hi ?_ ?_ ?_ ?_
  · rcases le_total I.lo J.lo with h | h
    · rw [min_eq_left h]
      exact Set.mem_union_left _ (lo_mem_toSet I)
    · rw [min_eq_right h]
      exact Set.mem_union_right _ (lo_mem_toSet J)
  · rcases le_total I.hi J.hi with h | h
    · rw [max_eq_right h]
      exact Set.mem_union_right _ (hi_mem_toSet J)
    · rw [max_eq_left h]
      exact Set.mem_union_left _ (hi_mem_toSet I)
  · intro c hc
    rcases hc with hc | hc
    · exact le_trans (min_le_left I.lo J.lo) ((Set.mem_Icc.mp hc).1)
    · exact le_trans (min_le_right I.lo J.lo) ((Set.mem_Icc.mp hc).1)
  · intro c hc
    rcases hc with hc | hc
    · exact le_trans (Set.mem_Icc.mp hc).2 (le_max_left I.hi J.hi)
    · exact le_trans (Set.mem_Icc.mp hc).2 (le_max_right I.hi J.hi)

open Classical in
/-- The **meet** of two interval numbers: the greatest interval number contained in both. It is
`none` when the two intervals are disjoint. -/
def meet (I J : IntervalNumber) : Option IntervalNumber :=
  if h : max I.lo J.lo ≤ min I.hi J.hi then
    some ⟨max I.lo J.lo, min I.hi J.hi, h⟩
  else none

theorem meet_of_le {I J : IntervalNumber} (h : max I.lo J.lo ≤ min I.hi J.hi) :
    meet I J = some ⟨max I.lo J.lo, min I.hi J.hi, h⟩ := by
  simp only [meet, dite_eq_left h]

theorem lo_meet {I J R : IntervalNumber} (h : meet I J = some R) :
    R.lo = max I.lo J.lo ∧ R.hi = min I.hi J.hi := by
  by_cases hc : max I.lo J.lo ≤ min I.hi J.hi
  · rw [meet_of_le hc, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := IntervalNumber.ext_iff.mp h.symm
    exact ⟨h1, h2⟩
  · rw [meet, dite_eq_right hc] at h
    exact absurd h (by simp)

/-- The meet is contained in both operands. -/
theorem meet_le {I J R : IntervalNumber} (h : meet I J = some R) : R ≤ I ∧ R ≤ J := by
  obtain ⟨h1, h2⟩ := lo_meet h
  rw [le_iff, le_iff, h1, h2]
  exact ⟨⟨le_max_left I.lo J.lo, min_le_left I.hi J.hi⟩,
    ⟨le_max_right I.lo J.lo, min_le_right I.hi J.hi⟩⟩

/-- The meet is the greatest interval number contained in both operands. -/
theorem le_meet {I J K : IntervalNumber} (hI : K ≤ I) (hJ : K ≤ J) :
    ∃ R, meet I J = some R ∧ K ≤ R := by
  obtain ⟨a, b⟩ := le_iff.mp hI
  obtain ⟨a', b'⟩ := le_iff.mp hJ
  have h : max I.lo J.lo ≤ min I.hi J.hi :=
    le_trans (max_le a a') (le_trans K.lo_le_hi (le_min b b'))
  refine ⟨⟨max I.lo J.lo, min I.hi J.hi, h⟩, meet_of_le h, ?_⟩
  rw [le_iff]
  exact ⟨max_le a a', le_min b b'⟩

/-- Meet is commutative. -/
theorem meet_comm (I J : IntervalNumber) : meet I J = meet J I := by
  simp only [meet, max_comm, min_comm]

/-- Meet is idempotent. -/
theorem meet_idem (I : IntervalNumber) : meet I I = some I := by
  rw [meet_of_le (I := I) (J := I) (by simpa using I.lo_le_hi)]
  exact congrArg some (IntervalNumber.ext (max_self I.lo) (min_self I.hi))

/-- Meet is associative: `I ⊓ (J ⊓ K)` and `(I ⊓ J) ⊓ K` coincide whenever all pairwise meets
exist. -/
theorem meet_assoc {I J K R S T S' : IntervalNumber} (hIJ : meet I J = some R)
    (hRK : meet R K = some S) (hJK : meet J K = some T) (hIT : meet I T = some S') : S = S' := by
  obtain ⟨h1, h2⟩ := lo_meet hRK
  obtain ⟨h3, h4⟩ := lo_meet hIT
  obtain ⟨h5, h6⟩ := lo_meet hIJ
  obtain ⟨h7, h8⟩ := lo_meet hJK
  refine IntervalNumber.ext ?_ ?_
  · rw [h1, h5, h3, h7]
    exact max_assoc I.lo J.lo K.lo
  · rw [h2, h6, h4, h8]
    exact min_assoc I.hi J.hi K.hi

/-- Absorption: `I ⊓ (I ⊔ J) = I`. -/
theorem meet_join_absorption (I J : IntervalNumber) : meet I (I ⊔ J) = some I := by
  have h : max I.lo (min I.lo J.lo) ≤ min I.hi (max I.hi J.hi) := by
    rw [max_eq_left (min_le_left I.lo J.lo), min_eq_left (le_max_left I.hi J.hi)]
    exact I.lo_le_hi
  rw [meet_of_le h]
  exact congrArg some (IntervalNumber.ext (max_eq_left (min_le_left I.lo J.lo))
    (min_eq_left (le_max_left I.hi J.hi)))

/-- Absorption: `I ⊔ (I ⊓ J) = I` when the meet exists. -/
theorem join_meet_absorption {I J R : IntervalNumber} (h : meet I J = some R) : I ⊔ R = I :=
  eq_of_le_of_le (join_le (le_iff.mpr ⟨le_rfl, le_rfl⟩) (meet_le h).1) (le_join_left I R)

/-- The meet of intersecting intervals is their intersection. -/
theorem toSet_meet {I J R : IntervalNumber} (h : meet I J = some R) :
    R.toSet = I.toSet ∩ J.toSet := by
  obtain ⟨h1, h2⟩ := lo_meet h
  rw [toSet, toSet, toSet, h1, h2, Set.Icc_inter_Icc]

/-! ### The signed zero of division -/

/-- The product of two nonpositive extended reals is nonnegative. -/
theorem mul_nonneg_of_nonpos {a b : EReal} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b :=
  EReal.mul_nonneg_iff.mpr (Or.inr ⟨ha, hb⟩)

/-- The product of a nonnegative and a nonpositive extended real is nonpositive. -/
theorem mul_nonpos_of_nonneg_of_nonpos {a b : EReal} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  by_contra h
  rcases EReal.mul_pos_iff.mp (lt_of_not_ge h) with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact absurd h2 (not_lt_of_ge hb)
  · exact absurd h1 (not_lt_of_ge ha)

theorem mul_nonpos_of_nonpos_of_nonneg {a b : EReal} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  rw [EReal.mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos hb ha

/-- When `K` reaches `0` and below, some corner of `I * K` has a value at most `0`. -/
theorem exists_nonpos_corner (I K : IntervalNumber) (hK0 : 0 ≤ K.hi) (hK : K.lo < 0) :
    ∃ c ∈ cand I K, c ≤ (0 : EReal) := by
  by_cases h : (0 : EReal) ≤ I.hi
  · exact ⟨I.hi * K.lo, mem_cand_of_mem_V (Or.inr rfl) (Or.inl rfl) (mul_mem_V _ _),
    mul_nonpos_of_nonneg_of_nonpos h hK.le⟩
  · push Not at h
    exact ⟨I.hi * K.hi, mem_cand_of_mem_V (Or.inr rfl) (Or.inr rfl) (mul_mem_V _ _),
      mul_nonpos_of_nonpos_of_nonneg h.le hK0⟩

/-- When `K` reaches `0`, some corner of `I * K` has a value at least `0`. -/
theorem exists_nonneg_corner (I K : IntervalNumber) (hK0 : 0 ≤ K.hi) (hK : K.lo < 0) :
    ∃ c ∈ cand I K, (0 : EReal) ≤ c := by
  by_cases h : (0 : EReal) ≤ I.lo
  · exact ⟨I.lo * K.hi, mem_cand_of_mem_V (Or.inl rfl) (Or.inr rfl) (mul_mem_V _ _),
      EReal.mul_nonneg h hK0⟩
  · push Not at h
    exact ⟨I.lo * K.lo, mem_cand_of_mem_V (Or.inl rfl) (Or.inl rfl) (mul_mem_V _ _),
      mul_nonneg_of_nonpos h.le hK.le⟩

theorem lo_mul_le_zero (I K : IntervalNumber) (hK0 : 0 ≤ K.hi) (hK : K.lo < 0) :
    (I * K).lo ≤ (0 : EReal) := by
  rw [mul_lo]
  obtain ⟨c, hc, h0⟩ := exists_nonpos_corner I K hK0 hK
  exact (Finset.inf_le hc).trans h0

theorem zero_le_hi_mul (I K : IntervalNumber) (hK0 : 0 ≤ K.hi) (hK : K.lo < 0) :
    (0 : EReal) ≤ (I * K).hi := by
  rw [mul_hi]
  obtain ⟨c, hc, h0⟩ := exists_nonneg_corner I K hK0 hK
  exact le_trans h0 (Finset.le_sup (f := id) hc)

theorem lo_mul_eq_bot_of_hi_top {I K : IntervalNumber} (hI : I.hi = ⊤) (hK : K.lo < 0) :
    (I * K).lo = ⊥ := by
  rw [mul_lo]
  have hc : (⊤ * K.lo : EReal) ∈ cand I K :=
    mem_cand_of_mem_V (hI ▸ Or.inr rfl) (Or.inl rfl) (mul_mem_V _ _)
  rw [EReal.top_mul_of_neg hK] at hc
  exact le_antisymm (Finset.inf_le hc) bot_le

theorem hi_mul_eq_top_of_lo_bot {I K : IntervalNumber} (hI : I.lo = ⊥) (hK : K.lo < 0) :
    (I * K).hi = ⊤ := by
  rw [mul_hi]
  have hc : (⊥ * K.lo : EReal) ∈ cand I K :=
    mem_cand_of_mem_V (hI ▸ Or.inl rfl) (Or.inl rfl) (mul_mem_V _ _)
  rw [EReal.bot_mul_of_neg hK] at hc
  exact le_antisymm le_top (Finset.le_sup (f := id) hc)

/-- **The signed zero**: if `K` reaches `0` from below, then the product of `I` with the zero of
Rule I, taken with the opposite sign, is contained in `I · K`. -/
theorem neg_mul_point_zero_le_mul {I K : IntervalNumber} (hK0 : 0 ≤ K.hi) (hK : K.lo < 0) :
    (-I) * point 0 ≤ I * K := by
  have h1 : (I * K).lo ≤ (0 : EReal) := lo_mul_le_zero I K hK0 hK
  have h2 : (0 : EReal) ≤ (I * K).hi := zero_le_hi_mul I K hK0 hK
  rw [le_iff, mul_comm (-I) (point 0), zero_mul_eq (-I)]
  simp only [neg_lo, neg_hi, EReal.neg_eq_bot_iff, EReal.neg_eq_top_iff]
  by_cases htop : I.hi = ⊤
  · by_cases hbot : I.lo = ⊥
    · rw [ite_eq_left ⟨htop, hbot⟩, ofPair_eq le_top]
      refine ⟨?_, ?_⟩
      · simp [lo_mul_eq_bot_of_hi_top htop hK]
      · simp [hi_mul_eq_top_of_lo_bot hbot hK]
    · rw [ite_eq_right (fun h => hbot h.2), ite_eq_left htop, lo_mul_eq_bot_of_hi_top htop hK]
      refine ⟨bot_le, ?_⟩
      rw [ofPair_hi]
      simpa using h2
  · by_cases hbot : I.lo = ⊥
    · rw [ite_eq_right (fun h => htop h.1), ite_eq_right htop, ite_eq_left hbot, ofPair_eq le_top]
      exact ⟨h1, by rw [hi_mul_eq_top_of_lo_bot hbot hK]⟩
    · rw [ite_eq_right (fun h => htop h.1), ite_eq_right htop, ite_eq_right hbot]
      simp only [ofPair_lo, ofPair_hi, min_self, max_self]
      exact ⟨h1, h2⟩

/-- Negation is monotone. -/
theorem neg_mono {I I' : IntervalNumber} (h : I ≤ I') : -I ≤ -I' := by
  obtain ⟨h1, h2⟩ := le_iff.mp h
  rw [le_iff]
  simp only [neg_lo, neg_hi, EReal.neg_le_neg_iff]
  exact ⟨h2, h1⟩

/-- The reciprocal of a divisor reaching `-∞` has a negative lower endpoint, unless the divisor
is the point `I[-∞, -∞]` itself. -/
theorem recip_lo_lt_zero_of_lo_bot {J : IntervalNumber} (hlo : J.lo = ⊥)
    (h : ¬ J = I[-∞, -∞]) : (recip J).lo < 0 := by
  have hbot : J.lo < 0 := hlo ▸ EReal.bot_lt_coe 0
  have hinvneg : ∀ {x : EReal}, x < 0 → x ≠ ⊥ → x⁻¹ < 0 := by
    intro x hx hxb
    have h1 : x⁻¹ = -((-x : EReal)⁻¹) := by
      rw [EReal.inv_neg x, _root_.neg_neg]
    rw [h1]
    exact EReal.neg_lt_zero.mpr (EReal.inv_pos_of_pos_ne_top (EReal.neg_pos.mpr hx)
      (fun ht => hxb (EReal.neg_eq_top_iff.mp ht)))
  rcases divisor_cases J with hc | hc | hc | ⟨-, hc2⟩
  · rcases hc with hc | hc
    · rw [hlo] at hc
      exact absurd hc (by simp)
    · rw [recip_eq_of_neg hc]
      exact hinvneg hc (fun hb => h (eq_pair_neg_top_iff.mpr ⟨hlo, hb⟩))
  · rw [hlo] at hc
    exact absurd hc (by simp)
  · simp only [recip_eq_of_hi_zero hc hbot]
    exact EReal.bot_lt_coe 0
  · simp only [recip_eq_of_straddle hbot hc2]
    exact EReal.bot_lt_coe 0

/-- The reciprocal of a divisor reaching `-∞` has a nonnegative upper endpoint. -/
theorem zero_le_recip_hi_of_lo_bot {J : IntervalNumber} (hlo : J.lo = ⊥) :
    (0 : EReal) ≤ (recip J).hi := by
  have hbot : J.lo < 0 := hlo ▸ EReal.bot_lt_coe 0
  rcases divisor_cases J with hc | hc | hc | ⟨-, hc2⟩
  · rcases hc with hc | hc
    · rw [hlo] at hc
      exact absurd hc (by simp)
    · rw [recip_eq_of_neg hc]
      simp [hlo, EReal.inv_bot]
  · rw [hlo] at hc
    exact absurd hc (by simp)
  · rw [recip_eq_of_hi_zero hc hbot]
    simp [hlo, EReal.inv_bot]
  · rw [recip_eq_of_straddle hbot hc2]
    exact le_top

/-- **Remark 5.4 for division**: away from the degenerate divisor `I[0, 0]`, division is monotone
in both arguments, the point divisor `I[-∞, -∞]` included. -/
theorem div_mono {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J')
    (h0 : ¬ (J.lo = 0 ∧ J.hi = 0)) : I / J ≤ I' / J' := by
  by_cases hJbot : J = I[-∞, -∞]
  · subst hJbot
    have hJ'lo : J'.lo = ⊥ := by
      obtain ⟨h1, -⟩ := le_iff.mp hJ
      have hlo : (I[-∞, -∞] : IntervalNumber).lo = ⊥ := by simp
      rw [hlo] at h1
      exact le_bot_iff.mp h1
    by_cases hJ' : J' = I[-∞, -∞]
    · rw [hJ', div_neg_top, div_neg_top]
      exact mul_mono (neg_mono hI) (incl_refl (point 0))
    · rw [div_neg_top, div_eq_of_ne hJ']
      refine incl_trans (mul_mono (neg_mono hI) (incl_refl (point 0))) ?_
      exact neg_mul_point_zero_le_mul (zero_le_recip_hi_of_lo_bot hJ'lo)
        (recip_lo_lt_zero_of_lo_bot hJ'lo hJ')
  · rw [div_eq_of_ne hJbot, div_eq_of_ne (fun h' => hJbot (le_pair_neg_top_iff.mp (h' ▸ hJ)))]
    exact mul_mono hI (recip_mono hJ h0)

end IntervalNumber

end
