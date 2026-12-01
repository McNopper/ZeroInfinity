module

public import IntervalNumbers.Algebra
public import IntervalNumbers.ClassicalForms
public import IntervalNumbers.Monotone
public import IntervalNumbers.Order

@[expose] public section

/-!
# Associativity away from zero (paper §5.4, Propositions 5.11 and 5.12)

Multiplication of interval numbers is not associative (paper Proposition 5.5); the counterexample
has the point `0` as its middle factor and the point `-∞` as its last. This file shows that both
ingredients are needed: multiplication is associative on the interval numbers not containing `0`,
which form a commutative monoid (Proposition 5.11), and on the bounded interval numbers (paper
§5.4, the paragraph on bounded interval numbers).

Both statements follow from one. If no corner of `P × Q` is an indeterminate pair, the candidate
set of `P · Q` consists of the four corner products (the paper's reduction to the classical
formula). If no corner of `(P · Q) × K` is one either, the candidate set of `(P · Q) · K` is the
set of the four products of an endpoint of `P · Q` with an endpoint of `K`, and each endpoint of
`P · Q` is one of the four corner products of `P` and `Q`. Multiplication by an endpoint of `K`
maps the interval between the endpoints of `P · Q` into the interval between their products with
that endpoint, whichever sign it has. So the candidates of `(P · Q) · K` lie between the least and
the greatest of the eight triple products, and the least and the greatest candidate are themselves
triple products: the hull is the hull of the set of the triple products, and that set does not
depend on the bracketing (`mul_assoc_of_cornersDefined`). No corner is an indeterminate pair when
no factor contains `0`, since then no endpoint is `0`, and when all factors are bounded, since
then no endpoint is infinite; in both cases the products are of the same kind again. The same
holds when no endpoint of a factor is `0` (`mul_assoc_of_endpointsNeZero` in `AssocSign.lean`),
and for every triple associativity is decided by the signs of the endpoints (Proposition 5.13,
in that file).

The file also proves the law of negation and multiplication, **Proposition 5.12** of the paper:
`(-I) · J = -(I · J)` when no endpoint of `I` is `0` or no endpoint of `J` is infinite, and not
in general. At such a pair of endpoints the value map is antisymmetric in its first argument, so
the candidate set of `(-I) · J` is the negation of the candidate set of `I · J`, and negation
maps the hull of a finite set onto the hull of its negation. Since `-I = (-1) · I`, the law is
the associativity of the three factors `(-1)`, `I` and `J`; at point intervals its failure is the
counterexample of Proposition 5.5.

## Main declarations

* `IntervalNumber.notMem_zero_iff`: an interval number avoids `0` iff it lies strictly on one
  side of it;
* `IntervalNumber.CornersDefined`: no corner of `I × J` is an indeterminate pair;
* `IntervalNumber.notMem_zero_mul`: the product of two interval numbers avoiding `0` avoids `0`;
* `IntervalNumber.Bounded`, `IntervalNumber.bounded_mul`: the bounded interval numbers, and their
  products are bounded;
* `IntervalNumber.mul_assoc_of_cornersDefined`: `(P · Q) · K = P · (Q · K)` when no corner of a
  product that occurs is an indeterminate pair;
* `IntervalNumber.mul_assoc_of_notMem_zero`: `(P · Q) · K = P · (Q · K)` for interval numbers
  avoiding `0` (**Proposition 5.11**);
* `IntervalNumber.mul_assoc_of_bounded`: `(P · Q) · K = P · (Q · K)` for bounded interval
  numbers;
* the `CommMonoid` instance on `IntervalNumber.WithoutZero`, the interval numbers avoiding `0`;
* `IntervalNumber.neg_mul_eq`: `(-I) · J = -(I · J)` when no endpoint of `I` is `0` or no endpoint
  of `J` is infinite (**Proposition 5.12**);
* `IntervalNumber.neg_mul_ne`, `IntervalNumber.neg_mul_ne_point`: the counterexamples outside
  that hypothesis.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### Interval numbers avoiding zero -/

/-- An interval number avoids `0` exactly when it lies strictly on one side of it. -/
theorem notMem_zero_iff {I : IntervalNumber} :
    (0 : EReal) ∉ I.toSet ↔ 0 < I.lo ∨ I.hi < 0 := by
  constructor
  · exact pos_or_neg_of_notMem_zero
  · rintro (h | h) hc
    · exact absurd (Set.mem_Icc.mp hc).1 (not_le.mpr h)
    · exact absurd (Set.mem_Icc.mp hc).2 (not_le.mpr h)

/-- Neither endpoint of an interval number avoiding `0` is `0`. -/
theorem lo_ne_zero_of_notMem_zero {I : IntervalNumber} (h : (0 : EReal) ∉ I.toSet) :
    I.lo ≠ 0 := fun h0 => h (h0 ▸ lo_mem_toSet I)

/-- Neither endpoint of an interval number avoiding `0` is `0`. -/
theorem hi_ne_zero_of_notMem_zero {I : IntervalNumber} (h : (0 : EReal) ∉ I.toSet) :
    I.hi ≠ 0 := fun h0 => h (h0 ▸ hi_mem_toSet I)

theorem MulDefined_of_ne_zero {a b : EReal} (ha : a ≠ 0) (hb : b ≠ 0) : MulDefined a b :=
  ⟨fun h => ha h.1, fun h => hb h.1⟩

/-- No corner of `I × J` is an indeterminate pair, so that `I · J` is given by the classical
formula of interval arithmetic (paper §4.1; `cand_eq_four`). -/
def CornersDefined (I J : IntervalNumber) : Prop :=
  ∀ i ∈ ({I.lo, I.hi} : Finset EReal), ∀ j ∈ ({J.lo, J.hi} : Finset EReal), MulDefined i j

/-- If both interval numbers avoid `0`, no corner is an indeterminate pair: no endpoint is `0`. -/
theorem cornersDefined_of_notMem_zero {I J : IntervalNumber} (hI : (0 : EReal) ∉ I.toSet)
    (hJ : (0 : EReal) ∉ J.toSet) : CornersDefined I J := by
  intro i hi j hj
  have hi' : i = I.lo ∨ i = I.hi := by simpa using hi
  have hj' : j = J.lo ∨ j = J.hi := by simpa using hj
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact MulDefined_of_ne_zero (lo_ne_zero_of_notMem_zero hI) (lo_ne_zero_of_notMem_zero hJ)
  · exact MulDefined_of_ne_zero (lo_ne_zero_of_notMem_zero hI) (hi_ne_zero_of_notMem_zero hJ)
  · exact MulDefined_of_ne_zero (hi_ne_zero_of_notMem_zero hI) (lo_ne_zero_of_notMem_zero hJ)
  · exact MulDefined_of_ne_zero (hi_ne_zero_of_notMem_zero hI) (hi_ne_zero_of_notMem_zero hJ)

/-- **The classical corner formula away from zero**: if both interval numbers avoid `0`, the
candidate set consists of the four corner products. -/
theorem cand_eq_corners {I J : IntervalNumber} (hI : (0 : EReal) ∉ I.toSet)
    (hJ : (0 : EReal) ∉ J.toSet) :
    cand I J = {I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi} :=
  cand_eq_four I J (cornersDefined_of_notMem_zero hI hJ)

/-! ### The sign of a product -/

/-- The product of two interval numbers with positive lower endpoint has a positive lower
endpoint. -/
theorem lo_pos_mul_lo_pos {I J : IntervalNumber} (hI : 0 < I.lo) (hJ : 0 < J.lo) :
    0 < (I * J).lo := by
  rw [mul_lo, cand_eq_corners (notMem_zero_iff.mpr (Or.inl hI)) (notMem_zero_iff.mpr (Or.inl hJ))]
  refine (Finset.lt_inf_iff EReal.zero_lt_top).mpr fun a ha => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact EReal.mul_pos hI hJ
  · exact EReal.mul_pos hI (hJ.trans_le J.lo_le_hi)
  · exact EReal.mul_pos (hI.trans_le I.lo_le_hi) hJ
  · exact EReal.mul_pos (hI.trans_le I.lo_le_hi) (hJ.trans_le J.lo_le_hi)

/-- The product of an interval number with positive lower endpoint and one with negative upper
endpoint has a negative upper endpoint. -/
theorem hi_neg_mul_lo_pos_hi_neg {I J : IntervalNumber} (hI : 0 < I.lo) (hJ : J.hi < 0) :
    (I * J).hi < 0 := by
  rw [mul_hi, cand_eq_corners (notMem_zero_iff.mpr (Or.inl hI)) (notMem_zero_iff.mpr (Or.inr hJ))]
  refine (Finset.sup_lt_iff EReal.bot_lt_zero).mpr fun a ha => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact EReal.mul_neg_iff.mpr (Or.inl ⟨hI, J.lo_le_hi.trans_lt hJ⟩)
  · exact EReal.mul_neg_iff.mpr (Or.inl ⟨hI, hJ⟩)
  · exact EReal.mul_neg_iff.mpr (Or.inl ⟨hI.trans_le I.lo_le_hi, J.lo_le_hi.trans_lt hJ⟩)
  · exact EReal.mul_neg_iff.mpr (Or.inl ⟨hI.trans_le I.lo_le_hi, hJ⟩)

/-- The product of an interval number with negative upper endpoint and one with positive lower
endpoint has a negative upper endpoint. -/
theorem hi_neg_mul_hi_neg_lo_pos {I J : IntervalNumber} (hI : I.hi < 0) (hJ : 0 < J.lo) :
    (I * J).hi < 0 := by
  have h := hi_neg_mul_lo_pos_hi_neg hJ hI
  rwa [mul_comm J I] at h

/-- The product of two interval numbers with negative upper endpoint has a positive lower
endpoint. -/
theorem lo_pos_mul_hi_neg {I J : IntervalNumber} (hI : I.hi < 0) (hJ : J.hi < 0) :
    0 < (I * J).lo := by
  rw [mul_lo, cand_eq_corners (notMem_zero_iff.mpr (Or.inr hI)) (notMem_zero_iff.mpr (Or.inr hJ))]
  refine (Finset.lt_inf_iff EReal.zero_lt_top).mpr fun a ha => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact EReal.mul_pos_iff.mpr (Or.inr ⟨I.lo_le_hi.trans_lt hI, J.lo_le_hi.trans_lt hJ⟩)
  · exact EReal.mul_pos_iff.mpr (Or.inr ⟨I.lo_le_hi.trans_lt hI, hJ⟩)
  · exact EReal.mul_pos_iff.mpr (Or.inr ⟨hI, J.lo_le_hi.trans_lt hJ⟩)
  · exact EReal.mul_pos_iff.mpr (Or.inr ⟨hI, hJ⟩)

/-- The product of two interval numbers avoiding `0` avoids `0`. -/
theorem notMem_zero_mul {I J : IntervalNumber} (hI : (0 : EReal) ∉ I.toSet)
    (hJ : (0 : EReal) ∉ J.toSet) : (0 : EReal) ∉ (I * J).toSet := by
  rw [notMem_zero_iff] at hI hJ ⊢
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ
  · exact Or.inl (lo_pos_mul_lo_pos hI hJ)
  · exact Or.inr (hi_neg_mul_lo_pos_hi_neg hI hJ)
  · exact Or.inr (hi_neg_mul_hi_neg_lo_pos hI hJ)
  · exact Or.inl (lo_pos_mul_hi_neg hI hJ)

/-! ### Negation and multiplication (paper §5.4, Proposition 5.12) -/

theorem mem_cand_neg_left {I J : IntervalNumber}
    (h : ∀ a ∈ ({I.lo, I.hi} : Finset EReal), ∀ b ∈ ({J.lo, J.hi} : Finset EReal),
      a ≠ 0 ∨ (b ≠ ⊤ ∧ b ≠ ⊥)) (c : EReal) : c ∈ cand (-I) J ↔ -c ∈ cand I J := by
  have h1 : ∀ c, c ∈ V (-I.hi) J.lo ↔ -c ∈ V I.hi J.lo :=
    fun c => mem_V_neg_left (h I.hi (by simp) J.lo (by simp)) c
  have h2 : ∀ c, c ∈ V (-I.hi) J.hi ↔ -c ∈ V I.hi J.hi :=
    fun c => mem_V_neg_left (h I.hi (by simp) J.hi (by simp)) c
  have h3 : ∀ c, c ∈ V (-I.lo) J.lo ↔ -c ∈ V I.lo J.lo :=
    fun c => mem_V_neg_left (h I.lo (by simp) J.lo (by simp)) c
  have h4 : ∀ c, c ∈ V (-I.lo) J.hi ↔ -c ∈ V I.lo J.hi :=
    fun c => mem_V_neg_left (h I.lo (by simp) J.hi (by simp)) c
  simp [cand, neg_lo, neg_hi, h1, h2, h3, h4, or_comm, or_left_comm, or_assoc]

/-- **Proposition 5.12** (negation and multiplication): `(-I) · J = -(I · J)` when no endpoint of
`I` is `0`, or no endpoint of `J` is infinite. The exception is real: `neg_mul_ne`. -/
theorem neg_mul_eq (I J : IntervalNumber)
    (h : (I.lo ≠ 0 ∧ I.hi ≠ 0) ∨ (J.lo ≠ ⊤ ∧ J.lo ≠ ⊥ ∧ J.hi ≠ ⊤ ∧ J.hi ≠ ⊥)) :
    (-I) * J = -(I * J) := by
  have h' : ∀ a ∈ ({I.lo, I.hi} : Finset EReal), ∀ b ∈ ({J.lo, J.hi} : Finset EReal),
      a ≠ 0 ∨ (b ≠ ⊤ ∧ b ≠ ⊥) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · rcases ha with rfl | rfl <;> exact Or.inl ‹_›
    · rcases hb with rfl | rfl <;> exact Or.inr ⟨‹_›, ‹_›⟩
  have hmem : ∀ c ∈ cand (-I) J, -c ∈ cand I J := fun c hc => (mem_cand_neg_left h' c).mp hc
  have hmem' : ∀ c ∈ cand I J, -c ∈ cand (-I) J :=
    fun c hc => (mem_cand_neg_left h' (-c)).mpr (by simpa using hc)
  have hne := cand_nonempty I J
  obtain ⟨a, ha, ha'⟩ := Finset.inf_mem_of_nonempty (f := id) hne
  obtain ⟨b, hb, hb'⟩ := Finset.sup_mem_of_nonempty (f := id) hne
  apply mul_eq_of_cand (I := -I) (J := J) (K := -(I * J))
  · show (-(I * J)).lo ∈ cand (-I) J
    rw [neg_lo, mul_hi, ← hb']
    simpa using hmem' b hb
  · show (-(I * J)).hi ∈ cand (-I) J
    rw [neg_hi, mul_lo, ← ha']
    simpa using hmem' a ha
  · intro c hc
    constructor
    · show (-(I * J)).lo ≤ c
      rw [neg_lo, mul_hi, ← hb']
      have hb_le : -c ≤ id b := by rw [hb']; exact Finset.le_sup (f := id) (hmem c hc)
      have hneg := EReal.neg_le_neg_iff.mpr hb_le
      rw [show -(-c) = c from _root_.neg_neg c] at hneg
      exact hneg
    · show c ≤ (-(I * J)).hi
      rw [neg_hi, mul_lo, ← ha']
      have ha_le : id a ≤ -c := by rw [ha']; exact Finset.inf_le (f := id) (hmem c hc)
      exact EReal.le_neg.mp ha_le

/-- **Proposition 5.12**, the counterexample: negation does not commute with multiplication in
general. For `I = [0, 2]` and `J = [-∞, -1]` the corner `(0, -∞)` of `I · J` is fixed when `I` is
negated, and Rule II gives it the value `{0, -∞}`, which is not symmetric: `(-I) · J` is the full
range, `-(I · J)` is not. -/
theorem neg_mul_ne :
    let I : IntervalNumber := ⟨(0 : EReal), (2 : EReal), by norm_num⟩
    let J : IntervalNumber := ⟨⊥, (-1 : EReal), bot_le⟩
    (-I) * J = ⟨⊥, ⊤, le_top⟩ ∧ -(I * J) = ⟨0, ⊤, le_top⟩ := by
  intro I J
  have e1 : (2 : EReal) * ⊥ = ⊥ := EReal.coe_mul_bot_of_pos (by norm_num)
  have e2 : (-(2 : EReal)) * ⊥ = ⊤ := EReal.coe_mul_bot_of_neg (by norm_num)
  have e3 : (2 : EReal) * (-1 : EReal) = (-(2 : EReal)) := by norm_num
  have e4 : (-(2 : EReal)) * (-1 : EReal) = (2 : EReal) := by norm_num
  have n1 : (1 : EReal) ≠ ⊥ := by exact_mod_cast EReal.coe_ne_bot 1
  have n2 : (1 : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top 1
  constructor
  · simp [I, J, mul_def, cand, V, e2, e4]
  · have hI : I * J = ⟨⊥, 0, bot_le⟩ := by
      apply IntervalNumber.ext
      · show (cand _ _).inf id = ⊥
        simp [I, J, cand, V, e1, e3]
      · show (cand _ _).sup id = 0
        simp [I, J, cand, V, e1, e3, EReal.neg_eq_bot_iff, EReal.neg_eq_top_iff, n1, n2]
    rw [hI]
    show IntervalNumber.ofPair (-(0 : EReal)) (-⊥) = ⟨0, ⊤, le_top⟩
    simp [ofPair]

/-- **Proposition 5.12**, the counterexample at point intervals: for `I = [0, 0]` and
`J = [-∞, -∞]` the two sides are `-Ω` and `Ω`. Since `-I = (-1) · I` (`neg_eq_scalar`), the left
bracketing `(a · b) · c` of the counterexample of Proposition 5.5 is `(-I) · J` and its right
bracketing `a · (b · c)` is `-(I · J)`: the failure of the law is that counterexample. -/
theorem neg_mul_ne_point :
    (-point (0 : EReal)) * point (-∞) = I[-∞, 0] ∧
      -(point (0 : EReal) * point (-∞)) = I[0, ∞] := by
  constructor
  · rw [neg_eq_scalar (point (0 : EReal)), bracket_ab_c]
  · rw [neg_eq_scalar (point (0 : EReal) * point (-∞)), bracket_a_bc]

/-! ### Product sets of extended reals -/

/-- The set of products `x · y` of an element of `X` with an element of `Y`. -/
def prodSet (X Y : Finset EReal) : Finset EReal :=
  X.biUnion fun x => Y.image fun y => x * y

theorem mem_prodSet {X Y : Finset EReal} {c : EReal} :
    c ∈ prodSet X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, c = x * y := by
  simp [prodSet, eq_comm]

theorem prodSet_nonempty {X Y : Finset EReal} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (prodSet X Y).Nonempty := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  exact ⟨a * b, mem_prodSet.mpr ⟨a, ha, b, hb, rfl⟩⟩

/-- Product sets are associative, by the associativity of the multiplication of `EReal`. -/
theorem prodSet_assoc (X Y Z : Finset EReal) :
    prodSet (prodSet X Y) Z = prodSet X (prodSet Y Z) := by
  ext c
  simp only [mem_prodSet]
  constructor
  · rintro ⟨a, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, mul_assoc x y z⟩
  · rintro ⟨x, hx, y, ⟨y', hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x * y', ⟨x, hx, y', hy, rfl⟩, z, hz, (mul_assoc x y' z).symm⟩

/-- Product sets are commutative, by the commutativity of the multiplication of `EReal`. -/
theorem prodSet_comm (X Y : Finset EReal) : prodSet X Y = prodSet Y X := by
  ext c
  simp only [mem_prodSet]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, EReal.mul_comm x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, EReal.mul_comm x y⟩

theorem prodSet_corners (a₀ a₁ b₀ b₁ : EReal) :
    prodSet {a₀, a₁} {b₀, b₁} = {a₀ * b₀, a₀ * b₁, a₁ * b₀, a₁ * b₁} := by
  ext c
  simp only [mem_prodSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a₀, Or.inl rfl, b₀, Or.inl rfl, rfl⟩
    · exact ⟨a₀, Or.inl rfl, b₁, Or.inr rfl, rfl⟩
    · exact ⟨a₁, Or.inr rfl, b₀, Or.inl rfl, rfl⟩
    · exact ⟨a₁, Or.inr rfl, b₁, Or.inr rfl, rfl⟩

/-- If no corner of `I × J` is an indeterminate pair, the candidate set is the product set of the
endpoint sets. -/
theorem cand_eq_prodSet {I J : IntervalNumber} (h : CornersDefined I J) :
    cand I J = prodSet {I.lo, I.hi} {J.lo, J.hi} :=
  (cand_eq_four I J h).trans (prodSet_corners I.lo I.hi J.lo J.hi).symm

/-! ### Bounded interval numbers -/

/-- An interval number is **bounded** if both its endpoints are real numbers. -/
def Bounded (I : IntervalNumber) : Prop := I.lo ≠ ⊥ ∧ I.hi ≠ ⊤

/-- The lower endpoint of a bounded interval number is not `+∞`. -/
theorem lo_ne_top_of_bounded {I : IntervalNumber} (h : Bounded I) : I.lo ≠ ⊤ := fun hlo =>
  h.2 (top_unique (by rw [← hlo]; exact I.lo_le_hi))

/-- The upper endpoint of a bounded interval number is not `-∞`. -/
theorem hi_ne_bot_of_bounded {I : IntervalNumber} (h : Bounded I) : I.hi ≠ ⊥ := fun hhi =>
  h.1 (bot_unique (by rw [← hhi]; exact I.lo_le_hi))

/-- The product of two real numbers of the extended line is defined. -/
theorem MulDefined_of_real {a b : EReal} (ha : a ≠ ⊥) (ha' : a ≠ ⊤) (hb : b ≠ ⊥) (hb' : b ≠ ⊤) :
    MulDefined a b :=
  ⟨fun h => h.2.elim hb' hb, fun h => h.2.elim ha' ha⟩

/-- The product of two real numbers of the extended line is a real number. -/
theorem mul_ne_bot_and_ne_top {a b : EReal} (ha : a ≠ ⊥) (ha' : a ≠ ⊤) (hb : b ≠ ⊥)
    (hb' : b ≠ ⊤) : a * b ≠ ⊥ ∧ a * b ≠ ⊤ := by
  lift a to ℝ using ⟨ha', ha⟩
  lift b to ℝ using ⟨hb', hb⟩
  rw [← EReal.coe_mul]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- If both interval numbers are bounded, no corner is an indeterminate pair: no endpoint is
infinite. -/
theorem cornersDefined_of_bounded {I J : IntervalNumber} (hI : Bounded I) (hJ : Bounded J) :
    CornersDefined I J := by
  intro i hi j hj
  have hi' : i = I.lo ∨ i = I.hi := by simpa using hi
  have hj' : j = J.lo ∨ j = J.hi := by simpa using hj
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact MulDefined_of_real hI.1 (lo_ne_top_of_bounded hI) hJ.1 (lo_ne_top_of_bounded hJ)
  · exact MulDefined_of_real hI.1 (lo_ne_top_of_bounded hI) (hi_ne_bot_of_bounded hJ) hJ.2
  · exact MulDefined_of_real (hi_ne_bot_of_bounded hI) hI.2 hJ.1 (lo_ne_top_of_bounded hJ)
  · exact MulDefined_of_real (hi_ne_bot_of_bounded hI) hI.2 (hi_ne_bot_of_bounded hJ) hJ.2

/-- The product of two bounded interval numbers is bounded: its endpoints are corner products. -/
theorem bounded_mul {I J : IntervalNumber} (hI : Bounded I) (hJ : Bounded J) :
    Bounded (I * J) := by
  have hc := cand_eq_four I J (cornersDefined_of_bounded hI hJ)
  have hfin : ∀ c ∈ cand I J, c ≠ ⊥ ∧ c ≠ ⊤ := by
    intro c hcc
    rw [hc] at hcc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcc
    rcases hcc with rfl | rfl | rfl | rfl
    · exact mul_ne_bot_and_ne_top hI.1 (lo_ne_top_of_bounded hI) hJ.1 (lo_ne_top_of_bounded hJ)
    · exact mul_ne_bot_and_ne_top hI.1 (lo_ne_top_of_bounded hI) (hi_ne_bot_of_bounded hJ) hJ.2
    · exact mul_ne_bot_and_ne_top (hi_ne_bot_of_bounded hI) hI.2 hJ.1 (lo_ne_top_of_bounded hJ)
    · exact mul_ne_bot_and_ne_top (hi_ne_bot_of_bounded hI) hI.2 (hi_ne_bot_of_bounded hJ) hJ.2
  obtain ⟨a, ha, ha'⟩ := Finset.inf_mem_of_nonempty (f := id) (cand_nonempty I J)
  obtain ⟨b, hb, hb'⟩ := Finset.sup_mem_of_nonempty (f := id) (cand_nonempty I J)
  refine ⟨?_, ?_⟩
  · rw [mul_lo, ← ha']
    exact (hfin a ha).1
  · rw [mul_hi, ← hb']
    exact (hfin b hb).2

/-! ### The candidate set of a doubly bracketed product -/

/-- Multiplication by `k` maps `a₀ ≤ s ≤ a₁` into the interval between `a₀ · k` and `a₁ · k`. -/
theorem mul_min_le_mul_le_max_of_le_of_le {a₀ a₁ s k : EReal} (h0 : a₀ ≤ s) (h1 : s ≤ a₁) :
    min (a₀ * k) (a₁ * k) ≤ s * k ∧ s * k ≤ max (a₁ * k) (a₀ * k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h0 hk),
      le_trans (mul_le_mul_of_nonneg_right h1 hk) (le_max_left _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (EReal.mul_le_mul_of_nonpos_right h1 hk),
      le_trans (EReal.mul_le_mul_of_nonpos_right h0 hk) (le_max_right _ _)⟩

/-- The endpoints of `K`, with a proof that the set is not empty. -/
theorem endpoints_nonempty (K : IntervalNumber) : ({K.lo, K.hi} : Finset EReal).Nonempty :=
  ⟨K.lo, by simp⟩

/-- **The candidate set of `(P · Q) · K`**: if no corner of `(P · Q) × K` is an indeterminate
pair, it has the same least and greatest element as the eight triple products of a candidate of
`P · Q` with an endpoint of `K`, so the two sets have the same hull. -/
theorem hull_cand_mul_eq_hull_prodSet {P Q K : IntervalNumber} (h : CornersDefined (P * Q) K) :
    hull (cand_nonempty (P * Q) K) =
      hull (prodSet_nonempty (cand_nonempty P Q) (endpoints_nonempty K)) := by
  have hc : cand (P * Q) K = {(P * Q).lo * K.lo, (P * Q).lo * K.hi, (P * Q).hi * K.lo,
      (P * Q).hi * K.hi} := cand_eq_four (P * Q) K h
  have hlo : (P * Q).lo ∈ cand P Q := by
    obtain ⟨a, ha, h⟩ := Finset.inf_mem_of_nonempty (f := id) (cand_nonempty P Q)
    rw [mul_lo, ← h]
    exact ha
  have hhi : (P * Q).hi ∈ cand P Q := by
    obtain ⟨a, ha, h⟩ := Finset.sup_mem_of_nonempty (f := id) (cand_nonempty P Q)
    rw [mul_hi, ← h]
    exact ha
  -- every candidate of `(P · Q) · K` is a triple product
  have hsub : ∀ c ∈ cand (P * Q) K, c ∈ prodSet (cand P Q) {K.lo, K.hi} := by
    intro c hcc
    rw [hc] at hcc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcc
    rcases hcc with rfl | rfl | rfl | rfl
    · exact mem_prodSet.mpr ⟨(P * Q).lo, hlo, K.lo, by simp, rfl⟩
    · exact mem_prodSet.mpr ⟨(P * Q).lo, hlo, K.hi, by simp, rfl⟩
    · exact mem_prodSet.mpr ⟨(P * Q).hi, hhi, K.lo, by simp, rfl⟩
    · exact mem_prodSet.mpr ⟨(P * Q).hi, hhi, K.hi, by simp, rfl⟩
  -- every triple product lies between the least and the greatest candidate
  have key : ∀ s ∈ cand P Q, ∀ k ∈ ({K.lo, K.hi} : Finset EReal),
      (cand (P * Q) K).inf id ≤ s * k ∧ s * k ≤ (cand (P * Q) K).sup id := by
    intro s hs k hk
    obtain ⟨h0, h1⟩ :=
      mul_min_le_mul_le_max_of_le_of_le (Finset.inf_le (f := id) hs) (Finset.le_sup (f := id) hs)
        (k := k)
    rw [← mul_lo, ← mul_hi] at h0 h1
    have hk' : k = K.lo ∨ k = K.hi := by simpa using hk
    have hmemlo : (P * Q).lo * k ∈ cand (P * Q) K := by
      rcases hk' with rfl | rfl <;> (rw [hc]; simp)
    have hmemhi : (P * Q).hi * k ∈ cand (P * Q) K := by
      rcases hk' with rfl | rfl <;> (rw [hc]; simp)
    exact ⟨le_trans (le_min (Finset.inf_le (f := id) hmemlo) (Finset.inf_le (f := id) hmemhi)) h0,
      le_trans h1 (max_le (Finset.le_sup (f := id) hmemhi) (Finset.le_sup (f := id) hmemlo))⟩
  have hinf_mem : (cand (P * Q) K).inf id ∈ cand (P * Q) K := by
    obtain ⟨a, ha, h⟩ := Finset.inf_mem_of_nonempty (f := id) (cand_nonempty (P * Q) K)
    rw [← h]
    exact ha
  have hsup_mem : (cand (P * Q) K).sup id ∈ cand (P * Q) K := by
    obtain ⟨a, ha, h⟩ := Finset.sup_mem_of_nonempty (f := id) (cand_nonempty (P * Q) K)
    rw [← h]
    exact ha
  have hab : (cand (P * Q) K).inf id ≤ (cand (P * Q) K).sup id :=
    le_trans (Finset.inf_le (f := id) hinf_mem) (Finset.le_sup (f := id) hinf_mem)
  have hinf : (cand (P * Q) K).inf id ≤ (prodSet (cand P Q) {K.lo, K.hi}).inf id := by
    refine Finset.le_inf fun c hc => ?_
    obtain ⟨s, hs, k, hk, rfl⟩ := mem_prodSet.mp hc
    exact (key s hs k hk).1
  have hsup : (prodSet (cand P Q) {K.lo, K.hi}).sup id ≤ (cand (P * Q) K).sup id := by
    refine Finset.sup_le fun c hc => ?_
    obtain ⟨s, hs, k, hk, rfl⟩ := mem_prodSet.mp hc
    exact (key s hs k hk).2
  rw [hull_eq (cand_nonempty (P * Q) K) hab hinf_mem hsup_mem
      (fun c hc => Finset.inf_le (f := id) hc) (fun c hc => Finset.le_sup (f := id) hc),
    hull_eq (prodSet_nonempty (cand_nonempty P Q) (endpoints_nonempty K)) hab
      (hsub _ hinf_mem) (hsub _ hsup_mem)
      (fun c hc => hinf.trans (Finset.inf_le (f := id) hc))
      (fun c hc => (Finset.le_sup (f := id) hc).trans hsup)]

/-! ### Associativity -/

/-- **Associativity without indeterminate corners**: `(P · Q) · K = P · (Q · K)` when no corner of
the four products that occur is an indeterminate pair. Both sides are then the hull of the eight
triple products of the endpoints, which do not depend on the bracketing. -/
theorem mul_assoc_of_cornersDefined {P Q K : IntervalNumber} (hPQ : CornersDefined P Q)
    (hQK : CornersDefined Q K) (hPQK : CornersDefined (P * Q) K)
    (hQKP : CornersDefined (Q * K) P) : (P * Q) * K = P * (Q * K) := by
  calc
    (P * Q) * K = hull (cand_nonempty (P * Q) K) := rfl
    _ = hull (prodSet_nonempty (cand_nonempty P Q) (endpoints_nonempty K)) :=
        hull_cand_mul_eq_hull_prodSet hPQK
    _ = hull (prodSet_nonempty (cand_nonempty Q K) (endpoints_nonempty P)) := by
        congr 1
        show prodSet (cand P Q) {K.lo, K.hi} = prodSet (cand Q K) {P.lo, P.hi}
        rw [cand_eq_prodSet hPQ, cand_eq_prodSet hQK, prodSet_assoc,
          prodSet_comm (prodSet {Q.lo, Q.hi} {K.lo, K.hi}) {P.lo, P.hi}]
    _ = hull (cand_nonempty (Q * K) P) :=
        (hull_cand_mul_eq_hull_prodSet hQKP).symm
    _ = Q * K * P := rfl
    _ = P * (Q * K) := mul_comm _ _

/-- **Associativity away from zero** (paper Proposition 5.11): multiplication of interval numbers
is associative on triples in which no factor contains `0`. -/
theorem mul_assoc_of_notMem_zero {P Q K : IntervalNumber} (hP : (0 : EReal) ∉ P.toSet)
    (hQ : (0 : EReal) ∉ Q.toSet) (hK : (0 : EReal) ∉ K.toSet) :
    (P * Q) * K = P * (Q * K) :=
  mul_assoc_of_cornersDefined (cornersDefined_of_notMem_zero hP hQ)
    (cornersDefined_of_notMem_zero hQ hK)
    (cornersDefined_of_notMem_zero (notMem_zero_mul hP hQ) hK)
    (cornersDefined_of_notMem_zero (notMem_zero_mul hQ hK) hP)

/-- **Associativity on bounded interval numbers** (paper §5.4, the paragraph on bounded interval
numbers): multiplication of interval numbers is associative on triples in which every factor is
bounded, whether or not a factor contains `0`. Together with `mul_assoc_of_notMem_zero`:
associativity can fail only for a triple with a factor that contains `0` and a factor that is
unbounded, as in the counterexample of Proposition 5.5. -/
theorem mul_assoc_of_bounded {P Q K : IntervalNumber} (hP : Bounded P) (hQ : Bounded Q)
    (hK : Bounded K) : (P * Q) * K = P * (Q * K) :=
  mul_assoc_of_cornersDefined (cornersDefined_of_bounded hP hQ) (cornersDefined_of_bounded hQ hK)
    (cornersDefined_of_bounded (bounded_mul hP hQ) hK)
    (cornersDefined_of_bounded (bounded_mul hQ hK) hP)

/-- The interval numbers that do not contain `0`. -/
def WithoutZero : Type := {I : IntervalNumber // (0 : EReal) ∉ I.toSet}

instance : Mul WithoutZero := ⟨fun I J => ⟨I.1 * J.1, notMem_zero_mul I.2 J.2⟩⟩

theorem zero_notMem_point_one : (0 : EReal) ∉ (point 1).toSet := by
  simp [toSet]

instance : One WithoutZero := ⟨⟨point 1, zero_notMem_point_one⟩⟩

/-- The interval numbers not containing `0` form a commutative monoid (paper Proposition 5.11). -/
instance : CommMonoid WithoutZero where
  mul_assoc I J K := Subtype.ext (mul_assoc_of_notMem_zero I.2 J.2 K.2)
  mul_one I := Subtype.ext (mul_one I.1)
  one_mul I := Subtype.ext (one_mul I.1)
  mul_comm I J := Subtype.ext (mul_comm I.1 J.1)

end IntervalNumber

end
