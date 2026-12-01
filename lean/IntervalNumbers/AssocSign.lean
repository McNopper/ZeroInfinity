module

public import IntervalNumbers.Assoc

@[expose] public section

/-!
# Associativity is decided by signs (paper §5.4, Proposition 5.13)

Multiplication of interval numbers is not associative (Proposition 5.5), and it is associative on
the interval numbers that do not contain `0` (Proposition 5.11) and on the bounded ones. This file
decides associativity for every triple.

The **sign** `σ(x)` of an extended real keeps the two infinities apart: `σ(-∞) = -∞`, `σ(x) = -1`
for a real `x < 0`, `σ(0) = 0`, `σ(x) = 1` for a real `x > 0`, and `σ(∞) = ∞`. The sign of an
interval number is the interval number of the signs of its endpoints. Then

* `σ(I · J) = σ(I) · σ(J)`: the sign is a homomorphism for the product, because it is monotone,
  multiplicative on the extended reals and maps the value map `𝒱` to itself;
* `(P · Q) · K = P · (Q · K)` exactly when `(σP · σQ) · σK = σP · (σQ · σK)`.

For the second statement, both bracketings contain the eight triple products `xᵢ · yⱼ · kₗ` of
endpoints (with `0 · ±∞` read as `0`), and each of their endpoints is `-∞`, `0`, `∞` or one of
these products, since the rules add only infinite values and a product with an infinite factor is
`-∞`, `0` or `∞`. So an endpoint that is real and nonzero is the least, respectively the greatest,
triple product on both sides: the two bracketings can differ only at an endpoint that is `-∞`,
`0` or `∞` in one of them, and such an endpoint is determined by its sign.

There are `15` interval numbers with endpoints in `{-∞, -1, 0, 1, ∞}`, so associativity of an
arbitrary triple is that of one of `15³ = 3375` triples, and a family of interval numbers is
associative exactly when the set of its signs is.

One such family is proved associative directly: the interval numbers no endpoint of which is `0`.
No corner of a product of two of them is an indeterminate pair, and they are closed under
multiplication, so they form a commutative monoid, which contains the interval numbers that do
not contain `0`.

## Main declarations

* `IntervalNumber.sgn`, `IntervalNumber.sgnI`: the sign of an extended real and of an interval
  number;
* `IntervalNumber.sgn_mul`, `IntervalNumber.sgn_mono`, `IntervalNumber.image_sgn_V`: the sign is
  multiplicative, monotone, and maps `𝒱(a, b)` to `𝒱(σ(a), σ(b))`;
* `IntervalNumber.sgnI_mul`: `σ(I · J) = σ(I) · σ(J)`;
* `IntervalNumber.mem_cand_mul_cases`, `IntervalNumber.triple_mem_mul_mul`: the endpoints of
  `(A · B) · C` and the triple products;
* `IntervalNumber.mul_assoc_iff_sgnI`, `IntervalNumber.mul_assoc_iff_of_sgnI_eq`:
  Proposition 5.13;
* `IntervalNumber.endpointsNeZero_mul`, `IntervalNumber.mul_assoc_of_endpointsNeZero`: the
  interval numbers no endpoint of which is `0` are closed under multiplication, and
  multiplication is associative on them.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### The sign of a real number -/

/-- The sign of a real number, as a real number: `-1`, `0` or `1`. -/
def rsgn (r : ℝ) : ℝ := if r < 0 then -1 else if r = 0 then 0 else 1

theorem rsgn_of_neg {r : ℝ} (h : r < 0) : rsgn r = -1 := by
  rw [rsgn, ite_eq_left h]

theorem rsgn_zero : rsgn 0 = 0 := by
  rw [rsgn, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

theorem rsgn_of_pos {r : ℝ} (h : 0 < r) : rsgn r = 1 := by
  rw [rsgn, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne']

theorem rsgn_eq_zero_iff {r : ℝ} : rsgn r = 0 ↔ r = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [rsgn_of_neg hr]
    constructor
    · intro h
      norm_num at h
    · intro h
      exact absurd h hr.ne
  · rw [rsgn_zero]
  · rw [rsgn_of_pos hr]
    constructor
    · intro h
      norm_num at h
    · intro h
      exact absurd h hr.ne'

/-- The sign of a real number is multiplicative. -/
theorem rsgn_mul (r s : ℝ) : rsgn (r * s) = rsgn r * rsgn s := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [rsgn_of_pos (mul_pos_of_neg_of_neg hr hs), rsgn_of_neg hr, rsgn_of_neg hs]
    norm_num
  · rw [mul_zero, rsgn_zero, mul_zero]
  · rw [rsgn_of_neg (mul_neg_of_neg_of_pos hr hs), rsgn_of_neg hr, rsgn_of_pos hs]
    norm_num
  · rw [zero_mul, rsgn_zero, zero_mul]
  · rw [zero_mul, rsgn_zero, zero_mul]
  · rw [zero_mul, rsgn_zero, zero_mul]
  · rw [rsgn_of_neg (mul_neg_of_pos_of_neg hr hs), rsgn_of_pos hr, rsgn_of_neg hs]
    norm_num
  · rw [mul_zero, rsgn_zero, mul_zero]
  · rw [rsgn_of_pos (mul_pos hr hs), rsgn_of_pos hr, rsgn_of_pos hs]
    norm_num

/-- The sign of a real number is monotone. -/
theorem rsgn_mono {r s : ℝ} (h : r ≤ s) : rsgn r ≤ rsgn s := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [rsgn_of_neg hr]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [rsgn_of_neg hs]
    · rw [rsgn_zero]
      norm_num
    · rw [rsgn_of_pos hs]
      norm_num
  · rw [rsgn_zero]
    rcases lt_or_eq_of_le h with hs | hs
    · rw [rsgn_of_pos hs]
      norm_num
    · rw [← hs, rsgn_zero]
  · rw [rsgn_of_pos hr, rsgn_of_pos (lt_of_lt_of_le hr h)]

/-! ### The sign of an extended real -/

/-- The **sign** `σ(x)` of an extended real, with the two infinities kept apart: `σ(-∞) = -∞`,
`σ(x) = -1` for a real `x < 0`, `σ(0) = 0`, `σ(x) = 1` for a real `x > 0`, `σ(∞) = ∞`
(paper Proposition 5.13). -/
def sgn : EReal → EReal
  | ⊥ => ⊥
  | (r : ℝ) => ((rsgn r : ℝ) : EReal)
  | ⊤ => ⊤

theorem sgn_bot : sgn ⊥ = ⊥ := rfl

theorem sgn_top : sgn ⊤ = ⊤ := rfl

theorem sgn_coe (r : ℝ) : sgn (r : EReal) = ((rsgn r : ℝ) : EReal) := rfl

theorem sgn_zero : sgn 0 = 0 := by
  rw [← EReal.coe_zero, sgn_coe, rsgn_zero]

theorem sgn_eq_bot_iff {x : EReal} : sgn x = ⊥ ↔ x = ⊥ := by
  induction x using EReal.rec
  · rw [sgn_bot]
  · rename_i r
    rw [sgn_coe]
    exact ⟨fun h => absurd h (EReal.coe_ne_bot _), fun h => absurd h (EReal.coe_ne_bot _)⟩
  · rw [sgn_top]

theorem sgn_eq_top_iff {x : EReal} : sgn x = ⊤ ↔ x = ⊤ := by
  induction x using EReal.rec
  · rw [sgn_bot]
  · rename_i r
    rw [sgn_coe]
    exact ⟨fun h => absurd h (EReal.coe_ne_top _), fun h => absurd h (EReal.coe_ne_top _)⟩
  · rw [sgn_top]

theorem sgn_eq_zero_iff {x : EReal} : sgn x = 0 ↔ x = 0 := by
  induction x using EReal.rec
  · rw [sgn_bot]
  · rename_i r
    rw [sgn_coe, EReal.coe_eq_zero, EReal.coe_eq_zero]
    exact rsgn_eq_zero_iff
  · rw [sgn_top]

/-- The sign of a positive extended real is positive. -/
theorem sgn_pos_of_pos {x : EReal} (h : 0 < x) : 0 < sgn x := by
  induction x using EReal.rec
  · exact absurd h not_lt_bot
  · rename_i r
    rw [sgn_coe, rsgn_of_pos (EReal.coe_pos.mp h)]
    exact EReal.coe_pos.mpr one_pos
  · rw [sgn_top]
    exact EReal.zero_lt_top

/-- The sign of a negative extended real is negative. -/
theorem sgn_neg_of_neg {x : EReal} (h : x < 0) : sgn x < 0 := by
  induction x using EReal.rec
  · rw [sgn_bot]
    exact EReal.bot_lt_zero
  · rename_i r
    rw [sgn_coe, rsgn_of_neg (EReal.coe_neg'.mp h)]
    exact EReal.coe_neg'.mpr (by norm_num)
  · exact absurd h not_top_lt

/-- The sign is monotone. -/
theorem sgn_mono : Monotone sgn := by
  intro x y h
  induction x using EReal.rec
  · rw [sgn_bot]
    exact bot_le
  · rename_i r
    induction y using EReal.rec
    · exact absurd h (not_le_of_gt (EReal.bot_lt_coe r))
    · rename_i s
      rw [sgn_coe, sgn_coe]
      exact EReal.coe_le_coe_iff.mpr (rsgn_mono (EReal.coe_le_coe_iff.mp h))
    · rw [sgn_top]
      exact le_top
  · rw [top_le_iff.mp h]

/-- The sign is multiplicative, for the total product of `EReal` (`0 · ±∞ = 0`). -/
theorem sgn_mul (a b : EReal) : sgn (a * b) = sgn a * sgn b := by
  induction a using EReal.rec
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [EReal.bot_mul_of_neg hb, sgn_top, sgn_bot, EReal.bot_mul_of_neg (sgn_neg_of_neg hb)]
    · rw [mul_zero, sgn_zero, mul_zero]
    · rw [EReal.bot_mul_of_pos hb, sgn_bot, EReal.bot_mul_of_pos (sgn_pos_of_pos hb)]
  · rename_i r
    induction b using EReal.rec
    · rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [EReal.coe_mul_bot_of_neg hr, sgn_top, sgn_bot, sgn_coe, rsgn_of_neg hr,
          EReal.coe_mul_bot_of_neg (by norm_num)]
      · rw [EReal.coe_zero, zero_mul, sgn_zero, zero_mul]
      · rw [EReal.coe_mul_bot_of_pos hr, sgn_bot, sgn_coe, rsgn_of_pos hr,
          EReal.coe_mul_bot_of_pos one_pos]
    · rename_i s
      rw [← EReal.coe_mul, sgn_coe, sgn_coe, sgn_coe, rsgn_mul, EReal.coe_mul]
    · rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [EReal.coe_mul_top_of_neg hr, sgn_bot, sgn_top, sgn_coe, rsgn_of_neg hr,
          EReal.coe_mul_top_of_neg (by norm_num)]
      · rw [EReal.coe_zero, zero_mul, sgn_zero, zero_mul]
      · rw [EReal.coe_mul_top_of_pos hr, sgn_top, sgn_coe, rsgn_of_pos hr,
          EReal.coe_mul_top_of_pos one_pos]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [EReal.top_mul_of_neg hb, sgn_bot, sgn_top, EReal.top_mul_of_neg (sgn_neg_of_neg hb)]
    · rw [mul_zero, sgn_zero, mul_zero]
    · rw [EReal.top_mul_of_pos hb, sgn_top, EReal.top_mul_of_pos (sgn_pos_of_pos hb)]

/-- The sign maps the value map to the value map: `σ[𝒱(a, b)] = 𝒱(σ(a), σ(b))`. The product is
multiplicative, an indeterminate pair has an indeterminate pair of signs and conversely, and the
value that a rule adds is infinite, hence its own sign. -/
theorem image_sgn_V (a b : EReal) : (V a b).image sgn = V (sgn a) (sgn b) := by
  unfold V
  rw [Finset.image_union, Finset.image_singleton, sgn_mul]
  by_cases h1 : a = 0 ∧ (b = ⊤ ∨ b = ⊥)
  · have h1' : sgn a = 0 ∧ (sgn b = ⊤ ∨ sgn b = ⊥) := by
      rw [sgn_eq_zero_iff, sgn_eq_top_iff, sgn_eq_bot_iff]
      exact h1
    rw [ite_eq_left h1, ite_eq_left h1', Finset.image_singleton]
  · have h1' : ¬ (sgn a = 0 ∧ (sgn b = ⊤ ∨ sgn b = ⊥)) := by
      rw [sgn_eq_zero_iff, sgn_eq_top_iff, sgn_eq_bot_iff]
      exact h1
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : b = 0 ∧ (a = ⊤ ∨ a = ⊥)
    · have h2' : sgn b = 0 ∧ (sgn a = ⊤ ∨ sgn a = ⊥) := by
        rw [sgn_eq_zero_iff, sgn_eq_top_iff, sgn_eq_bot_iff]
        exact h2
      rw [ite_eq_left h2, ite_eq_left h2', Finset.image_singleton]
    · have h2' : ¬ (sgn b = 0 ∧ (sgn a = ⊤ ∨ sgn a = ⊥)) := by
        rw [sgn_eq_zero_iff, sgn_eq_top_iff, sgn_eq_bot_iff]
        exact h2
      rw [ite_eq_right h2, ite_eq_right h2', Finset.image_empty]

/-! ### The sign of an interval number -/

/-- The **sign** of an interval number: the interval number of the signs of its endpoints, one of
the `15` interval numbers with endpoints in `{-∞, -1, 0, 1, ∞}` (paper Proposition 5.13). -/
def sgnI (I : IntervalNumber) : IntervalNumber := ⟨sgn I.lo, sgn I.hi, sgn_mono I.lo_le_hi⟩

@[simp] theorem sgnI_lo (I : IntervalNumber) : (sgnI I).lo = sgn I.lo := rfl

@[simp] theorem sgnI_hi (I : IntervalNumber) : (sgnI I).hi = sgn I.hi := rfl

/-- The signs of the candidates of `I · J` are the candidates of `σ(I) · σ(J)`. -/
theorem image_sgn_cand (I J : IntervalNumber) :
    (cand I J).image sgn = cand (sgnI I) (sgnI J) := by
  simp only [cand, Finset.image_union, image_sgn_V, sgnI_lo, sgnI_hi]

/-- **Proposition 5.13 (the sign is a homomorphism)**: `σ(I · J) = σ(I) · σ(J)`. -/
theorem sgnI_mul (I J : IntervalNumber) : sgnI (I * J) = sgnI I * sgnI J := by
  refine IntervalNumber.ext ?_ ?_
  · show sgn ((cand I J).inf id) = (cand (sgnI I) (sgnI J)).inf id
    rw [← image_sgn_cand, Finset.inf_image,
      Finset.apply_inf_eq_inf_comp_of_linearOrder sgn sgn_mono sgn_top]
    rfl
  · show sgn ((cand I J).sup id) = (cand (sgnI I) (sgnI J)).sup id
    rw [← image_sgn_cand, Finset.sup_image,
      Finset.apply_sup_eq_sup_comp_of_linearOrder sgn sgn_mono sgn_bot]
    rfl

/-! ### The endpoints of a product of three interval numbers -/

/-- The endpoints of a product are candidates: the hull of a finite set attains its bounds. -/
theorem mul_lo_mem_cand (I J : IntervalNumber) : (I * J).lo ∈ cand I J := by
  obtain ⟨c, hc, h⟩ := Finset.exists_mem_eq_inf (cand I J) (cand_nonempty I J) id
  rw [mul_lo, h]
  exact hc

theorem mul_hi_mem_cand (I J : IntervalNumber) : (I * J).hi ∈ cand I J := by
  obtain ⟨c, hc, h⟩ := Finset.exists_mem_eq_sup (cand I J) (cand_nonempty I J) id
  rw [mul_hi, h]
  exact hc

/-- Each candidate of a product is infinite or a product of two endpoints: the rules add only
infinite values. -/
theorem mem_cand_cases {I J : IntervalNumber} {c : EReal} (hc : c ∈ cand I J) :
    c = ⊥ ∨ c = ⊤ ∨ c ∈ prodSet {I.lo, I.hi} {J.lo, J.hi} := by
  have key : ∀ p q : EReal, (p = I.lo ∨ p = I.hi) → (q = J.lo ∨ q = J.hi) → c ∈ V p q →
      c = ⊥ ∨ c = ⊤ ∨ c ∈ prodSet {I.lo, I.hi} {J.lo, J.hi} := by
    intro p q hp hq hv
    rcases mem_V_iff.mp hv with h | ⟨_, h, hb⟩ | ⟨_, h, ha⟩
    · exact Or.inr (Or.inr (mem_prodSet.mpr ⟨p, by simpa using hp, q, by simpa using hq, h⟩))
    · rcases hb with hb | hb
      · exact Or.inr (Or.inl (h.trans hb))
      · exact Or.inl (h.trans hb)
    · rcases ha with ha | ha
      · exact Or.inr (Or.inl (h.trans ha))
      · exact Or.inl (h.trans ha)
  simp only [cand, Finset.mem_union] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact key _ _ (Or.inl rfl) (Or.inl rfl) hc
  · exact key _ _ (Or.inl rfl) (Or.inr rfl) hc
  · exact key _ _ (Or.inr rfl) (Or.inl rfl) hc
  · exact key _ _ (Or.inr rfl) (Or.inr rfl) hc

/-- Each candidate of `(A · B) · C` is `-∞`, `0`, `∞` or a triple product of endpoints: a product
with an infinite factor is `-∞`, `0` or `∞`. -/
theorem mem_cand_mul_cases {A B C : IntervalNumber} {c : EReal} (hc : c ∈ cand (A * B) C) :
    c = ⊥ ∨ c = 0 ∨ c = ⊤ ∨
      c ∈ prodSet (prodSet {A.lo, A.hi} {B.lo, B.hi}) {C.lo, C.hi} := by
  rcases mem_cand_cases hc with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨a, ha, k, hk, rfl⟩ := mem_prodSet.mp h
    have ha' : a ∈ cand A B := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact mul_lo_mem_cand A B
      · rw [Finset.mem_singleton.mp ha]
        exact mul_hi_mem_cand A B
    rcases mem_cand_cases ha' with h | h | h
    · rw [h]
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · exact Or.inr (Or.inr (Or.inl (EReal.bot_mul_of_neg hk0)))
      · rw [hk0]
        exact Or.inr (Or.inl (mul_zero _))
      · exact Or.inl (EReal.bot_mul_of_pos hk0)
    · rw [h]
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · exact Or.inl (EReal.top_mul_of_neg hk0)
      · rw [hk0]
        exact Or.inr (Or.inl (mul_zero _))
      · exact Or.inr (Or.inr (Or.inl (EReal.top_mul_of_pos hk0)))
    · exact Or.inr (Or.inr (Or.inr (mem_prodSet.mpr ⟨a, h, k, hk, rfl⟩)))

/-- Every triple product of endpoints lies in `(A · B) · C`: the product of two endpoints is a
point of `A · B`, and the product is the hull of the full image of the value map (the corner lemma
of Proposition 5.3). -/
theorem triple_mem_mul_mul {A B C : IntervalNumber} {t : EReal}
    (ht : t ∈ prodSet (prodSet {A.lo, A.hi} {B.lo, B.hi}) {C.lo, C.hi}) :
    ((A * B) * C).lo ≤ t ∧ t ≤ ((A * B) * C).hi := by
  obtain ⟨a, ha, k, hk, rfl⟩ := mem_prodSet.mp ht
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prodSet.mp ha
  have hxy : x * y ∈ cand A B :=
    mem_cand_of_mem_V (by simpa using hx) (by simpa using hy) (mul_mem_V x y)
  have hmem : x * y ∈ (A * B).toSet :=
    Set.mem_Icc.mpr ⟨Finset.inf_le hxy, Finset.le_sup (f := id) hxy⟩
  have hkmem : k ∈ C.toSet := by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact lo_mem_toSet C
    · rw [Finset.mem_singleton.mp hk]
      exact hi_mem_toSet C
  obtain ⟨⟨c, hc, hcv⟩, c', hc', hvc'⟩ :=
    brackets_mul (A * B) C hmem hkmem (mul_mem_V (x * y) k)
  exact ⟨le_trans (Finset.inf_le hc) hcv, le_trans hvc' (Finset.le_sup (f := id) hc')⟩

/-- The triple products of `(Q · K) · P` are those of `(P · Q) · K`: the product of `EReal` is
commutative and associative. -/
theorem tripleSet_rotate (P Q K : IntervalNumber) :
    prodSet (prodSet {Q.lo, Q.hi} {K.lo, K.hi}) {P.lo, P.hi} =
      prodSet (prodSet {P.lo, P.hi} {Q.lo, Q.hi}) {K.lo, K.hi} := by
  rw [prodSet_comm (prodSet {Q.lo, Q.hi} {K.lo, K.hi}) {P.lo, P.hi}, ← prodSet_assoc]

/-- Two lower bounds of a set `T`, each of which is `-∞`, `0`, `∞` or an element of `T`, are
equal as soon as their signs are. -/
theorem eq_of_sgn_eq_of_le {l r : EReal} {T : Finset EReal}
    (hl : l = ⊥ ∨ l = 0 ∨ l = ⊤ ∨ l ∈ T) (hr : r = ⊥ ∨ r = 0 ∨ r = ⊤ ∨ r ∈ T)
    (hlT : ∀ t ∈ T, l ≤ t) (hrT : ∀ t ∈ T, r ≤ t) (h : sgn l = sgn r) : l = r := by
  rcases hl with hl | hl | hl | hl
  · rw [hl] at h ⊢
    exact (sgn_eq_bot_iff.mp (by rw [← h, sgn_bot])).symm
  · rw [hl] at h ⊢
    exact (sgn_eq_zero_iff.mp (by rw [← h, sgn_zero])).symm
  · rw [hl] at h ⊢
    exact (sgn_eq_top_iff.mp (by rw [← h, sgn_top])).symm
  · rcases hr with hr | hr | hr | hr
    · rw [hr] at h ⊢
      exact sgn_eq_bot_iff.mp (by rw [h, sgn_bot])
    · rw [hr] at h ⊢
      exact sgn_eq_zero_iff.mp (by rw [h, sgn_zero])
    · rw [hr] at h ⊢
      exact sgn_eq_top_iff.mp (by rw [h, sgn_top])
    · exact le_antisymm (hlT r hr) (hrT l hl)

/-- Two upper bounds of a set `T`, each of which is `-∞`, `0`, `∞` or an element of `T`, are
equal as soon as their signs are. -/
theorem eq_of_sgn_eq_of_ge {l r : EReal} {T : Finset EReal}
    (hl : l = ⊥ ∨ l = 0 ∨ l = ⊤ ∨ l ∈ T) (hr : r = ⊥ ∨ r = 0 ∨ r = ⊤ ∨ r ∈ T)
    (hlT : ∀ t ∈ T, t ≤ l) (hrT : ∀ t ∈ T, t ≤ r) (h : sgn l = sgn r) : l = r := by
  rcases hl with hl | hl | hl | hl
  · rw [hl] at h ⊢
    exact (sgn_eq_bot_iff.mp (by rw [← h, sgn_bot])).symm
  · rw [hl] at h ⊢
    exact (sgn_eq_zero_iff.mp (by rw [← h, sgn_zero])).symm
  · rw [hl] at h ⊢
    exact (sgn_eq_top_iff.mp (by rw [← h, sgn_top])).symm
  · rcases hr with hr | hr | hr | hr
    · rw [hr] at h ⊢
      exact sgn_eq_bot_iff.mp (by rw [h, sgn_bot])
    · rw [hr] at h ⊢
      exact sgn_eq_zero_iff.mp (by rw [h, sgn_zero])
    · rw [hr] at h ⊢
      exact sgn_eq_top_iff.mp (by rw [h, sgn_top])
    · exact le_antisymm (hrT l hl) (hlT r hr)

/-! ### Proposition 5.13 -/

/-- **Proposition 5.13 (associativity is decided by signs)**: a triple of interval numbers is
associative exactly when the triple of its signs is. The signs are interval numbers with
endpoints in `{-∞, -1, 0, 1, ∞}`, so the question is one about `15³ = 3375` triples. -/
theorem mul_assoc_iff_sgnI (P Q K : IntervalNumber) :
    (P * Q) * K = P * (Q * K) ↔
      (sgnI P * sgnI Q) * sgnI K = sgnI P * (sgnI Q * sgnI K) := by
  have hL : sgnI P * sgnI Q * sgnI K = sgnI (P * Q * K) := by rw [sgnI_mul, sgnI_mul]
  have hR : sgnI P * (sgnI Q * sgnI K) = sgnI (P * (Q * K)) := by rw [sgnI_mul, sgnI_mul]
  rw [hL, hR]
  constructor
  · intro h
    rw [h]
  · intro h
    have hlo : sgn (P * Q * K).lo = sgn (P * (Q * K)).lo := congrArg lo h
    have hhi : sgn (P * Q * K).hi = sgn (P * (Q * K)).hi := congrArg hi h
    have hcomm : P * (Q * K) = Q * K * P := mul_comm P (Q * K)
    have hRlo : (P * (Q * K)).lo = ⊥ ∨ (P * (Q * K)).lo = 0 ∨ (P * (Q * K)).lo = ⊤ ∨
        (P * (Q * K)).lo ∈ prodSet (prodSet {P.lo, P.hi} {Q.lo, Q.hi}) {K.lo, K.hi} := by
      rw [hcomm, ← tripleSet_rotate P Q K]
      exact mem_cand_mul_cases (mul_lo_mem_cand (Q * K) P)
    have hRhi : (P * (Q * K)).hi = ⊥ ∨ (P * (Q * K)).hi = 0 ∨ (P * (Q * K)).hi = ⊤ ∨
        (P * (Q * K)).hi ∈ prodSet (prodSet {P.lo, P.hi} {Q.lo, Q.hi}) {K.lo, K.hi} := by
      rw [hcomm, ← tripleSet_rotate P Q K]
      exact mem_cand_mul_cases (mul_hi_mem_cand (Q * K) P)
    have hRT : ∀ t ∈ prodSet (prodSet {P.lo, P.hi} {Q.lo, Q.hi}) {K.lo, K.hi},
        (P * (Q * K)).lo ≤ t ∧ t ≤ (P * (Q * K)).hi := by
      intro t ht
      rw [hcomm]
      exact triple_mem_mul_mul (by rw [tripleSet_rotate P Q K]; exact ht)
    refine IntervalNumber.ext ?_ ?_
    · exact eq_of_sgn_eq_of_le (mem_cand_mul_cases (mul_lo_mem_cand (P * Q) K)) hRlo
        (fun t ht => (triple_mem_mul_mul ht).1) (fun t ht => (hRT t ht).1) hlo
    · exact eq_of_sgn_eq_of_ge (mem_cand_mul_cases (mul_hi_mem_cand (P * Q) K)) hRhi
        (fun t ht => (triple_mem_mul_mul ht).2) (fun t ht => (hRT t ht).2) hhi

/-- **Proposition 5.13**, as a statement about two triples: whether a triple of interval numbers
is associative depends only on the signs of its factors. So a family of interval numbers is
associative exactly when the set of its signs is. -/
theorem mul_assoc_iff_of_sgnI_eq {P Q K P' Q' K' : IntervalNumber}
    (hP : sgnI P = sgnI P') (hQ : sgnI Q = sgnI Q') (hK : sgnI K = sgnI K') :
    (P * Q) * K = P * (Q * K) ↔ (P' * Q') * K' = P' * (Q' * K') := by
  rw [mul_assoc_iff_sgnI P Q K, mul_assoc_iff_sgnI P' Q' K', hP, hQ, hK]

/-! ### The interval numbers no endpoint of which is `0` -/

/-- No endpoint of the interval number is `0`. The interval numbers that do not contain `0` are of
this kind (`endpointsNeZero_of_notMem_zero`), and so is `I[-1, 1]`, which contains `0`. -/
def EndpointsNeZero (I : IntervalNumber) : Prop := I.lo ≠ 0 ∧ I.hi ≠ 0

theorem endpointsNeZero_of_notMem_zero {I : IntervalNumber} (h : (0 : EReal) ∉ I.toSet) :
    EndpointsNeZero I :=
  ⟨lo_ne_zero_of_notMem_zero h, hi_ne_zero_of_notMem_zero h⟩

/-- If no endpoint of the two factors is `0`, no corner is an indeterminate pair. -/
theorem cornersDefined_of_endpointsNeZero {I J : IntervalNumber} (hI : EndpointsNeZero I)
    (hJ : EndpointsNeZero J) : CornersDefined I J := by
  intro i hi j hj
  have hi' : i = I.lo ∨ i = I.hi := by simpa using hi
  have hj' : j = J.lo ∨ j = J.hi := by simpa using hj
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact MulDefined_of_ne_zero hI.1 hJ.1
  · exact MulDefined_of_ne_zero hI.1 hJ.2
  · exact MulDefined_of_ne_zero hI.2 hJ.1
  · exact MulDefined_of_ne_zero hI.2 hJ.2

/-- The interval numbers no endpoint of which is `0` are closed under multiplication: an endpoint
of a product is infinite or a product of two endpoints. -/
theorem endpointsNeZero_mul {I J : IntervalNumber} (hI : EndpointsNeZero I)
    (hJ : EndpointsNeZero J) : EndpointsNeZero (I * J) := by
  have key : ∀ c ∈ cand I J, c ≠ 0 := by
    intro c hc
    rcases mem_cand_cases hc with h | h | h
    · rw [h]
      exact EReal.bot_ne_zero
    · rw [h]
      exact EReal.top_ne_zero
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prodSet.mp h
      have ha' : a ≠ 0 := by
        rcases Finset.mem_insert.mp ha with h | h
        · rw [h]
          exact hI.1
        · rw [Finset.mem_singleton.mp h]
          exact hI.2
      have hb' : b ≠ 0 := by
        rcases Finset.mem_insert.mp hb with h | h
        · rw [h]
          exact hJ.1
        · rw [Finset.mem_singleton.mp h]
          exact hJ.2
      exact _root_.mul_ne_zero ha' hb'
  exact ⟨key _ (mul_lo_mem_cand I J), key _ (mul_hi_mem_cand I J)⟩

/-- **Associativity when no endpoint is `0`** (paper §5.4, after Proposition 5.13):
multiplication of interval numbers is associative on triples in which no endpoint of a factor is
`0`, because no corner of a product that occurs is an indeterminate pair. This family contains
the interval numbers that do not contain `0` (Proposition 5.11). By the enumeration of the
paper, which is not a theorem of this library, its signs are one of the maximal associative sets
of signs. -/
theorem mul_assoc_of_endpointsNeZero {P Q K : IntervalNumber} (hP : EndpointsNeZero P)
    (hQ : EndpointsNeZero Q) (hK : EndpointsNeZero K) : (P * Q) * K = P * (Q * K) :=
  mul_assoc_of_cornersDefined (cornersDefined_of_endpointsNeZero hP hQ)
    (cornersDefined_of_endpointsNeZero hQ hK)
    (cornersDefined_of_endpointsNeZero (endpointsNeZero_mul hP hQ) hK)
    (cornersDefined_of_endpointsNeZero (endpointsNeZero_mul hQ hK) hP)

/-- The interval numbers no endpoint of which is `0`. -/
def WithoutZeroEndpoint : Type := {I : IntervalNumber // EndpointsNeZero I}

instance : Mul WithoutZeroEndpoint := ⟨fun I J => ⟨I.1 * J.1, endpointsNeZero_mul I.2 J.2⟩⟩

instance : One WithoutZeroEndpoint :=
  ⟨⟨point 1, endpointsNeZero_of_notMem_zero zero_notMem_point_one⟩⟩

/-- The interval numbers no endpoint of which is `0` form a commutative monoid, which contains
that of the interval numbers not containing `0` (paper §5.4, after Proposition 5.13). -/
instance : CommMonoid WithoutZeroEndpoint where
  mul_assoc I J K := Subtype.ext (mul_assoc_of_endpointsNeZero I.2 J.2 K.2)
  mul_one I := Subtype.ext (mul_one I.1)
  one_mul I := Subtype.ext (one_mul I.1)
  mul_comm I J := Subtype.ext (mul_comm I.1 J.1)

end IntervalNumber

end
