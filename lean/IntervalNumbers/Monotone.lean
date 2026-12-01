module

public import IntervalNumbers.Abs
public import IntervalNumbers.Order
public import Mathlib.Algebra.Order.GroupWithZero.Defs

@[expose] public section

/-!
# Inclusion monotonicity (paper §5.1, Proposition 5.3)

The proof of Proposition 5.3 in the paper rests on its corner lemma: every value of a value map on
`I × J` lies between two values at corners that belong to the candidate set. Hence the endpoint
candidate set of an operation has the same infimum and supremum as the full image set of its value
map, and the operation is the hull of either. This file proves the lemma for multiplication,
addition and subtraction, and derives the proposition from it. (An earlier version of the paper
used this fact without stating it.)

## Main declarations

* `IntervalNumber.exists_corner_of_mem_V`: every value of `𝒱` on `I × J` lies between two values
  of `𝒱` at the endpoints (the corner lemma, for multiplication);
* `IntervalNumber.brackets_add`, `IntervalNumber.brackets_sub`: the corner lemma for addition and
  subtraction;
* `IntervalNumber.sInf_sSup_imageMul`: the candidate set and the full image have the same
  infimum and supremum;
* `IntervalNumber.mul_mono`, `IntervalNumber.add_mono`, `IntervalNumber.sub_mono`,
  `IntervalNumber.pow_mono`, `IntervalNumber.abs_mono`: Proposition 5.3;
* `IntervalNumber.mem_V_neg_left`: the value map is antisymmetric in its first argument away from
  the pairs `(0, ±∞)`, a lemma for Proposition 5.12.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-! ### A generic monotonicity principle -/

/-- If the candidate set lies in the full image and brackets every image value, both have the same
infimum and supremum. -/
theorem sInf_sSup_imageWith (W : EReal → EReal → Finset EReal)
    (C : IntervalNumber → IntervalNumber → Finset EReal) (I J : IntervalNumber)
    (hcand : ∀ c : EReal, c ∈ C I J → c ∈ imageWith W I J)
    (hbr : ∀ {x y v : EReal}, x ∈ I.toSet → y ∈ J.toSet → v ∈ W x y →
      (∃ c ∈ C I J, c ≤ v) ∧ ∃ c ∈ C I J, v ≤ c) :
    sInf (imageWith W I J) = (C I J).inf id ∧ sSup (imageWith W I J) = (C I J).sup id :=
  sInf_eq_sInf_of_brackets (fun c hc => hcand c hc)
    (fun v hv => by
      obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp hv
      obtain ⟨y, hy, hv⟩ := Set.mem_iUnion₂.mp hv
      exact (hbr hx hy (Finset.mem_coe.mp hv)).1)
    (fun v hv => by
      obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp hv
      obtain ⟨y, hy, hv⟩ := Set.mem_iUnion₂.mp hv
      exact (hbr hx hy (Finset.mem_coe.mp hv)).2)

/-- An operation given as the hull of a candidate set that brackets its full image is
inclusion-monotone. -/
theorem mono_of_brackets (W : EReal → EReal → Finset EReal)
    (C : IntervalNumber → IntervalNumber → Finset EReal)
    (op : IntervalNumber → IntervalNumber → IntervalNumber)
    (hop : ∀ (I J : IntervalNumber) (h : (C I J).Nonempty), op I J = hull h)
    (hne : ∀ I J : IntervalNumber, (C I J).Nonempty)
    (hcand : ∀ (I J : IntervalNumber) (c : EReal), c ∈ C I J → c ∈ imageWith W I J)
    (hbr : ∀ (I J : IntervalNumber) {x y v : EReal}, x ∈ I.toSet → y ∈ J.toSet → v ∈ W x y →
      (∃ c ∈ C I J, c ≤ v) ∧ ∃ c ∈ C I J, v ≤ c)
    {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J') : op I J ≤ op I' J' := by
  have hsub := imageWith_mono (W := W) hI hJ
  rw [le_iff, hop I J (hne I J), hop I' J' (hne I' J')]
  change (C I' J').inf id ≤ (C I J).inf id ∧ (C I J).sup id ≤ (C I' J').sup id
  rw [← (sInf_sSup_imageWith W C I J (hcand I J) (hbr I J)).1,
    ← (sInf_sSup_imageWith W C I' J' (hcand I' J') (hbr I' J')).1,
    ← (sInf_sSup_imageWith W C I J (hcand I J) (hbr I J)).2,
    ← (sInf_sSup_imageWith W C I' J' (hcand I' J') (hbr I' J')).2]
  exact ⟨sInf_le_sInf hsub, sSup_le_sSup hsub⟩

/-! ### The value map of multiplication -/

/-- A value at an endpoint pair lies in the candidate set of multiplication. -/
theorem mem_cand_of_mem_V {I J : IntervalNumber} {p q c : EReal}
    (hp : p = I.lo ∨ p = I.hi) (hq : q = J.lo ∨ q = J.hi) (hc : c ∈ V p q) : c ∈ cand I J := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [cand, hc]

/-- The product itself is always one of the values of `𝒱`. -/
theorem mul_mem_V (a b : EReal) : a * b ∈ V a b :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem V_comm (a b : EReal) : V a b = V b a := by
  unfold V
  by_cases h1 : a = 0 ∧ (b = ⊤ ∨ b = ⊥) <;> by_cases h2 : b = 0 ∧ (a = ⊤ ∨ a = ⊥) <;>
    simp [h1, h2, mul_comm]

/-- Membership in `𝒱`: the product, or the endpoint that Rule I or Rule II adds. -/
theorem mem_V_iff {a b c : EReal} :
    c ∈ V a b ↔ c = a * b ∨ (a = 0 ∧ c = b ∧ (b = ⊤ ∨ b = ⊥)) ∨
      (b = 0 ∧ c = a ∧ (a = ⊤ ∨ a = ⊥)) := by
  simp only [V, Finset.mem_union, Finset.mem_singleton]
  split_ifs <;> simp_all

/-- The value map is antisymmetric in its first argument, except at the pairs `(0, b)` with an
infinite `b`: such a pair is fixed when the first argument is negated, and its value is not
symmetric. A lemma for **Proposition 5.12** of the paper (`neg_mul_eq` in `Assoc.lean`). -/
theorem mem_V_neg_left {a b : EReal} (h : a ≠ 0 ∨ (b ≠ ⊤ ∧ b ≠ ⊥)) (c : EReal) :
    c ∈ V (-a) b ↔ -c ∈ V a b := by
  rw [mem_V_iff, mem_V_iff]
  have h0 : -c = a * b ↔ c = -(a * b) := by
    constructor
    · intro h'
      calc
        c = -(-c) := (_root_.neg_neg c).symm
        _ = -(a * b) := congrArg Neg.neg h'
    · intro h'
      rw [h']
      exact _root_.neg_neg (a * b)
  have h1 : (-a) * b = -(a * b) := (neg_mul_eq_neg_mul a b).symm
  have h2 : -a = 0 ↔ a = 0 := by simp
  have h3 : -a = ⊤ ↔ a = ⊥ := by simp
  have h4 : -a = ⊥ ↔ a = ⊤ := by simp
  have h5 : c = -a ↔ -c = a := by
    constructor
    · intro h'
      rw [h']
      exact _root_.neg_neg a
    · intro h'
      calc
        c = -(-c) := (_root_.neg_neg c).symm
        _ = -a := congrArg Neg.neg h'
  simp only [h0, h1, h2, h3, h4, h5]
  rcases h with h | h
  · simp [h, or_comm]
  · simp [h.1, h.2, or_comm]

/-- For a nonnegative first factor and an infinite second one, `𝒱` contains the infinite factor. -/
theorem mem_V_of_nonneg {p w : EReal} (hp : 0 ≤ p) (hw : w = ⊤ ∨ w = ⊥) : w ∈ V p w := by
  rw [mem_V_iff]
  by_cases h0 : p = 0
  · exact Or.inr (Or.inl ⟨h0, rfl, hw⟩)
  · have hpos : 0 < p := lt_of_le_of_ne' hp h0
    rcases hw with rfl | rfl
    · exact Or.inl (EReal.mul_top_of_pos hpos).symm
    · exact Or.inl (EReal.mul_bot_of_pos hpos).symm

/-! ### Corner brackets for products -/

/-- The first factor can be moved to an endpoint without increasing the product. -/
theorem exists_lo_first {x y a b : EReal} (hx : a ≤ x) (hx' : x ≤ b) :
    ∃ p, (p = a ∨ p = b) ∧ p * y ≤ x * y := by
  rcases le_total y 0 with hy | hy
  · exact ⟨b, Or.inr rfl, EReal.mul_le_mul_of_nonpos_right hx' hy⟩
  · exact ⟨a, Or.inl rfl, mul_le_mul_of_nonneg_right hx hy⟩

/-- The second factor can be moved to an endpoint without increasing the product. -/
theorem exists_lo_second {p y c d : EReal} (hy : c ≤ y) (hy' : y ≤ d) :
    ∃ q, (q = c ∨ q = d) ∧ p * q ≤ p * y := by
  rcases le_total p 0 with hp | hp
  · refine ⟨d, Or.inr rfl, ?_⟩
    rw [mul_comm p d, mul_comm p y]
    exact EReal.mul_le_mul_of_nonpos_right hy' hp
  · exact ⟨c, Or.inl rfl, mul_le_mul_of_nonneg_left hy hp⟩

/-- The first factor can be moved to an endpoint without decreasing the product. -/
theorem exists_hi_first {x y a b : EReal} (hx : a ≤ x) (hx' : x ≤ b) :
    ∃ p, (p = a ∨ p = b) ∧ x * y ≤ p * y := by
  rcases le_total y 0 with hy | hy
  · exact ⟨a, Or.inl rfl, EReal.mul_le_mul_of_nonpos_right hx hy⟩
  · exact ⟨b, Or.inr rfl, mul_le_mul_of_nonneg_right hx' hy⟩

/-- The second factor can be moved to an endpoint without decreasing the product. -/
theorem exists_hi_second {p y c d : EReal} (hy : c ≤ y) (hy' : y ≤ d) :
    ∃ q, (q = c ∨ q = d) ∧ p * y ≤ p * q := by
  rcases le_total p 0 with hp | hp
  · refine ⟨c, Or.inl rfl, ?_⟩
    rw [mul_comm p c, mul_comm p y]
    exact EReal.mul_le_mul_of_nonpos_right hy hp
  · exact ⟨d, Or.inr rfl, mul_le_mul_of_nonneg_left hy' hp⟩

/-- Every product of a point of `I` with a point of `J` lies between two corner products. -/
theorem exists_corner_mul {x y : EReal} {a b c d : EReal} (hx : a ≤ x) (hx' : x ≤ b)
    (hy : c ≤ y) (hy' : y ≤ d) :
    (∃ p q, (p = a ∨ p = b) ∧ (q = c ∨ q = d) ∧ p * q ≤ x * y) ∧
      (∃ p q, (p = a ∨ p = b) ∧ (q = c ∨ q = d) ∧ x * y ≤ p * q) := by
  obtain ⟨p, hp, hpy⟩ := exists_lo_first hx hx'
  obtain ⟨q, hq, hpq⟩ := exists_lo_second hy hy'
  obtain ⟨p', hp', hp'y⟩ := exists_hi_first hx hx'
  obtain ⟨q', hq', hpq'⟩ := exists_hi_second hy hy'
  exact ⟨⟨p, q, hp, hq, hpq.trans hpy⟩, ⟨p', q', hp', hq', hp'y.trans hpq'⟩⟩

/-- **Every value of `𝒱` on `I × J` lies between two values of `𝒱` at the endpoints.** -/
theorem exists_corner_of_mem_V (I J : IntervalNumber) {x y v : EReal}
    (hx : x ∈ I.toSet) (hy : y ∈ J.toSet) (hv : v ∈ V x y) :
    (∃ p q, (p = I.lo ∨ p = I.hi) ∧ (q = J.lo ∨ q = J.hi) ∧ ∃ c ∈ V p q, c ≤ v) ∧
      (∃ p q, (p = I.lo ∨ p = I.hi) ∧ (q = J.lo ∨ q = J.hi) ∧ ∃ c ∈ V p q, v ≤ c) := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
  rcases mem_V_iff.mp hv with h | ⟨rfl, rfl, hyw⟩ | ⟨rfl, rfl, hxw⟩
  · rw [h]
    obtain ⟨⟨p, q, hp, hq, h1⟩, p', q', hp', hq', h1'⟩ :=
      exists_corner_mul hx0 hx1 hy0 hy1
    exact ⟨⟨p, q, hp, hq, _, mul_mem_V p q, h1⟩, ⟨p', q', hp', hq', _, mul_mem_V p' q', h1'⟩⟩
  · -- here `x = 0` and `v = y` with `y` infinite: the rule adds `y` itself
    rcases hyw with rfl | rfl
    · have hJhi : J.hi = ⊤ := top_le_iff.mp hy1
      refine ⟨⟨I.lo, J.hi, Or.inl rfl, Or.inr rfl, _, mul_mem_V _ _, le_top⟩,
        ⟨I.hi, J.hi, Or.inr rfl, Or.inr rfl, _, ?_, le_rfl⟩⟩
      rw [hJhi]
      exact mem_V_of_nonneg hx1 (Or.inl rfl)
    · have hJlo : J.lo = ⊥ := le_bot_iff.mp hy0
      refine ⟨⟨I.hi, J.lo, Or.inr rfl, Or.inl rfl, _, ?_, le_rfl⟩,
        ⟨I.lo, J.hi, Or.inl rfl, Or.inr rfl, _, mul_mem_V _ _, bot_le⟩⟩
      rw [hJlo]
      exact mem_V_of_nonneg hx1 (Or.inr rfl)
  · -- here `y = 0` and `v = x` with `x` infinite
    rcases hxw with rfl | rfl
    · have hIhi : I.hi = ⊤ := top_le_iff.mp hx1
      refine ⟨⟨I.lo, J.lo, Or.inl rfl, Or.inl rfl, _, mul_mem_V _ _, le_top⟩,
        ⟨I.hi, J.hi, Or.inr rfl, Or.inr rfl, _, ?_, le_rfl⟩⟩
      rw [hIhi, V_comm]
      exact mem_V_of_nonneg hy1 (Or.inl rfl)
    · have hIlo : I.lo = ⊥ := le_bot_iff.mp hx0
      refine ⟨⟨I.lo, J.hi, Or.inl rfl, Or.inr rfl, _, ?_, le_rfl⟩,
        ⟨I.hi, J.lo, Or.inr rfl, Or.inl rfl, _, mul_mem_V _ _, bot_le⟩⟩
      rw [hIlo, V_comm]
      exact mem_V_of_nonneg hy1 (Or.inr rfl)

/-- Every value of the full image of `𝒱` lies between two values of the candidate set. -/
theorem brackets_mul (I J : IntervalNumber) {x y v : EReal} (hx : x ∈ I.toSet)
    (hy : y ∈ J.toSet) (hv : v ∈ V x y) :
    (∃ c ∈ cand I J, c ≤ v) ∧ ∃ c ∈ cand I J, v ≤ c := by
  obtain ⟨⟨p, q, hp, hq, c, hc, hcv⟩, p', q', hp', hq', c', hc', hvc'⟩ :=
    exists_corner_of_mem_V I J hx hy hv
  exact ⟨⟨c, mem_cand_of_mem_V hp hq hc, hcv⟩, c', mem_cand_of_mem_V hp' hq' hc', hvc'⟩

theorem cand_subset (I J : IntervalNumber) (c : EReal) (hc : c ∈ cand I J) :
    c ∈ imageWith V I J := by
  simp only [cand, Finset.mem_union] at hc
  repeat' rcases hc with hc | hc
  all_goals first
  | exact mem_imageWith (lo_mem_toSet I) (lo_mem_toSet J) hc
  | exact mem_imageWith (lo_mem_toSet I) (hi_mem_toSet J) hc
  | exact mem_imageWith (hi_mem_toSet I) (lo_mem_toSet J) hc
  | exact mem_imageWith (hi_mem_toSet I) (hi_mem_toSet J) hc

/-- **The endpoint candidate set has the same infimum and supremum as the full image set.**
This is the fact that the proof of Proposition 5.3 in the paper appeals to. -/
theorem sInf_sSup_imageMul (I J : IntervalNumber) :
    sInf (imageWith V I J) = (cand I J).inf id ∧ sSup (imageWith V I J) = (cand I J).sup id :=
  sInf_sSup_imageWith V cand I J (cand_subset I J) (brackets_mul I J)

/-- **Proposition 5.3 (multiplication)**: `I ⊆ I'` and `J ⊆ J'` imply `I · J ⊆ I' · J'`. -/
theorem mul_mono {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J') :
    I * J ≤ I' * J' :=
  mono_of_brackets V cand mul (fun _ _ _ => rfl) cand_nonempty cand_subset brackets_mul hI hJ

/-! ### Addition -/

/-- The sum itself is always one of the values of `𝒱₊`. -/
theorem add_mem_Vadd (a b : EReal) : a + b ∈ Vadd a b :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem top_mem_Vadd_top_bot : ⊤ ∈ Vadd ⊤ ⊥ := by simp [Vadd]

theorem top_mem_Vadd_bot_top : ⊤ ∈ Vadd ⊥ ⊤ := by simp [Vadd]

/-- `∞ + q` is `∞` for every `q`: by addition itself, unless `q = -∞`, where the value map says
so. -/
theorem top_mem_Vadd_top (q : EReal) : ⊤ ∈ Vadd ⊤ q := by
  rcases eq_or_ne q ⊥ with rfl | h
  · exact top_mem_Vadd_top_bot
  · exact Finset.mem_union_left _ (by
      rw [EReal.top_add_of_ne_bot h]
      exact Finset.mem_singleton_self _)

/-- `p + ∞` is `∞` for every `p`: by addition itself, unless `p = -∞`, where the value map says
so. -/
theorem top_mem_Vadd_of_top_right (p : EReal) : ⊤ ∈ Vadd p ⊤ := by
  rcases eq_or_ne p ⊥ with rfl | h
  · exact top_mem_Vadd_bot_top
  · exact Finset.mem_union_left _ (by
      rw [EReal.add_top_of_ne_bot h]
      exact Finset.mem_singleton_self _)

/-- Membership in `𝒱₊`: the sum, or `∞` at the indeterminate pair. -/
theorem mem_Vadd_iff {a b c : EReal} :
    c ∈ Vadd a b ↔ c = a + b ∨ (((a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤)) ∧ c = ⊤) := by
  simp only [Vadd, Finset.mem_union, Finset.mem_singleton]
  split_ifs <;> simp_all

theorem mem_candAdd_lo {I J : IntervalNumber} {c : EReal} (hc : c ∈ Vadd I.lo J.lo) :
    c ∈ candAdd I J := by simp [candAdd, hc]

theorem mem_candAdd_hi {I J : IntervalNumber} {c : EReal} (hc : c ∈ Vadd I.hi J.hi) :
    c ∈ candAdd I J := by simp [candAdd, hc]

/-- **The corner lemma for addition** (proof of paper Proposition 5.3): every value of the full
image of `𝒱₊` lies between two values of the candidate set. For the value `∞` that the value map
adds at an indeterminate pair, the corner is `(x₁, y₁)`: it is an indeterminate pair itself, or its
sum is `∞`. -/
theorem brackets_add (I J : IntervalNumber) {x y v : EReal} (hx : x ∈ I.toSet)
    (hy : y ∈ J.toSet) (hv : v ∈ Vadd x y) :
    (∃ c ∈ candAdd I J, c ≤ v) ∧ ∃ c ∈ candAdd I J, v ≤ c := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
  rcases mem_Vadd_iff.mp hv with h | ⟨hind, hv⟩
  · rw [h]
    exact ⟨⟨_, mem_candAdd_lo (add_mem_Vadd I.lo J.lo), add_le_add hx0 hy0⟩,
      _, mem_candAdd_hi (add_mem_Vadd I.hi J.hi), add_le_add hx1 hy1⟩
  · rw [hv]
    rcases hind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- here `x = ∞` and `y = -∞`
      have h1 : I.hi = ⊤ := top_le_iff.mp hx1
      refine ⟨⟨_, mem_candAdd_lo (add_mem_Vadd I.lo J.lo), le_top⟩,
        ⟨_, mem_candAdd_hi ?_, le_rfl⟩⟩
      rw [h1]
      exact top_mem_Vadd_top J.hi
    · -- here `x = -∞` and `y = ∞`
      have h2 : J.hi = ⊤ := top_le_iff.mp hy1
      refine ⟨⟨_, mem_candAdd_hi (add_mem_Vadd I.hi J.hi), le_top⟩,
        ⟨_, mem_candAdd_hi ?_, le_rfl⟩⟩
      rw [h2]
      exact top_mem_Vadd_of_top_right I.hi

theorem candAdd_subset (I J : IntervalNumber) (c : EReal) (hc : c ∈ candAdd I J) :
    c ∈ imageWith Vadd I J := by
  simp only [candAdd, Finset.mem_union] at hc
  rcases hc with h | h
  · exact mem_imageWith (lo_mem_toSet I) (lo_mem_toSet J) h
  · exact mem_imageWith (hi_mem_toSet I) (hi_mem_toSet J) h

/-- **Proposition 5.3 (addition)**: `I ⊆ I'` and `J ⊆ J'` imply `I + J ⊆ I' + J'`. -/
theorem add_mono {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J') :
    I + J ≤ I' + J' :=
  mono_of_brackets Vadd candAdd add (fun _ _ _ => rfl) candAdd_nonempty candAdd_subset
    brackets_add hI hJ

/-! ### Subtraction -/

/-- The difference itself is always one of the values of `𝒱₋`. -/
theorem sub_mem_Vsub (a b : EReal) : a - b ∈ Vsub a b :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem top_mem_Vsub_top_top : ⊤ ∈ Vsub ⊤ ⊤ := by simp [Vsub]

theorem top_mem_Vsub_bot_bot : ⊤ ∈ Vsub ⊥ ⊥ := by simp [Vsub]

/-- `∞ - q` is `∞` for every `q`: by the value map when `q = ∞`, by subtraction otherwise. -/
theorem top_mem_Vsub_top (q : EReal) : ⊤ ∈ Vsub ⊤ q := by
  rcases eq_or_ne q ⊤ with rfl | h
  · exact top_mem_Vsub_top_top
  · exact Finset.mem_union_left _ (by simp [EReal.top_sub h])

/-- `p - (-∞)` is `∞` for every `p`: by the value map when `p = -∞`, by subtraction otherwise. -/
theorem top_mem_Vsub_of_bot_right (p : EReal) : ⊤ ∈ Vsub p ⊥ := by
  rcases eq_or_ne p ⊥ with rfl | h
  · exact top_mem_Vsub_bot_bot
  · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr ?_)
    show ⊤ = p - ⊥
    cases p with
    | top => rfl
    | coe p => exact (EReal.coe_sub_bot p).symm
    | bot => exact absurd rfl h

/-- Membership in `𝒱₋`: the difference, or `∞` at the indeterminate pairs. -/
theorem mem_Vsub_iff {a b c : EReal} :
    c ∈ Vsub a b ↔ c = a - b ∨ (a = b ∧ (a = ⊤ ∨ a = ⊥) ∧ c = ⊤) := by
  constructor
  · intro h
    simp only [Vsub, Finset.mem_union, Finset.mem_singleton] at h
    split_ifs at h with hcond
    all_goals simp only [Finset.mem_singleton, Finset.notMem_empty] at h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hcond.1, hcond.2, h⟩
    · rcases h with h | h
      · exact Or.inl h
      · exact h.elim
  · rintro (rfl | ⟨rfl, hcond, rfl⟩)
    · exact sub_mem_Vsub _ _
    · simp [Vsub, hcond]

theorem mem_candSub_lo_hi {I J : IntervalNumber} {c : EReal} (hc : c ∈ Vsub I.lo J.hi) :
    c ∈ candSub I J := by simp [candSub, hc]

theorem mem_candSub_hi_lo {I J : IntervalNumber} {c : EReal} (hc : c ∈ Vsub I.hi J.lo) :
    c ∈ candSub I J := by simp [candSub, hc]

/-- **The corner lemma for subtraction** (proof of paper Proposition 5.3): every value of the full
image of `𝒱₋` lies between two values of the candidate set. For the value `∞` that the value map
adds at an indeterminate pair, the corner is `(x₁, y₀)`: it is an indeterminate pair itself, or its
difference is `∞`. -/
theorem brackets_sub (I J : IntervalNumber) {x y v : EReal} (hx : x ∈ I.toSet)
    (hy : y ∈ J.toSet) (hv : v ∈ Vsub x y) :
    (∃ c ∈ candSub I J, c ≤ v) ∧ ∃ c ∈ candSub I J, v ≤ c := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
  rcases mem_Vsub_iff.mp hv with h | ⟨heq, hinf, hv⟩
  · rw [h]
    exact ⟨⟨_, mem_candSub_lo_hi (sub_mem_Vsub I.lo J.hi), EReal.sub_le_sub hx0 hy1⟩,
      _, mem_candSub_hi_lo (sub_mem_Vsub I.hi J.lo), EReal.sub_le_sub hx1 hy0⟩
  · rw [hv]
    subst heq
    rcases hinf with rfl | rfl
    · -- here `x = y = ∞`
      have h1 : I.hi = ⊤ := top_le_iff.mp hx1
      refine ⟨⟨_, mem_candSub_lo_hi (sub_mem_Vsub I.lo J.hi), le_top⟩,
        ⟨_, mem_candSub_hi_lo ?_, le_rfl⟩⟩
      rw [h1]
      exact top_mem_Vsub_top J.lo
    · -- here `x = y = -∞`
      have h2 : J.lo = ⊥ := le_bot_iff.mp hy0
      refine ⟨⟨_, mem_candSub_hi_lo (sub_mem_Vsub I.hi J.lo), le_top⟩,
        ⟨_, mem_candSub_hi_lo ?_, le_rfl⟩⟩
      rw [h2]
      exact top_mem_Vsub_of_bot_right I.hi

theorem candSub_subset (I J : IntervalNumber) (c : EReal) (hc : c ∈ candSub I J) :
    c ∈ imageWith Vsub I J := by
  simp only [candSub, Finset.mem_union] at hc
  rcases hc with h | h
  · exact mem_imageWith (lo_mem_toSet I) (hi_mem_toSet J) h
  · exact mem_imageWith (hi_mem_toSet I) (lo_mem_toSet J) h

/-- **Proposition 5.3 (subtraction)**: `I ⊆ I'` and `J ⊆ J'` imply `I - J ⊆ I' - J'`. -/
theorem sub_mono {I I' J J' : IntervalNumber} (hI : I ≤ I') (hJ : J ≤ J') :
    I - J ≤ I' - J' :=
  mono_of_brackets Vsub candSub sub (fun _ _ _ => rfl) candSub_nonempty candSub_subset
    brackets_sub hI hJ

/-! ### Exponentiation and absolute value -/

/-- **Proposition 5.3 (exponentiation)**: on its admissible domain, `I ^ E` is monotone in both
arguments. -/
theorem pow_mono {I I' E E' R R' : IntervalNumber} (hI : I ≤ I') (hE : E ≤ E')
    (hR : pow I E = some R) (hR' : pow I' E' = some R') : R ≤ R' := by
  have ha : Admissible I E := Classical.byContradiction fun hn => by
    rw [← pow_eq_none_iff I E, hR] at hn
    simp at hn
  have ha' : Admissible I' E' := Classical.byContradiction fun hn => by
    rw [← pow_eq_none_iff I' E', hR'] at hn
    simp at hn
  rw [pow_of_admissible ha] at hR
  rw [pow_of_admissible ha'] at hR'
  exact hullSet_le_hullSet (imageWith_mono (W := Vhat) hI hE) hR hR'

/-- **Proposition 5.3 (absolute value)**: `I ⊆ J` implies `|I| ⊆ |J|`. -/
theorem abs_mono {I J : IntervalNumber} (h : I ≤ J) : abs I ≤ abs J := by
  obtain ⟨h0, h1⟩ := le_iff.mp h
  by_cases hJ : 0 ≤ J.lo
  · -- `J`, and hence `I`, is nonnegative
    rw [abs, ite_eq_left (hJ.trans h0), abs, ite_eq_left hJ]
    exact h
  by_cases hJ' : J.hi ≤ 0
  · -- `J`, and hence `I`, is nonpositive
    by_cases hI0 : 0 ≤ I.lo
    · -- here `I = I[0, 0]`
      have hJhi : J.hi = 0 := le_antisymm hJ' ((hI0.trans I.lo_le_hi).trans h1)
      have hz : -(J.hi : EReal) = 0 := by rw [hJhi, neg_zero]
      have e : J.hi ≤ -(J.hi : EReal) := by rw [hJhi, neg_zero]
      rw [abs, ite_eq_left hI0, abs, ite_eq_right hJ, ite_eq_left hJ', le_iff]
      simp only [ofPair_lo, ofPair_hi]
      refine ⟨(min_le_left _ _).trans ?_, h1.trans ?_⟩
      · rw [hz]
        exact hI0
      · exact e.trans (le_max_left _ _)
    · have hI' : I.hi ≤ 0 := h1.trans hJ'
      rw [abs, ite_eq_right hI0, ite_eq_left hI', abs, ite_eq_right hJ, ite_eq_left hJ', le_iff]
      simp only [ofPair_lo, ofPair_hi]
      rw [min_eq_left (EReal.neg_le_neg_iff.mpr J.lo_le_hi),
        max_eq_right (EReal.neg_le_neg_iff.mpr I.lo_le_hi),
        min_eq_left (EReal.neg_le_neg_iff.mpr I.lo_le_hi),
        max_eq_right (EReal.neg_le_neg_iff.mpr J.lo_le_hi), EReal.neg_le_neg_iff,
        EReal.neg_le_neg_iff]
      exact ⟨h1, h0⟩
  · -- `J` contains zero in its interior
    have hJhi : 0 < J.hi := lt_of_not_ge hJ'
    have hmJ : (0 : EReal) ≤ max (-J.lo) J.hi := hJhi.le.trans (le_max_right _ _)
    by_cases hI0 : 0 ≤ I.lo
    · rw [abs, ite_eq_left hI0, abs, ite_eq_right hJ, ite_eq_right hJ']
      rw [le_iff]
      simp only [ofPair_lo, ofPair_hi, min_eq_left hmJ]
      exact ⟨hI0, h1.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    by_cases hIhi : I.hi ≤ 0
    · rw [abs, ite_eq_right hI0, ite_eq_left hIhi, abs, ite_eq_right hJ, ite_eq_right hJ']
      rw [le_iff]
      simp only [ofPair_lo, ofPair_hi, min_eq_left hmJ]
      rw [min_eq_left (EReal.neg_le_neg_iff.mpr I.lo_le_hi),
        max_eq_right (EReal.neg_le_neg_iff.mpr I.lo_le_hi)]
      exact ⟨EReal.neg_nonneg.mpr hIhi,
        (EReal.neg_le_neg_iff.mpr h0).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hmI : (0 : EReal) ≤ max (-I.lo) I.hi :=
        (EReal.neg_nonneg.mpr (not_le.mp hI0).le).trans (le_max_left _ _)
      rw [abs, ite_eq_right hI0, ite_eq_right hIhi, abs, ite_eq_right hJ, ite_eq_right hJ']
      rw [le_iff]
      simp only [ofPair_lo, ofPair_hi, min_eq_left hmJ, min_eq_left hmI]
      exact ⟨le_rfl, max_le_max (le_refl _) (max_le_max (EReal.neg_le_neg_iff.mpr h0) h1)⟩

end IntervalNumber

end
