module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Insert

@[expose] public section

/-!
# Interval numbers (paper §3)

An *interval number* is a closed interval `[x₀, x₁]` of the extended real line `EReal`, given by
its endpoints with `x₀ ≤ x₁` (paper Def. 3.1). This file defines interval numbers, the point
intervals (Def. 3.2) and the interval hull of a set of extended reals (paper §3.1).

## Main declarations

* `IntervalNumber`: the type of interval numbers;
* `IntervalNumber.ofPair`, notation `I[x₀, x₁]`: the interval number with endpoints `x₀`, `x₁`;
* `IntervalNumber.point`: the point interval `[r, r]`; `EReal` is coerced to `IntervalNumber`;
* `IntervalNumber.toSet`: the interval number as a subset of `EReal`;
* `IntervalNumber.hull`, `IntervalNumber.hullSet`: the interval hull of a finite set, resp. a set.

In the extended real line, `∞` denotes `+∞` and `-∞` denotes `-∞`.
-/

/-- An **interval number** `[x₀, x₁]`: a closed interval in the extended real line, given by its
endpoints with `x₀ ≤ x₁` (paper Def. 3.1). -/
@[ext]
structure IntervalNumber where
  /-- The lower endpoint `x₀`. -/
  lo : EReal
  /-- The upper endpoint `x₁`. -/
  hi : EReal
  /-- The endpoints are ordered, `x₀ ≤ x₁`. -/
  lo_le_hi : lo ≤ hi

noncomputable section

namespace IntervalNumber

/-- `+∞` in the extended real line; `-∞` is its negation. -/
scoped notation "∞" => (⊤ : EReal)

/-- The interval number with endpoints `x₀` and `x₁`, written `I[x₀, x₁]`. The endpoints are
exchanged when necessary so that the lower one comes first, as in the C++ reference
implementation. -/
def ofPair (x₀ x₁ : EReal) : IntervalNumber := ⟨min x₀ x₁, max x₀ x₁, min_le_max⟩

@[inherit_doc ofPair]
scoped notation "I[" x₀ ", " x₁ "]" => IntervalNumber.ofPair x₀ x₁

@[simp] theorem ofPair_lo (x₀ x₁ : EReal) : (I[x₀, x₁]).lo = min x₀ x₁ := rfl

@[simp] theorem ofPair_hi (x₀ x₁ : EReal) : (I[x₀, x₁]).hi = max x₀ x₁ := rfl

theorem ofPair_eq {x₀ x₁ : EReal} (h : x₀ ≤ x₁) : I[x₀, x₁] = ⟨x₀, x₁, h⟩ := by
  rw [ofPair]
  exact IntervalNumber.ext (min_eq_left h) (max_eq_right h)

/-- The point interval `[r, r]` (paper Def. 3.2). -/
def point (r : EReal) : IntervalNumber := ⟨r, r, le_rfl⟩

/-- Point intervals are identified with the extended real number they contain (paper Def. 3.2). -/
instance : Coe EReal IntervalNumber := ⟨point⟩

@[simp] theorem point_lo (r : EReal) : (point r).lo = r := rfl

@[simp] theorem point_hi (r : EReal) : (point r).hi = r := rfl

/-- The interval number, viewed as a subset of the extended real line. -/
def toSet (I : IntervalNumber) : Set EReal := Set.Icc I.lo I.hi

/-- The **full image set** `𝒮(I, J) = ⋃_{x ∈ I, y ∈ J} W(x, y)` of a value map `W` over `I × J`. -/
def imageWith (W : EReal → EReal → Finset EReal) (I J : IntervalNumber) : Set EReal :=
  ⋃ x ∈ I.toSet, ⋃ y ∈ J.toSet, (W x y : Set EReal)

theorem mem_imageWith {W : EReal → EReal → Finset EReal} {I J : IntervalNumber} {x y v : EReal}
    (hx : x ∈ I.toSet) (hy : y ∈ J.toSet) (hv : v ∈ W x y) : v ∈ imageWith W I J := by
  simp only [imageWith, Set.mem_iUnion]
  exact ⟨x, hx, y, hy, hv⟩

/-! ### Numerals in the extended real line -/

theorem one_ne_top : (1 : EReal) ≠ ⊤ := by exact_mod_cast EReal.coe_ne_top 1

theorem one_ne_bot : (1 : EReal) ≠ ⊥ := by exact_mod_cast EReal.coe_ne_bot 1

/-! ### The interval hull -/

/-- The **interval hull** `[inf s, sup s]` of a nonempty finite set of extended reals
(paper §3.1). -/
def hull {s : Finset EReal} (h : s.Nonempty) : IntervalNumber :=
  ⟨s.inf id, s.sup id, by
    obtain ⟨a, ha⟩ := h
    exact le_trans (s.inf_le ha) (s.le_sup ha)⟩

open Classical in
/-- The **interval hull** `[inf S, sup S]` of a nonempty set of extended reals (paper §3.1);
it is `none` when `S` is empty. -/
def hullSet (S : Set EReal) : Option IntervalNumber :=
  if h : S.Nonempty then some ⟨sInf S, sSup S, sInf_le_sSup h⟩ else none

theorem hull_lo_eq {s : Finset EReal} (h : s.Nonempty) {a : EReal} (ha : a ∈ s)
    (hlo : ∀ c ∈ s, a ≤ c) : (hull h).lo = a :=
  le_antisymm (s.inf_le ha) (Finset.le_inf hlo)

theorem hull_hi_eq {s : Finset EReal} (h : s.Nonempty) {b : EReal} (hb : b ∈ s)
    (hhi : ∀ c ∈ s, c ≤ b) : (hull h).hi = b :=
  le_antisymm (Finset.sup_le hhi) (s.le_sup (f := id) hb)

/-- The hull of a finite set is determined by a least and a greatest element. -/
theorem hull_eq {s : Finset EReal} (h : s.Nonempty) {a b : EReal} (hab : a ≤ b)
    (ha : a ∈ s) (hb : b ∈ s) (hlo : ∀ c ∈ s, a ≤ c) (hhi : ∀ c ∈ s, c ≤ b) :
    hull h = ⟨a, b, hab⟩ :=
  IntervalNumber.ext (hull_lo_eq h ha hlo) (hull_hi_eq h hb hhi)

/-- The hull of a two-element set `{a, b}`. -/
theorem hull_pair {a b : EReal} (h : ({a, b} : Finset EReal).Nonempty) : hull h = I[a, b] :=
  IntervalNumber.ext (by simp [hull, ofPair]) (by simp [hull, ofPair])

/-- If a candidate set has exactly the two elements `a` and `b`, its hull is `I[a, b]`. -/
theorem hull_eq_pair {s : Finset EReal} (h : s.Nonempty) {a b : EReal}
    (hs : s = {a, b}) : hull h = I[a, b] := by
  subst s
  exact hull_pair h

/-- The hull of a set is determined by a least and a greatest element. -/
theorem hullSet_eq {S : Set EReal} (h : S.Nonempty) {a b : EReal} (hab : a ≤ b)
    (ha : a ∈ S) (hb : b ∈ S) (hlo : ∀ c ∈ S, a ≤ c) (hhi : ∀ c ∈ S, c ≤ b) :
    hullSet S = some ⟨a, b, hab⟩ := by
  rw [hullSet, dite_eq_left h]
  exact congrArg some (IntervalNumber.ext (le_antisymm (sInf_le ha) (le_sInf hlo))
    (le_antisymm (sSup_le hhi) (le_sSup hb)))

theorem hullSet_pair {a b : EReal} (h : a ≤ b) : hullSet {a, b} = some ⟨a, b, h⟩ := by
  have hlo : ∀ c ∈ ({a, b} : Set EReal), a ≤ c := by simp [h]
  have hhi : ∀ c ∈ ({a, b} : Set EReal), c ≤ b := by simp [h]
  exact hullSet_eq ⟨a, Set.mem_insert a _⟩ h (Set.mem_insert a _)
    (Set.mem_insert_of_mem a rfl) hlo hhi

end IntervalNumber

end
