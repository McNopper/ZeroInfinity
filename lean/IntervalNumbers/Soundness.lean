module

public import IntervalNumbers.PowReduction
public import IntervalNumbers.ClassicalLimits

@[expose] public section

/-!
# Soundness of expressions (paper Theorem 6.2)

An expression over interval numbers is built from interval numbers with the operations of the
paper: `+`, `-`, `*`, `/`, `|·|` and `^`. It has two evaluations. The *interval evaluation* `ival` is
undefined exactly when a power lies outside its admissible domain. The *real evaluation* `rval`
depends on a choice of a real number in each occurrence of a leaf, that is, on a valuation of the
positions of the leaves (two occurrences of the same interval number may receive different
values), and is undefined on a division by `0` and on an undefined power.

This file proves that the two evaluations agree in the sense of interval arithmetic: whenever both
are defined, the real value lies in the interval value (`IntervalNumber.sound`), and a limit of
real values lies in it too (`IntervalNumber.sound_of_tendsto`). Inclusion monotonicity
(Proposition 5.3, file `Monotone.lean`) gives the pointwise statement for each operation, and an
induction over the expression gives the statement for every composite expression. Nothing is
claimed about the tightness of a composite expression.

The first statement is the counterpart, for interval numbers, of the fundamental theorem of
interval analysis: an inclusion-isotonic interval extension of a real function contains the range
of the function over its interval arguments. Division is not inclusion-monotone here (Remark 5.4);
`IntervalNumber.mem_div` needs the inclusion only for a point divisor other than `0`, where it
holds (`div_mono`). A real number is chosen for every occurrence of a leaf, which includes the
classical case of one value for all occurrences of a variable.

## Main declarations

* `IntervalNumber.Expr`, `IntervalNumber.Pos`, `IntervalNumber.Valuation`,
  `IntervalNumber.Holds`, `IntervalNumber.ival`, `IntervalNumber.rvalAt`,
  `IntervalNumber.rval`, `IntervalNumber.realPow`: expressions and their two evaluations;
* `IntervalNumber.mem_add`, `IntervalNumber.mem_sub`, `IntervalNumber.mem_mul`,
  `IntervalNumber.mem_div`, `IntervalNumber.mem_abs`, `IntervalNumber.mem_pow`: pointwise
  soundness of the operations;
* `IntervalNumber.sound`, `IntervalNumber.sound_of_tendsto`: the theorem for expressions.
-/

open scoped IntervalNumber

open Filter Topology

noncomputable section

namespace IntervalNumber

/-! ### Points and membership -/

/-- The hull of a set contains the set. -/
theorem mem_toSet_of_mem_of_hullSet {S : Set EReal} {R : IntervalNumber}
    (hR : hullSet S = some R) {c : EReal} (hc : c ∈ S) : c ∈ R.toSet := by
  have hne : S.Nonempty := ⟨c, hc⟩
  rw [toSet, hullSet_lo hR hne, hullSet_hi hR hne]
  exact Set.mem_Icc.mpr ⟨sInf_le hc, le_sSup hc⟩

/-- Inclusion transfers membership. -/
theorem mem_toSet_of_le {I J : IntervalNumber} (h : I ≤ J) {c : EReal} (hc : c ∈ I.toSet) :
    c ∈ J.toSet :=
  (show I.toSet ⊆ J.toSet from h) hc

theorem mem_point {c : EReal} : c ∈ (point c).toSet := Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩

/-- A real number is nonzero iff its image in the extended reals is. -/
theorem coe_ne_zero_iff {a : ℝ} : (a : EReal) ≠ 0 ↔ a ≠ 0 := by
  constructor
  · intro h h0
    exact h (by rw [h0]; exact_mod_cast rfl)
  · intro h h0
    exact h (by exact_mod_cast h0)

/-! ### Pointwise soundness of the operations -/

theorem addDefined_coe (a b : ℝ) : AddDefined (a : EReal) (b : EReal) :=
  ⟨fun h => EReal.coe_ne_top a h.1, fun h => EReal.coe_ne_bot a h.1⟩

theorem mulDefined_coe (a b : ℝ) : MulDefined (a : EReal) (b : EReal) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h.2 with h | h
    · exact EReal.coe_ne_top b h
    · exact EReal.coe_ne_bot b h
  · rcases h.2 with h | h
    · exact EReal.coe_ne_top a h
    · exact EReal.coe_ne_bot a h

theorem subDefined_coe (a b : ℝ) : SubDefined (a : EReal) (b : EReal) := by
  rintro ⟨-, h | h⟩
  · exact EReal.coe_ne_top a h
  · exact EReal.coe_ne_bot a h

/-- **Pointwise soundness of addition**: the sum of real points of `I` and `J` lies in `I + J`. -/
theorem mem_add {I J : IntervalNumber} {a b : ℝ} (ha : (a : EReal) ∈ I.toSet)
    (hb : (b : EReal) ∈ J.toSet) : ((a + b : ℝ) : EReal) ∈ (I + J).toSet := by
  have h : point ((a + b : ℝ) : EReal) ≤ I + J := by
    rw [EReal.coe_add, ← point_add_point_of_defined (addDefined_coe a b)]
    exact add_mono (point_le_of_mem ha) (point_le_of_mem hb)
  exact mem_toSet_of_le h mem_point

/-- **Pointwise soundness of subtraction**: the difference of real points of `I` and `J` lies in
`I - J`. -/
theorem mem_sub {I J : IntervalNumber} {a b : ℝ} (ha : (a : EReal) ∈ I.toSet)
    (hb : (b : EReal) ∈ J.toSet) : ((a - b : ℝ) : EReal) ∈ (I - J).toSet := by
  have h : point ((a - b : ℝ) : EReal) ≤ I - J := by
    rw [EReal.coe_sub, ← point_sub_point_of_defined (subDefined_coe a b)]
    exact sub_mono (point_le_of_mem ha) (point_le_of_mem hb)
  exact mem_toSet_of_le h mem_point

/-- **Pointwise soundness of multiplication**: the product of real points of `I` and `J` lies in
`I · J`. -/
theorem mem_mul {I J : IntervalNumber} {a b : ℝ} (ha : (a : EReal) ∈ I.toSet)
    (hb : (b : EReal) ∈ J.toSet) : ((a * b : ℝ) : EReal) ∈ (I * J).toSet := by
  have h : point ((a * b : ℝ) : EReal) ≤ I * J := by
    rw [EReal.coe_mul, ← point_mul_point_of_defined (mulDefined_coe a b)]
    exact mul_mono (point_le_of_mem ha) (point_le_of_mem hb)
  exact mem_toSet_of_le h mem_point

/-- The reciprocal of the point interval of a nonzero real number is the point interval of its
reciprocal. -/
theorem recip_point {b : ℝ} (hb : b ≠ 0) :
    recip (point (b : EReal)) = point ((b⁻¹ : ℝ) : EReal) := by
  by_cases hpos : 0 < b
  · have h1 := recip_eq_of_pos (J := point (b : EReal))
      (show (0 : EReal) < (point (b : EReal)).lo from show (0 : EReal) < (b : EReal) from by exact_mod_cast hpos)
    rw [h1]
    exact IntervalNumber.ext (EReal.coe_inv b).symm (EReal.coe_inv b).symm
  · have hneg : b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
    have h1 := recip_eq_of_neg (J := point (b : EReal))
      (show (point (b : EReal)).hi < (0 : EReal) from show (b : EReal) < (0 : EReal) from by exact_mod_cast hneg)
    rw [h1]
    exact IntervalNumber.ext (EReal.coe_inv b).symm (EReal.coe_inv b).symm

/-- The point intervals of two real numbers divide like their elements, for a nonzero divisor. -/
theorem point_div_point {a b : ℝ} (hb : b ≠ 0) :
    (point (a : EReal)) / (point (b : EReal)) = point ((a / b : ℝ) : EReal) := by
  have hne : ¬ (point (b : EReal)) = I[-∞, -∞] := by
    intro h
    have h2 := congrArg (fun K : IntervalNumber => K.hi) h
    exact EReal.coe_ne_bot b h2
  rw [div_eq_of_ne hne, recip_point hb, point_mul_point_of_defined (mulDefined_coe a _),
    ← EReal.coe_mul, div_eq_mul_inv]

/-- **Pointwise soundness of division**: for a real point `b ≠ 0` of `J`, the quotient of real
points `a` of `I` and `b` of `J` lies in `I / J`. -/
theorem mem_div {I J : IntervalNumber} {a b : ℝ} (hb : b ≠ 0) (ha : (a : EReal) ∈ I.toSet)
    (hbJ : (b : EReal) ∈ J.toSet) : ((a / b : ℝ) : EReal) ∈ (I / J).toSet := by
  have h0 : ¬ ((point (b : EReal)).lo = 0 ∧ (point (b : EReal)).hi = 0) :=
    fun h => (coe_ne_zero_iff.mpr hb) h.1
  have h : point ((a / b : ℝ) : EReal) ≤ I / J := by
    rw [← point_div_point hb]
    exact div_mono (point_le_of_mem ha) (point_le_of_mem hbJ) h0
  exact mem_toSet_of_le h mem_point

/-- The absolute value of a point interval is the point interval of the absolute value. -/
theorem abs_point (a : ℝ) : abs (point (a : EReal)) = point ((_root_.abs a : ℝ) : EReal) := by
  unfold IntervalNumber.abs
  by_cases h : 0 ≤ a
  · rw [ite_eq_left (show (0 : EReal) ≤ (point (a : EReal)).lo from show (0 : EReal) ≤ (a : EReal) from by exact_mod_cast h)]
    rw [abs_of_nonneg h]
  · have hneg : a < 0 := not_le.mp h
    rw [ite_eq_right
      (show ¬ (0 : EReal) ≤ (point (a : EReal)).lo from fun h' => h (by exact_mod_cast show (0 : EReal) ≤ (a : EReal) from h')),
      ite_eq_left (show (point (a : EReal)).hi ≤ (0 : EReal) from show (a : EReal) ≤ (0 : EReal) from by exact_mod_cast le_of_lt hneg)]
    rw [abs_of_neg hneg, EReal.coe_neg]
    exact (IntervalNumber.ext (by simp) (by simp)).symm

/-- **Pointwise soundness of the absolute value**: the absolute value of a real point of `I` lies
in `|I|`. -/
theorem mem_abs {I : IntervalNumber} {a : ℝ} (ha : (a : EReal) ∈ I.toSet) :
    ((_root_.abs a : ℝ) : EReal) ∈ (abs I).toSet := by
  have h : point ((_root_.abs a : ℝ) : EReal) ≤ abs I := by
    rw [← abs_point]
    exact abs_mono (point_le_of_mem ha)
  exact mem_toSet_of_le h mem_point

/-- Real powers of real numbers: the table of defined powers of Section 4.7 at the real points,
with the value `1` at `0 ^ 0` (as `x ^ 0 = 1` for every real `x`). `none` where the power is
undefined. -/
def realPow (b e : ℝ) : Option ℝ :=
  if 0 < b then some (b ^ e)
  else if b = 0 then if 0 < e then some 0 else if e = 0 then some 1 else none
  else if e = ⌊e⌋ then some (b ^ ⌊e⌋) else none

/-- **Pointwise soundness of exponentiation**: on the admissible domain, a real power of real
points of `I` and `E` that is defined lies in `I ^ E`. -/
theorem mem_pow {I E : IntervalNumber} {R : IntervalNumber} (hR : pow I E = some R)
    {a e : ℝ} (ha : (a : EReal) ∈ I.toSet) (he : (e : EReal) ∈ E.toSet)
    {u : ℝ} (hu : realPow a e = some u) : ((u : ℝ) : EReal) ∈ R.toSet := by
  have hadm : Admissible I E := Classical.byContradiction fun hn => by
    rw [← pow_eq_none_iff I E, hR] at hn
    simp at hn
  rw [pow_of_admissible hadm] at hR
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · -- a negative base: an integer exponent
    rw [realPow, ite_eq_right (by linarith : ¬ 0 < a), ite_eq_right (ne_of_lt hneg)] at hu
    by_cases heint : e = ⌊e⌋
    · rw [ite_eq_left heint] at hu
      obtain ⟨rfl⟩ := Option.some.inj hu
      refine mem_toSet_of_mem_of_hullSet hR (mem_imageWith ha he ?_)
      rw [Vhat_coe_coe (Or.inl (ne_of_lt hneg)) (by rw [epow_of_real,
        ite_eq_right (by linarith : ¬ 0 < a), ite_eq_right (ne_of_lt hneg), ite_eq_left heint])]
      exact Finset.mem_singleton_self _
    · rw [ite_eq_right heint] at hu
      simp at hu
  · subst hzero
    by_cases he0 : e = 0
    · subst he0
      rw [realPow, ite_eq_right (by simp : ¬ 0 < (0 : ℝ)), ite_eq_left rfl,
        ite_eq_right (by simp : ¬ 0 < (0 : ℝ)), ite_eq_left rfl] at hu
      obtain ⟨rfl⟩ := Option.some.inj hu
      -- `𝒱̂(0, 0) = {0, ∞}`: the hull contains `I[0, ∞]`, and `1` with it.
      have ha' : (0 : EReal) ∈ I.toSet := by rw [← zero_coe]; exact ha
      have he' : (0 : EReal) ∈ E.toSet := by rw [← zero_coe]; exact he
      have hsub : ({0, ⊤} : Set EReal) ⊆ imageWith Vhat I E := by
        rintro c (rfl | rfl)
        · exact mem_imageWith ha' he' (by rw [Vhat_zero_zero]; simp)
        · exact mem_imageWith ha' he' (by rw [Vhat_zero_zero]; simp)
      have hle : I[0, ∞] ≤ R := hullSet_le_hullSet hsub (hullSet_pair le_top) hR
      exact mem_toSet_of_le hle (by simp [toSet, ofPair])
    · have hepos : 0 < e := by
        by_contra h
        have hnone : epow ((0 : ℝ) : EReal) ((e : ℝ) : EReal) = none := by
          rw [epow_of_real, ite_eq_right (by simp : ¬ 0 < (0 : ℝ)), ite_eq_left rfl,
            ite_eq_right h]
        have hempty : Vhat ((0 : ℝ) : EReal) ((e : ℝ) : EReal) = ∅ :=
          Vhat_eq_empty_of_not_indet (not_PowIndet_zero_coe he0) hnone
        exact (Vhat_nonempty_of_admissible hadm ha he).ne_empty hempty
      rw [realPow, ite_eq_right (by simp : ¬ 0 < (0 : ℝ)), ite_eq_left rfl, ite_eq_left hepos] at hu
      obtain ⟨rfl⟩ := Option.some.inj hu
      refine mem_toSet_of_mem_of_hullSet hR (mem_imageWith ha he ?_)
      rw [Vhat_coe_coe (Or.inr he0) (by rw [epow_of_real, ite_eq_right (by simp : ¬ 0 < (0 : ℝ)),
        ite_eq_left rfl, ite_eq_left hepos])]
      exact Finset.mem_singleton_self _
  · rw [realPow, ite_eq_left hpos] at hu
    obtain ⟨rfl⟩ := Option.some.inj hu
    refine mem_toSet_of_mem_of_hullSet hR (mem_imageWith ha he ?_)
    rw [Vhat_coe_coe (Or.inl (ne_of_gt hpos)) (by rw [epow_of_real, ite_eq_left hpos])]
    exact Finset.mem_singleton_self _

/-! ### Expressions over interval numbers -/

/-- An expression over interval numbers: the leaves are interval numbers, and the operations are
those of the paper. -/
inductive Expr where
  | leaf : IntervalNumber → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | abs : Expr → Expr
  | pow : Expr → Expr → Expr

/-- The position of an occurrence of a leaf in an expression: the operands taken to reach it, the
innermost first; `false` is a left operand and `true` a right one. -/
abbrev Pos := List Bool

/-- A **valuation** of an expression: a real number for each position, hence for each occurrence
of a leaf. Two occurrences of one and the same interval number may receive different values. -/
abbrev Valuation := Pos → ℝ

/-- A valuation `σ` **fits** the subexpression at position `p` of an expression: at every
occurrence of a leaf, the value of `σ` at the position of that occurrence lies in the leaf
interval. -/
def Holds (σ : Valuation) : Expr → Pos → Prop
  | .leaf L, p => ((σ p : ℝ) : EReal) ∈ L.toSet
  | .add t₁ t₂, p | .sub t₁ t₂, p | .mul t₁ t₂, p | .div t₁ t₂, p | .pow t₁ t₂, p =>
      Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p)
  | .abs t, p => Holds σ t (false :: p)

/-- The **interval evaluation** of an expression: `none` exactly when a power lies outside its
admissible domain. -/
def ival : Expr → Option IntervalNumber
  | .leaf L => some L
  | .add t₁ t₂ => (ival t₁).bind fun I => (ival t₂).bind fun J => some (I + J)
  | .sub t₁ t₂ => (ival t₁).bind fun I => (ival t₂).bind fun J => some (I - J)
  | .mul t₁ t₂ => (ival t₁).bind fun I => (ival t₂).bind fun J => some (I * J)
  | .div t₁ t₂ => (ival t₁).bind fun I => (ival t₂).bind fun J => some (I / J)
  | .abs t => (ival t).map fun I => IntervalNumber.abs I
  | .pow t₁ t₂ => (ival t₁).bind fun I => (ival t₂).bind fun J => pow I J

/-- The **real evaluation** of the subexpression at position `p`, under the valuation `σ`:
`none` on a division by `0` and on an undefined power. -/
def rvalAt (σ : Valuation) : Expr → Pos → Option ℝ
  | .leaf _, p => some (σ p)
  | .add t₁ t₂, p =>
      (rvalAt σ t₁ (false :: p)).bind fun a => (rvalAt σ t₂ (true :: p)).bind fun b => some (a + b)
  | .sub t₁ t₂, p =>
      (rvalAt σ t₁ (false :: p)).bind fun a => (rvalAt σ t₂ (true :: p)).bind fun b => some (a - b)
  | .mul t₁ t₂, p =>
      (rvalAt σ t₁ (false :: p)).bind fun a => (rvalAt σ t₂ (true :: p)).bind fun b => some (a * b)
  | .div t₁ t₂, p =>
      (rvalAt σ t₁ (false :: p)).bind fun a =>
        (rvalAt σ t₂ (true :: p)).bind fun b => if b = 0 then none else some (a / b)
  | .abs t, p => (rvalAt σ t (false :: p)).map fun a => _root_.abs a
  | .pow t₁ t₂, p =>
      (rvalAt σ t₁ (false :: p)).bind fun a => (rvalAt σ t₂ (true :: p)).bind fun b => realPow a b

/-- The **real evaluation** of an expression under a valuation `σ`: the evaluation at the root,
whose position is the empty list. -/
def rval (σ : Valuation) (t : Expr) : Option ℝ := rvalAt σ t []

/-! ### Theorem 6.2: soundness of expressions -/

/-- **Paper Theorem 6.2 (soundness of expressions)**, for the subexpression at position `p` of an
expression: if the valuation `σ` fits it, and its interval evaluation and its real evaluation at
`p` are both defined, then the real value lies in the interval value. -/
theorem sound_at (σ : Valuation) (t : Expr) : ∀ p : Pos, Holds σ t p →
    ∀ {R : IntervalNumber} {r : ℝ}, ival t = some R → rvalAt σ t p = some r →
      ((r : ℝ) : EReal) ∈ R.toSet := by
  induction t with
  | leaf L =>
    intro p hσ R r hR hr
    obtain ⟨rfl⟩ := Option.some.inj hR
    obtain ⟨rfl⟩ := Option.some.inj hr
    exact hσ
  | add t₁ t₂ ih₁ ih₂ =>
    intro p hσ R r hR hr
    change Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p) at hσ
    obtain ⟨I, hI, hIJ⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨J, hJ, hIJ⟩ := Option.bind_eq_some_iff.mp hIJ
    obtain ⟨rfl⟩ := Option.some.inj hIJ
    obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hab⟩ := Option.bind_eq_some_iff.mp hab
    obtain ⟨rfl⟩ := Option.some.inj hab
    exact mem_add (ih₁ (false :: p) hσ.1 hI ha) (ih₂ (true :: p) hσ.2 hJ hb)
  | sub t₁ t₂ ih₁ ih₂ =>
    intro p hσ R r hR hr
    change Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p) at hσ
    obtain ⟨I, hI, hIJ⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨J, hJ, hIJ⟩ := Option.bind_eq_some_iff.mp hIJ
    obtain ⟨rfl⟩ := Option.some.inj hIJ
    obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hab⟩ := Option.bind_eq_some_iff.mp hab
    obtain ⟨rfl⟩ := Option.some.inj hab
    exact mem_sub (ih₁ (false :: p) hσ.1 hI ha) (ih₂ (true :: p) hσ.2 hJ hb)
  | mul t₁ t₂ ih₁ ih₂ =>
    intro p hσ R r hR hr
    change Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p) at hσ
    obtain ⟨I, hI, hIJ⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨J, hJ, hIJ⟩ := Option.bind_eq_some_iff.mp hIJ
    obtain ⟨rfl⟩ := Option.some.inj hIJ
    obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hab⟩ := Option.bind_eq_some_iff.mp hab
    obtain ⟨rfl⟩ := Option.some.inj hab
    exact mem_mul (ih₁ (false :: p) hσ.1 hI ha) (ih₂ (true :: p) hσ.2 hJ hb)
  | div t₁ t₂ ih₁ ih₂ =>
    intro p hσ R r hR hr
    change Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p) at hσ
    obtain ⟨I, hI, hIJ⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨J, hJ, hIJ⟩ := Option.bind_eq_some_iff.mp hIJ
    obtain ⟨rfl⟩ := Option.some.inj hIJ
    obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hdiv⟩ := Option.bind_eq_some_iff.mp hab
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0] at hdiv
      simp at hdiv
    · rw [ite_eq_right hb0] at hdiv
      obtain ⟨rfl⟩ := Option.some.inj hdiv
      exact mem_div hb0 (ih₁ (false :: p) hσ.1 hI ha) (ih₂ (true :: p) hσ.2 hJ hb)
  | abs t ih =>
    intro p hσ R r hR hr
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hR
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact mem_abs (ih (false :: p) hσ hI ha)
  | pow t₁ t₂ ih₁ ih₂ =>
    intro p hσ R r hR hr
    change Holds σ t₁ (false :: p) ∧ Holds σ t₂ (true :: p) at hσ
    obtain ⟨I, hI, hIJ⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨J, hJ, hpow⟩ := Option.bind_eq_some_iff.mp hIJ
    obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hpowr⟩ := Option.bind_eq_some_iff.mp hab
    exact mem_pow hpow (ih₁ (false :: p) hσ.1 hI ha) (ih₂ (true :: p) hσ.2 hJ hb) hpowr

/-- **Paper Theorem 6.2 (soundness of expressions)**: if the valuation `σ` fits every occurrence of
a leaf of `t`, and the interval evaluation and the real evaluation of `t` are both defined, then
the real value lies in the interval value. The valuation chooses one real number per occurrence
of a leaf: two occurrences of the same interval number may receive different values. -/
theorem sound (σ : Valuation) (t : Expr) (hσ : Holds σ t []) :
    ∀ {R : IntervalNumber} {r : ℝ}, ival t = some R → rval σ t = some r →
      ((r : ℝ) : EReal) ∈ R.toSet :=
  sound_at σ t [] hσ

/-- **Paper Theorem 6.2, for limits**: if for every `n` the valuation `v n` fits the leaves of
`t`, and the real values of `t` converge to `l`, then `l` lies in the interval value of `t`. -/
theorem sound_of_tendsto (v : ℕ → Valuation) (t : Expr)
    (hv : ∀ n, Holds (v n) t [])
    {R : IntervalNumber} (hR : ival t = some R) {w : ℕ → ℝ} {l : EReal}
    (hw : ∀ n, rval (v n) t = some (w n))
    (ht : Tendsto (fun n => ((w n : ℝ) : EReal)) atTop (𝓝 l)) : l ∈ R.toSet := by
  have hmem : ∀ n, ((w n : ℝ) : EReal) ∈ R.toSet := fun n => sound (v n) t (hv n) hR (hw n)
  exact isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hmem)

/-- The theorem is not vacuous: for the expression `point 1 + point 1`, whose interval value is the
singleton `point (1 + 1)`, it is the membership of `1 + 1` in that singleton. -/
example : ((1 + 1 : ℝ) : EReal) ∈
    ((point ((1 : ℝ) : EReal)) + (point ((1 : ℝ) : EReal))).toSet :=
  sound (fun _ => 1)
    (Expr.add (Expr.leaf (point ((1 : ℝ) : EReal))) (Expr.leaf (point ((1 : ℝ) : EReal))))
    (by
      constructor <;> · change ((1 : ℝ) : EReal) ∈ (point ((1 : ℝ) : EReal)).toSet
                        exact mem_point)
    (by simp [ival]) (by simp [rval, rvalAt])

/-- The theorem distinguishes the occurrences of one and the same interval number. If `L` contains
`0` and `1`, the valuation of the expression `L - L` may choose `0` at the left leaf and `1` at the
right one; the real value is `-1`, and it lies in `L - L`. -/
example (L : IntervalNumber) (h0 : ((0 : ℝ) : EReal) ∈ L.toSet)
    (h1 : ((1 : ℝ) : EReal) ∈ L.toSet) : ((-1 : ℝ) : EReal) ∈ (L - L).toSet := by
  have h0' : (-1 : ℝ) = 0 - 1 := by norm_num
  rw [h0']
  exact sound (fun p => if p = [true] then (1 : ℝ) else 0)
    (Expr.sub (Expr.leaf L) (Expr.leaf L))
    (by
      constructor
      · exact h0
      · exact h1)
    (by simp [ival]) (by simp [rval, rvalAt])

end IntervalNumber

end
