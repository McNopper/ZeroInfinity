module

public import IntervalNumbers.Pow

@[expose] public section

/-!
# The inclusion order on interval numbers (paper §5.1)

Interval numbers are closed intervals, so they are ordered by inclusion. This file installs that
order and proves two general facts used for the inclusion-monotonicity results of paper §5.1:

* a finite candidate set contained in a set `S` and bracketing every element of `S` has the same
  infimum and supremum as `S`;
* the interval hull is monotone in the set.

## Main declarations

* `IntervalNumber.le_iff`: `I ≤ J` iff `J.lo ≤ I.lo` and `I.hi ≤ J.hi`;
* `IntervalNumber.sInf_eq_sInf_of_brackets`;
* `IntervalNumber.hullSet_le_hullSet`.
-/

open scoped IntervalNumber

noncomputable section

namespace IntervalNumber

/-- Interval numbers are ordered by inclusion of the intervals they denote. -/
instance : LE IntervalNumber := ⟨fun I J => I.toSet ⊆ J.toSet⟩

theorem le_iff {I J : IntervalNumber} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by
  simp only [LE.le, toSet]
  exact Set.Icc_subset_Icc_iff I.lo_le_hi

/-- Inclusion is reflexive. -/
theorem incl_refl (I : IntervalNumber) : I ≤ I := le_iff.mpr ⟨le_rfl, le_rfl⟩

/-- Inclusion is transitive. -/
theorem incl_trans {I J K : IntervalNumber} (h1 : I ≤ J) (h2 : J ≤ K) : I ≤ K := by
  obtain ⟨a, b⟩ := le_iff.mp h1
  obtain ⟨a', b'⟩ := le_iff.mp h2
  exact le_iff.mpr ⟨a'.trans a, b.trans b'⟩

theorem lo_mem_toSet (I : IntervalNumber) : I.lo ∈ I.toSet :=
  Set.mem_Icc.mpr ⟨le_rfl, I.lo_le_hi⟩

theorem hi_mem_toSet (I : IntervalNumber) : I.hi ∈ I.toSet :=
  Set.mem_Icc.mpr ⟨I.lo_le_hi, le_rfl⟩

/-- A point of an interval number gives a point interval contained in it. -/
theorem point_le_of_mem {I : IntervalNumber} {c : EReal} (hc : c ∈ I.toSet) : point c ≤ I :=
  le_iff.mpr (Set.mem_Icc.mp hc)

/-- The full image set grows with the factors. -/
theorem imageWith_mono {W : EReal → EReal → Finset EReal} {I I' J J' : IntervalNumber}
    (hI : I ≤ I') (hJ : J ≤ J') : imageWith W I J ⊆ imageWith W I' J' := by
  simp only [LE.le, toSet] at hI hJ
  intro v hv
  obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨y, hy, hv⟩ := Set.mem_iUnion₂.mp hv
  exact mem_imageWith (hI hx) (hJ hy) hv

/-- A finite set contained in `S` and bracketing every element of `S` has the same infimum and
supremum as `S`. -/
theorem sInf_eq_sInf_of_brackets {c : Finset EReal} {S : Set EReal} (hsub : (c : Set EReal) ⊆ S)
    (hlo : ∀ v ∈ S, ∃ d ∈ c, d ≤ v) (hhi : ∀ v ∈ S, ∃ d ∈ c, v ≤ d) :
    sInf S = c.inf id ∧ sSup S = c.sup id := by
  have h1 : sInf S ≤ sInf (c : Set EReal) := sInf_le_sInf hsub
  have h2 : sSup (c : Set EReal) ≤ sSup S := sSup_le_sSup hsub
  rw [← Finset.inf_id_eq_sInf] at h1
  rw [← Finset.sup_id_eq_sSup] at h2
  refine ⟨le_antisymm h1 ?_, le_antisymm ?_ h2⟩
  · apply le_sInf
    intro v hv
    obtain ⟨d, hd, hdv⟩ := hlo v hv
    exact (c.inf_le hd).trans hdv
  · apply sSup_le
    intro v hv
    obtain ⟨d, hd, hdv⟩ := hhi v hv
    exact hdv.trans (c.le_sup (f := id) hd)

/-- A set whose hull exists is nonempty. -/
theorem nonempty_of_hullSet {S : Set EReal} {I : IntervalNumber} (h : hullSet S = some I) :
    S.Nonempty := by
  by_contra hne
  rw [hullSet, dite_eq_right hne] at h
  simp at h

/-- The hull of a subset is contained in the hull of the set. -/
theorem hullSet_le_hullSet {S S' : Set EReal} (hsub : S ⊆ S') {I I' : IntervalNumber}
    (hI : hullSet S = some I) (hI' : hullSet S' = some I') : I ≤ I' := by
  have hS : S.Nonempty := nonempty_of_hullSet hI
  have hS' : S'.Nonempty := by
    obtain ⟨a, ha⟩ := hS
    exact ⟨a, hsub ha⟩
  rw [hullSet, dite_eq_left hS] at hI
  rw [hullSet, dite_eq_left hS'] at hI'
  have e1 : (⟨sInf S, sSup S, sInf_le_sSup hS⟩ : IntervalNumber) = I := Option.some.inj hI
  have e2 : (⟨sInf S', sSup S', sInf_le_sSup hS'⟩ : IntervalNumber) = I' := Option.some.inj hI'
  rw [le_iff, ← e1, ← e2]
  exact ⟨sInf_le_sInf hsub, sSup_le_sSup hsub⟩

end IntervalNumber

end
