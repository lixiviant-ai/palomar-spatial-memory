module

public import SpatialMemory.RestartTilt

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SpatialMemory.Restart

variable {S E : Type*} [Fintype S] [Fintype E]

theorem first_hit {T m : ℝ} (hT : 0 ≤ T) {v : ℝ → S → ℝ}
    (hv : ∀ i, ContinuousOn (fun t => v t i) (Icc 0 T))
    (h0 : ∀ i, m < v 0 i) (hbad : ∃ i, v T i ≤ m) :
    ∃ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ i, m ≤ v s i) ∧ ∃ i, v t i = m := by
  let A := ⋃ i, {t : Icc 0 T | v t.val i = m}
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun i =>
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hv i)) continuous_const)
  have hit (t : ℝ) (ht : t ∈ Icc 0 T) (i : S) (hi : v t i ≤ m) :
      ∃ s : Icc 0 T, s ∈ A ∧ s.val ≤ t := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht.1
      ((hv i).mono (Icc_subset_Icc_right ht.2))
      (show m ∈ Icc (v t i) (v 0 i) from ⟨hi, (h0 i).le⟩)
    exact ⟨⟨s, hs.1, hs.2.trans ht.2⟩, mem_iUnion.mpr ⟨i, he⟩, hs.2⟩
  obtain ⟨i, hi⟩ := hbad
  obtain ⟨s, hs, _⟩ := hit T ⟨hT,le_rfl⟩ i hi
  obtain ⟨t, ht, hmin⟩ := hA.isCompact.exists_isLeast ⟨s, hs⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  refine ⟨t.val, t.property, ?_, j, hj⟩
  intro u hu k
  by_contra! bad
  obtain ⟨r, hr, hr'⟩ := hit u ⟨hu.1,hu.2.trans t.property.2⟩ k bad.le
  have re : r.val = u := hr'.antisymm (hu.2.trans (hmin hr))
  have : v r.val k = m := by
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hu.1
      ((hv k).mono (Icc_subset_Icc_right (hu.2.trans t.property.2)))
      (show m ∈ Icc (v u k) (v 0 k) from ⟨bad.le, (h0 k).le⟩)
    have l : t.val ≤ z := hmin (show (⟨z, hz.1, hz.2.trans (hu.2.trans t.property.2)⟩ :
      Icc 0 T) ∈ A from mem_iUnion.mpr ⟨k, he⟩)
    rw [re, (hu.2.trans l).antisymm hz.2]
    exact he
  exact bad.ne (re ▸ this)

theorem restrict_sol {α β : E → S → ℕ} {lo hi : E → ℝ} {k : ℝ → E → ℝ}
    {v : ℝ → S → ℝ} {T t : ℝ} (sol : Solves α β lo hi k v T) (ht : t ≤ T) :
    Solves α β lo hi k v t := by
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  exact ⟨fun i => (sol.1 i).mono h, fun e =>
    (sol.2.1 e).comp (show Measurable (fun z : Icc 0 t => (⟨z.val,h z.property⟩ : Icc 0 T)) by
      exact (continuous_subtype_val.subtype_mk _).measurable),
    fun s hs => sol.2.2.1 s (h hs), fun s hs => sol.2.2.2 s (h hs)⟩

end SpatialMemory.Restart

