module

public import SpatialMemory.Activation

@[expose] public section

namespace SpatialMemory

open MeasureTheory Set
noncomputable section
variable {Ω S F : Type*} [MeasurableSpace Ω]


variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : F → Ω → Set S}
    {u : F → ℝ → Ω → S → ℝ} {M : F → Set S}

/-- A uniform lower tail bound forces all active mobile means to stay
positive, including when active lists vary with the preparation. -/
theorem Tail.persistent (ht : Tail μ A u)
    (hm : ∀ f x, M f ⊆ A f x)
    (hi : ∀ f t, 0 < t → ∀ i ∈ M f, Integrable (fun x => u f t x i) μ)
    (hn : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i) :
    Pers μ M u := by
  obtain ⟨a,ha,h⟩ := ht
  obtain ⟨δ,hδ,hsmall⟩ := h (1/2) (by norm_num)
  refine ⟨a,δ/2,ha,half_pos hδ,?_⟩
  intro f t ht i him
  let B := {x | ∃ j ∈ A f x, u f t x j < δ}
  let C := toMeasurable μ B
  have hc : MeasurableSet C := measurableSet_toMeasurable μ B
  have hv : μ.real C < 1/2 := by
    rw [show μ.real C = μ.real B by simp [C,Measure.real]]
    exact hsmall f t ht
  have hlow : δ/2 ≤ ∫ x, Cᶜ.indicator (fun _ => δ) x ∂μ := by
    rw [integral_indicator hc.compl,setIntegral_const,smul_eq_mul,
        measureReal_compl hc,probReal_univ]
    nlinarith
  refine hlow.trans (integral_mono ((integrable_const _).indicator hc.compl)
    (hi f t (ha.trans_le ht) i him) ?_)
  intro x
  by_cases hx : x ∈ Cᶜ
  · rw [indicator_of_mem hx]
    exact le_of_not_gt fun hlt => hx (subset_toMeasurable μ B
      (show x ∈ B from ⟨i,hm f x him,hlt⟩))
  · rw [indicator_of_notMem hx]
    exact hn f t (ha.trans_le ht) x i

end
end SpatialMemory
