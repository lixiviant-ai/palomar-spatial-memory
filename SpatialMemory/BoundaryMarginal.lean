module

public import SpatialMemory.BoundaryBox

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace SpatialMemory.Boundary

variable {S B Ω F : Type*} [Fintype S] [MetricSpace B]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : S → ℝ}

/-- The full mark marginal is preserved, even when the positivity set of an
edge rate has a boundary with positive measure. -/
theorem mark_marginal {mark : Ω → B} (hm : Measurable mark)
    {v : F → ℝ → Ω → Icc (0 : S → ℝ) U} {p : ProbabilityMeasure (Site B U)}
    (common : ∀ g : C(Site B U,ℝ), ∀ c : ℝ, (∀ f t, 0 < t →
      (∫ x, g (mark x,v f t x) ∂μ) = c) → expect g p = c) :
    (p : Measure (Site B U)).map Prod.fst = μ.map mark := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
  exact common ⟨fun z => g z.1, g.continuous.comp continuous_fst⟩ _ (fun _ _ _ => rfl)

end SpatialMemory.Boundary
