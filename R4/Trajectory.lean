module
public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

/-- B diffuses with unit diffusivity and reflecting boundaries. Y and C
are immobile. All concentrations refer to the original mass-action system. -/
structure Trajectory (A : ℝ) (b y c : Field) : Prop where
  cb : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Icc 0 1)
  cy : ContinuousOn (Function.uncurry y) (Ici 0 ×ˢ Icc 0 1)
  cc : ContinuousOn (Function.uncurry c) (Ici 0 ×ˢ Icc 0 1)
  box : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ∈ Icc 0 1 ∧ y t x ∈ Icc 0 1 ∧ c t x ∈ Icc 0 1
  init : ∀ x ∈ Icc (0:ℝ) 1, b 0 x = A/2 ∧ y 0 x = 0 ∧ c 0 x = A^2*x^3
  mobile : ∀ T > 0, Mild T (fun t x => b t x - A/2)
    (fun t x => -1000*c t x*(b t x-y t x^2)+4*(A^2*x^4)*(c t x-b t x^4))
  store : ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => y s x) (2*1000*c t x*(b t x-y t x^2)) t
  catalyst : ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => c s x) (-(A^2*x^4)*(c t x-b t x^4)) t

end
end SpatialMemory.R4
