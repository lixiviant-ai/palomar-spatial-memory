module
public import SpatialMemory.Criterion
@[expose] public section
namespace SpatialMemory
open Set MeasureTheory Selection
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]

/-- Initial charge tested on every retained collection, normalizing the entire lift. -/
def Emerg (μ : Measure Ω) (α β : E → S → ℕ) (enabled : P → Set E) (mobile : Set S)
    (tag : F → Ω → P) (q : F → Ω → S → ℝ) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ C : Set P, C.Nonempty → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f,
    (∑ p, Cᶜ.indicator (fun j => μ.real {x | tag f x = j}) p) < δ →
    ∀ w : P → S → ℝ, (((∀ p ∈ C, ∀ e ∈ enabled p,
      (∑ i, (α e i : ℝ)*w p i) = ∑ i, (β e i : ℝ)*w p i) ∧
      (∀ p j, ∀ i ∈ mobile, w p i = w j i) ∧ (∀ p ∉ C, ∀ i ∉ mobile, w p i = 0)) ∧ ‖w‖ ≤ 1) →
      |∫ x, w (tag f x) ⬝ᵥ (u f 0 x - q f x) ∂μ| < ε

/-- Bounds, cellwise compatibility and the mobile Poincaré inequality. -/
structure SpatialData (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (enabled : P → Set E) (mobile : Set S) (tag : F → Ω → P) (κ : Ω → E → ℝ)
    (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (U K : ℝ) : Prop where
  Upos : 0 ≤ U
  Kpos : 0 ≤ K
  meas : ∀ f p, MeasurableSet {x | tag f x = p}
  rates : ∀ e, Measurable fun x => κ x e
  cap : ∀ f x e, k f x e ∈ Icc 0 K
  onEdge : ∀ f x, ∀ e ∈ enabled (tag f x), k f x e = κ x e ∧ 0 < κ x e
  offEdge : ∀ f x e, k f x e ≠ 0 → e ∈ enabled (tag f x)
  box : ∀ f t, 0 ≤ t → ∀ x i, u f t x i ∈ Icc 0 U
  grad : ∀ f t, 0 ≤ t → ∀ x i, 0 ≤ G f t x i
  target : ∀ f x i, 0 < q f x i
  localCompat : ∀ f t, 0 ≤ t → ∀ x, ∀ w : S → ℝ,
    ((∀ e ∈ enabled (tag f x), (∑ i, (α e i : ℝ)*w i) = ∑ i, (β e i : ℝ)*w i) ∧
      (∀ i ∈ mobile, w i = 0)) →
    w ⬝ᵥ (u f t x - q f x) = 0
  poincare : ∃ B : ℝ, 0 ≤ B ∧ ∀ f t, 0 < t →
    Integrable (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ →
    let v := fun x => ‖mobile.indicator (u f t x) -
      mobile.indicator (fun i => ∫ y, u f t y i ∂μ)‖^2
    Integrable v μ ∧ (∫ x, v x ∂μ) ≤ B * totalD μ α β r k u G f t


end
end SpatialMemory
