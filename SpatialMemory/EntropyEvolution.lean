module

public import SpatialMemory.EntropyEndpoint

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Filter Topology Selection
noncomputable section
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]

def slab (μ : Measure Ω) (a b : ℝ) := (volume.restrict (Icc a b)).prod μ

/-- Input from the weak heat and ODE chain rule. The spatial density G is
d times the squared gradient, zero for an immobile species. Inputs are the
bounded representatives on active lists, with reference padding elsewhere. -/
structure EntropyEvolution (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (k : F → Ω → E → ℝ) (u G : F → ℝ → Ω → S → ℝ) (U B : ℝ) : Prop where
  refPos : ∀ i, 0 < r i
  meas : ∀ f t, 0 ≤ t → Measurable (u f t)
  box : ∀ f t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u f t x i ∧ u f t x i ≤ U
  interior : ∀ f a b, 0 ≤ a → a ≤ b → ∀ᵐ z ∂slab μ a b,
    (∀ i, 0 < u f z.1 z.2 i ∧ u f z.1 z.2 i ≤ U) ∧
    (∀ i, 0 ≤ G f z.1 z.2 i) ∧ (∀ e, 0 ≤ k f z.2 e ∧ k f z.2 e ≤ B) ∧
    Balance α β (k f z.2) r
  measurable : ∀ f a b, 0 ≤ a → a ≤ b → AEStronglyMeasurable
    (fun z : ℝ × Ω => diss α β r (k f z.2) (u f z.1 z.2) (G f z.1 z.2)) (slab μ a b)
  chain : ∀ f a b, 0 ≤ a → a ≤ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let g := fun z : ℝ × Ω => production α β r (k f z.2) (u f z.1 z.2) (G f z.1 z.2) δ
    Integrable g (slab μ a b) ∧
    (∫ z, g z ∂slab μ a b) = shiftedH μ r (u f a) δ - shiftedH μ r (u f b) δ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {k : F → Ω → E → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U B : ℝ}


theorem EntropyEvolution.dissipation (H : EntropyEvolution μ α β r k u G U B) (f : F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (totalD μ α β r k u G f) (Icc a b) volume ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), Integrable
      (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ) ∧
    (∫ t in Icc a b, totalD μ α β r k u G f t) ≤
      (∫ x, entropy r (u f a x) ∂μ) - (∫ x, entropy r (u f b x) ∂μ) := by
  let : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure (slab μ a b) := by unfold slab; infer_instance
  let g (δ : ℝ) (z : ℝ × Ω) := production α β r (k f z.2) (u f z.1 z.2) (G f z.1 z.2) δ
  let C := ∑ e, B * mono r (α e) * mono ((fun _ => U : S → ℝ) / r + 1) (β e)
  have hI := H.interior f a b ha hab
  have hc (n : ℕ) := H.chain f a b ha hab (cut n) (cut_pos n) (cut_le n)
  have hl (n : ℕ) : ∀ᵐ z ∂slab μ a b, -|C| ≤ g (cut n) z := by
    filter_upwards [hI] with z hz
    exact (neg_le_neg (le_abs_self C)).trans
      (production_lower H.refPos (fun i => (hz.1 i).1.le) hz.2.1 α β
        (fun e => (hz.2.2.1 e).1) (fun e => (hz.2.2.1 e).2)
        (fun i => (hz.1 i).2) (cut_pos n) (cut_le n))
  have hm : ∀ᵐ z ∂slab μ a b, Tendsto (fun n => g (cut n) z) atTop (𝓝 (g 0 z)) := by
    filter_upwards [hI] with z hz
    exact (production_continuous H.refPos (fun i => (hz.1 i).1)
      α β (k f z.2) (G f z.1 z.2)).tendsto.comp cut_limit
  have he (t) (ht : 0 ≤ t) := endpoint_limit H.refPos (H.meas f t ht) (H.box f t ht)
  have ht : Tendsto (fun n => ∫ z, g (cut n) z ∂slab μ a b) atTop
      (𝓝 ((∫ x, entropy r (u f a x) ∂μ) - (∫ x, entropy r (u f b x) ∂μ))) :=
    ((he a ha).sub (he b (ha.trans hab))).congr'
      (Eventually.of_forall fun n => (hc n).2.symm)
  obtain ⟨hi,hj⟩ := fatou_lower (abs_nonneg C) (fun n => (hc n).1)
    hl hm (H.measurable f a b ha hab) (by
      filter_upwards [hI] with z hz
      exact diss_nonneg H.refPos (fun e => (hz.2.2.1 e).1)
        (fun i => (hz.1 i).1.le) hz.2.1 α β) (by
      filter_upwards [hI] with z hz
      exact diss_le H.refPos (fun e => (hz.2.2.1 e).1)
        (fun i => (hz.1 i).1) hz.2.2.2 _) ht
  unfold slab at hi hj
  rw [integral_prod _ hi] at hj
  exact ⟨hi.integral_prod_left,hi.prod_right_ae,hj⟩

end
end SpatialMemory
