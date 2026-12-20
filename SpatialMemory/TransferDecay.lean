module

public import SpatialMemory.TransferSpatial

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset MeasureTheory Set

noncomputable section

private theorem decay {C : ℝ} {H B : ℝ → ℝ} (hc : 0 < C)
    (h0 : ContinuousOn H (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt H (-2 * B t) t)
    (hb : ∀ t, 0 < t → H t ≤ C * B t)
    {t : ℝ} (ht : 0 ≤ t) :
    H t ≤ Real.exp (-t / C)^2 * H 0 := by
  let F := fun r => Real.exp ((2/C)*r) * H r
  have hF (r : ℝ) (hr : r ∈ interior (Ici (0:ℝ))) :
      HasDerivAt F (Real.exp ((2/C)*r) * (2/C) * H r +
        Real.exp ((2/C)*r) * (-2 * B r)) r := by
    rw [interior_Ici] at hr
    simpa [F,Pi.mul_def] using (((hasDerivAt_id' r).const_mul (2/C)).exp.mul (hd r hr))
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ContinuousOn.mul (by fun_prop) h0
    · exact fun r hr => (hF r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hF r hr).deriv, mul_assoc, ← mul_add]
      rw [interior_Ici] at hr
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      rw [div_mul_eq_mul_div, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hc]
      linarith [hb r hr]
  have hf := hm (Set.self_mem_Ici) ht ht
  change Real.exp ((2/C)*t) * H t ≤ Real.exp ((2/C)*0) * H 0 at hf
  simp only [mul_zero, Real.exp_zero, one_mul] at hf
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((2/C)*t))
  rw [← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add,
    show 2 / C * t + (-t / C + -t / C) = 0 by ring, Real.exp_zero, one_mul]
  exact hf

variable {V E Ω : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]
  (G : Network V E) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Spatial transfer data with the weak energy identity for the physical flux.
The bound on fluctuations is Poincaré applied to the power deficits. -/
structure Flow (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ)
    (D : ℝ → ℝ) (q : ℕ) (A W : ℝ) : Prop where
  range : ∀ t, 0 ≤ t → ∀ x i, s t x i ∈ Icc (0:ℝ) 1
  reservoir : ∀ t, 0 ≤ t → ∀ x, s t x G.ground = 1
  measurable : ∀ t, 0 ≤ t → ∀ i, Measurable (fun x => s t x i)
  degree_le : ∀ x i, i ≠ G.ground → G.degree (w 0 x) i ≤ W
  initial : ∀ x e, 0 ≤ w 0 x e
  weights : ∀ e, Integrable (fun x => w 0 x e) μ
  growth : ∀ t, 0 < t → ∀ x e, w 0 x e ≤ w t x e
  balance : ∀ t, 0 < t → ∀ x, G.Balanced p (w t x)
  finite : ∀ t, 0 < t → Integrable (fun x => G.loss p (w t x) (s t x)) μ
  diffusion : ∀ t, 0 < t → 0 ≤ D t
  poincare : ∀ t, 0 < t → fluct μ (fun x => deficit q (s t x)) ≤ A * D t
  continuity : ContinuousOn (fun t => err μ (s t)) (Ici 0)
  energy : ∀ t, 0 < t → HasDerivAt (fun r => err μ (s r))
    (-2 * (D t + ∫ x, G.loss p (w t x) (s t x) ∂μ)) t

/-- RMS estimate of Theorem 5.3 with any certified grounded gap. -/
theorem rms {p : E → ℕ} {w : ℝ → Ω → E → ℝ} {s : ℝ → Ω → V → ℝ}
    {D : ℝ → ℝ} {q : ℕ} {α W g A : ℝ} (flow : G.Flow μ p w s D q A W)
    (ha : 0 < α) (hw : 0 ≤ W) (hgap : 0 < g)
    (hq : 0 < q) (hp : ∀ e, 0 < p e ∧ p e ≤ q)
    (hc : ∀ e, α ≤ (p e:ℝ) * ((p e:ℝ)+1) / ((q:ℝ)+1)^2)
    (hG : ∀ z : V → ℝ, z G.ground = 0 → g * ∑ i, z i ^ 2 ≤ G.form (avg μ (w 0)) z)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (err μ (s t)) ≤ Real.exp (-t / rateConst A W α g) * Real.sqrt (err μ (s 0)) := by
  have hc' : 0 < rateConst A W α g := lt_of_lt_of_le (by positivity : 0 < 2/(α*g))
    (le_max_right _ _)
  have h := decay (B := fun r => D r + ∫ x, G.loss p (w r x) (s r x) ∂μ)
    hc' flow.continuity flow.energy (fun r hr =>
      G.coercivity μ p (w 0) (w r) (s r) ha hw hgap (flow.diffusion r hr) hq hp hc
        (flow.balance r hr) flow.initial (flow.growth r hr) (flow.range r hr.le)
        (flow.measurable r hr.le) (flow.reservoir r hr.le) flow.degree_le flow.weights
        (flow.finite r hr) (flow.poincare r hr) hG) ht
  apply (Real.sqrt_le_sqrt h).trans
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

end
end SpatialMemory.Transfer.Network

