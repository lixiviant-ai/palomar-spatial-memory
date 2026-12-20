module

public import SpatialMemory.TransferLogistic

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset MeasureTheory Set SpatialMemory.Catalyst
noncomputable section

variable {V E Ω F L K : Type} [Fintype V] [Fintype E] [Fintype K]
  [MeasurableSpace Ω] (G : Network V E) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Analytic inputs for the mass and quadratic weak tests of a trajectory
and spatial Poincaré applied to the power deficit. -/
structure WeakTests (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ)
    (D : ℝ → ℝ) (q : ℕ) (A : ℝ) : Prop where
  range : ∀ t, 0 ≤ t → ∀ x i, s t x i ∈ Icc (0:ℝ) 1
  reservoir : ∀ t, 0 ≤ t → ∀ x, s t x G.ground = 1
  measurable : ∀ t, 0 ≤ t → ∀ i, Measurable (fun x => s t x i)
  finite : ∀ t, 0 < t → Integrable (fun x => G.loss p (w t x) (s t x)) μ
  diffusion : ∀ t, 0 < t → 0 ≤ D t
  poincare : ∀ t, 0 < t → fluct μ (fun x => deficit q (s t x)) ≤ A * D t
  continuity : ContinuousOn (fun t => err μ (s t)) (Ici 0)
  energy : ∀ t, 0 < t → HasDerivAt (fun r => err μ (s r))
    (-2 * (D t + ∫ x, G.loss p (w t x) (s t x) ∂μ)) t
  mass : G.MassLaw μ p w s

/-- Uniform recovery for a family with literal logistic catalyst weights,
allowing an initially empty mobile profile for each catalyst preparation. -/
theorem logistic_recovery [Nonempty E] (hnv : 1 < Fintype.card V)
    (layer : E → L) (m : L → K → ℕ) (γ : K → ℝ) (p : L → ℕ)
    (J : Ω → E → ℝ) (c : F → Ω → K → ℝ)
    (s : F → ℝ → Ω → V → ℝ) (D : F → ℝ → ℝ)
    {q : ℕ} {α W A Γ : ℝ} (ha : 0 < α) (hw : 0 ≤ W) (hg : 0 ≤ Γ)
    (hq : 0 < q) (hp : ∀ l, 0 < p l ∧ p l ≤ q)
    (hc : ∀ l, α ≤ (p l:ℝ) * ((p l:ℝ)+1) / ((q:ℝ)+1)^2)
    (hγ : ∀ a, 0 ≤ γ a) (hΓ : ∀ l, (∑ a, m l a * γ a) ≤ Γ)
    (hJ : ∀ x e, 0 ≤ J x e) (hm : ∀ e, Measurable (fun x => J x e))
    (hb : ∀ x (b : L → V → ℝ), (∑ e, J x e * (b (layer e) (G.dst e) -
      b (layer e) (G.src e))) = 0)
    (hseed : ∀ f x a, c f x a ∈ Icc (0:ℝ) 1)
    (hcm : ∀ f a, Measurable (fun x => c f x a))
    (hd : ∀ f x i, i ≠ G.ground → G.degree (weight layer m γ J (c f) 0 x) i ≤ W)
    (hi : ∀ f e, Integrable (fun x => weight layer m γ J (c f) 0 x e) μ)
    (tests : ∀ f, G.WeakTests μ (p ∘ layer) (weight layer m γ J (c f)) (s f) (D f) q A)
    (hempty : ∀ f, ∃ j, c j = c f ∧ ∀ i, i ≠ G.ground → ∀ x, s j 0 x i = 0) :
    Recovery μ s ↔ ∃ χ : ℝ, 0 < χ ∧ ∀ f, G.Cuts (avg μ (weight layer m γ J (c f) 0)) χ := by
  let w := fun f => weight layer m γ J (c f)
  have hn (f : F) (x : Ω) (l : L) : 0 ≤ load m γ (c f x) 0 l := by
    simp only [load,initial]
    exact Finset.prod_nonneg fun a _ => pow_nonneg (hseed f x a).1 _
  have flow (f : F) : G.Flow μ (p ∘ layer) (w f) (s f) (D f) q A W := by
    let h := tests f
    exact ⟨h.range,h.reservoir,h.measurable,hd f,
      fun x e => mul_nonneg (hJ _ _) (hn f x (layer e)),hi f,
      fun t ht x e => mul_le_mul_of_nonneg_left
        (load_bounds m hγ (hseed f x) ht.le (layer e)).1 (hJ _ _),
      fun t _ x => G.weight_balance layer m γ p J (c f) t x (hb x),
      h.finite,h.diffusion,h.poincare,h.continuity,h.energy⟩
  refine G.recovery_iff_cuts μ hnv ha hw hq (fun e => hp (layer e))
    (fun e => hc (layer e)) flow (fun f => (tests f).mass) ?_ ?_
    (fun f t _ => weight_measurable layer m γ hm (hcm f) t)
  · intro f
    obtain ⟨j,hj,hzero⟩ := hempty f
    exact ⟨j,by simp [hj],hzero⟩
  · intro T _
    refine ⟨Real.exp (Γ*T), Real.exp_pos _, ?_⟩
    intro f t ht htT x e
    have hl := (load_bounds m hγ (hseed f x) ht.le (layer e)).2
    have hex := Real.exp_le_exp.mpr (mul_le_mul (hΓ (layer e)) htT.le ht.le hg)
    unfold weight
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_right hex (hn f x (layer e)))) (hJ _ _)

end
end SpatialMemory.Transfer.Network

