module

public import SpatialMemory.TransferRecovery
public import SpatialMemory.Catalyst

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset MeasureTheory Set SpatialMemory.Catalyst
noncomputable section

theorem logistic_comparison {γ t x : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    logistic γ t x ∈ Icc x (Real.exp (γ*t)*x) := by
  have hd := denom_pos hx γ t
  have he := Real.exp_le_one_iff.mpr (show -γ*t ≤ 0 by nlinarith)
  have he' := Real.one_le_exp_iff.mpr (mul_nonneg hγ ht)
  have hx0 := hx.1
  have hx1 := hx.2
  constructor
  · rw [logistic,le_div_iff₀ hd]
    have h : x+(1-x)*Real.exp (-γ*t) ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right hx0 h
  · rw [logistic,div_le_iff₀ hd, neg_mul, Real.exp_neg]
    have hid : Real.exp (γ*t)*x*((1-x)*(Real.exp (γ*t))⁻¹) = x*(1-x) := by
      field_simp
    rw [mul_add,hid]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sq_nonneg x)]

variable {V E Ω F L K : Type} [Fintype V] [Fintype E] [Fintype K]
  [MeasurableSpace Ω] (G : Network V E) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Catalyst monomial for a layer. -/
def load (m : L → K → ℕ) (γ u : K → ℝ) (t : ℝ) (l : L) : ℝ :=
  ∏ a, logistic (γ a) t (u a) ^ m l a

/-- Catalyzed spatial rate on a directed edge. -/
def weight (layer : E → L) (m : L → K → ℕ) (γ : K → ℝ) (J : Ω → E → ℝ)
    (c : Ω → K → ℝ) (t : ℝ) (x : Ω) (e : E) : ℝ :=
  J x e * load m γ (c x) t (layer e)

theorem load_bounds (m : L → K → ℕ) {γ u : K → ℝ} (hγ : ∀ a, 0 ≤ γ a)
    (hu : ∀ a, u a ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (l : L) :
    load m γ u t l ∈ Icc (load m γ u 0 l)
      (Real.exp ((∑ a, m l a * γ a)*t) * load m γ u 0 l) := by
  simp only [load, initial, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib,
    Set.mem_Icc]
  constructor
  · exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg (hu a).1 _)
      (fun a _ => pow_le_pow_left₀ (hu a).1 (logistic_comparison (hγ a) ht (hu a)).1 _)
  · apply Finset.prod_le_prod₀ (fun a _ => pow_nonneg (logistic_bounds (hu a) _ _).1 _)
    intro a _
    rw [mul_assoc,Real.exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ (logistic_bounds (hu a) _ _).1
      (logistic_comparison (hγ a) ht (hu a)).2 _

omit [Fintype V] [MeasurableSpace Ω] in
theorem weight_balance (layer : E → L) (m : L → K → ℕ) (γ : K → ℝ) (p : L → ℕ)
    (J : Ω → E → ℝ) (c : Ω → K → ℝ) (t : ℝ) (x : Ω)
    (hb : ∀ b : L → V → ℝ, (∑ e, J x e * (b (layer e) (G.dst e) -
      b (layer e) (G.src e))) = 0) :
    G.Balanced (p ∘ layer) (weight layer m γ J c t x) := by
  intro b
  simpa only [weight, Function.comp_apply, ← mul_sub, mul_assoc] using
    hb (fun l i => load m γ (c x) t l * b (p l) i)

omit [Fintype E] in
theorem weight_measurable (layer : E → L) (m : L → K → ℕ) (γ : K → ℝ)
    {J : Ω → E → ℝ} {c : Ω → K → ℝ}
    (hJ : ∀ e, Measurable (fun x => J x e)) (hc : ∀ a, Measurable (fun x => c x a))
    (t : ℝ) (e : E) : Measurable (fun x => weight layer m γ J c t x e) := by
  apply (hJ e).mul
  unfold load
  apply Finset.measurable_fun_prod
  intro a _
  unfold logistic
  fun_prop

end
end SpatialMemory.Transfer.Network

