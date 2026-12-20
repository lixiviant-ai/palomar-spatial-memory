module
public import SpatialMemory.Strengthened

@[expose] public section
namespace SpatialMemory.Strength
open MeasureTheory Set Real
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Set Ω}

/-- On a probability vessel the energy splits exactly into variance and
squared mean. Integrating the elementary two-square estimate on G
controls the mean even when G occupies only a fraction of the vessel. -/
theorem observeCore (hG : MeasurableSet G) (f : Ω → ℝ)
    (hi : Integrable f μ) (h₂ : Integrable (fun x => f x ^ 2) μ) :
    let m := ∫ x, f x ∂μ
    let V := ∫ x, (f x-m)^2 ∂μ
    (∫ x, f x^2 ∂μ) = V+m^2 ∧
      μ.real G*m^2 ≤ 2*V + 2*(∫ x in G, f x^2 ∂μ) := by
  let m := ∫ x, f x ∂μ
  have hvar : Integrable (fun x => (f x-m)^2) μ ∧
      (∫ x, (f x-m)^2 ∂μ) = (∫ x, f x^2 ∂μ)-m^2 := by
    rw [show (fun x => (f x-m)^2) = fun x => f x^2-2*m*f x+m^2 by ext; ring]
    have h : Integrable (fun x => f x^2-2*m*f x) μ := h₂.sub (hi.const_mul _)
    refine ⟨h.add (integrable_const _),?_⟩
    rw [integral_add h (integrable_const (m^2)),
      integral_sub h₂ (hi.const_mul (2*m)),integral_const_mul,integral_const,probReal_univ,one_smul]
    change (∫ x, f x^2 ∂μ)-2*m*m+m^2 = _
    ring
  refine ⟨?_,?_⟩
  · change _ = (∫ x, (f x-m)^2 ∂μ)+m^2
    rw [hvar.2,sub_add_cancel]
  have h := setIntegral_mono_on (integrable_const (m^2))
    ((hvar.1.const_mul 2).add (h₂.const_mul 2)).integrableOn hG (fun x _ => by
      change m^2 ≤ 2*(f x-m)^2 + 2*f x^2
      linarith only [sq_nonneg (2*f x-m)])
  rw [setIntegral_const,smul_eq_mul,integral_add' (hvar.1.const_mul 2).integrableOn
    (h₂.const_mul 2).integrableOn,integral_const_mul,integral_const_mul] at h
  have hle := setIntegral_le_integral (s := G) hvar.1
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hle (by norm_num)) le_rfl)

/-- Twice the weighted energy of the mobile deviations. -/
def mobileEnergy (μ : Measure Ω) (w : I → ℝ) (v : ℝ → I → Ω → ℝ) (t : ℝ) :=
  ∑ i, w i*(∫ x, v t i x^2 ∂μ)

omit [IsProbabilityMeasure μ] in
private theorem integratedCore (hG : MeasurableSet G) [IsFiniteMeasure μ]
    {W α : ℝ} (hw : 0 < W) (ha : 0 < α) (w : I → ℝ) (h : ∀ i, w i ≤ W)
    (v R : I → Ω → ℝ) (h₂ : ∀ i, Integrable (fun x => v i x^2) μ)
    (hR : Integrable (fun x => ∑ i, w i*v i x*R i x) μ)
    (core : ∀ᵐ x ∂μ, (∑ i, w i*v i x*R i x) ≤ -α*G.indicator (fun y => ∑ i, v i y^2) x) :
    (∫ x, ∑ i, w i*v i x*R i x ∂μ) ≤
      -(α/W)*(∑ i, w i*(∫ x in G, v i x^2 ∂μ)) := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => h₂ i)
  have hu := integral_mono_ae hR ((hs.indicator hG).const_mul (-α)) core
  rw [integral_const_mul,integral_indicator hG,
    integral_finsetSum _ (fun i _ => (h₂ i).integrableOn)] at hu
  apply hu.trans
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ hw]
  exact mul_le_mul_of_nonneg_left (h i) ha.le

/-- An explicit common energy decay rate for diffusivities at least d,
weights at most W, core measure at least g and Poincaré constant P. -/
def coreRate (g d W α P : ℝ) :=
  min (2*d/((1+2/g)*P)) ((2*(α/W))/(2/g))

/-- Exponential recovery of the full vector in squared L². The two
analytic estimates supplied by the Neumann problem are the energy
identity and componentwise Poincaré. The reaction bound is pointwise. -/
theorem vectorCoreDecay {g d L W α P : ℝ} (hg : 0 < g) (hd : 0 < d)
    (hl : 0 < L) (hw : 0 < W) (ha : 0 < α) (hp : 0 < P)
    (hG : MeasurableSet G) (vol : g ≤ μ.real G)
    (w D : I → ℝ) (weight : ∀ i, w i ∈ Icc L W) (diff : ∀ i, d ≤ D i)
    (v R : ℝ → I → Ω → ℝ) (grad : ℝ → I → ℝ)
    (hi : ∀ t > 0, ∀ i, Integrable (v t i) μ)
    (h₂ : ∀ t > 0, ∀ i, Integrable (fun x => v t i x^2) μ)
    (hR : ∀ t > 0, Integrable (fun x => ∑ i, w i*v t i x*R t i x) μ)
    (core : ∀ t > 0, ∀ᵐ x ∂μ, (∑ i, w i*v t i x*R t i x) ≤
      -α*G.indicator (fun y => ∑ i, v t i y^2) x)
    (poincare : ∀ t > 0, ∀ i, (∫ x, (v t i x-(∫ y, v t i y ∂μ))^2 ∂μ) ≤ P*grad t i)
    (hc : ContinuousOn (mobileEnergy μ w v) (Ici 0))
    (energy : ∀ t > 0, HasDerivAt (mobileEnergy μ w v)
      (2*((∫ x, ∑ i, w i*v t i x*R t i x ∂μ) - ∑ i, D i*w i*grad t i)) t) :
    0 < coreRate g d W α P ∧
    ∀ t ≥ 0, (∑ i, ∫ x, v t i x^2 ∂μ) ≤
      (W/L)*(∑ i, ∫ x, v 0 i x^2 ∂μ)*exp (-(coreRate g d W α P)*t) := by
  let a := coreRate g d W α P
  have ap : 0 < a := by unfold a coreRate; positivity
  have had : a*((1+2/g)*P) ≤ 2*d := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hac : a*(2/g) ≤ 2*(α/W) := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have wn (i) : 0 ≤ w i := hl.le.trans (weight i).1
  have bound : ∀ t ≥ 0, mobileEnergy μ w v t ≤ mobileEnergy μ w v 0 * exp (-a*t) := by
    apply coreDecay hg (by positivity) (by positivity) hp ap had hac hc
    intro t ht
    let m := fun i => ∫ x, v t i x ∂μ
    let V := fun i => ∫ x, (v t i x-m i)^2 ∂μ
    let J := fun i => ∫ x in G, v t i x^2 ∂μ
    have obs (i) := observeCore hG _ (hi t ht i) (h₂ t ht i)
    have gn (i) : 0 ≤ grad t i := nonneg_of_mul_nonneg_right
      ((integral_nonneg fun _ => sq_nonneg _).trans (poincare t ht i)) hp
    refine ⟨_,∑ i, w i*grad t i,∑ i, w i*V i,∑ i, w i*m i^2,∑ i, w i*J i,
      Finset.sum_nonneg fun i _ => mul_nonneg (wn i) (gn i),
      Finset.sum_nonneg fun i _ => mul_nonneg (wn i) (integral_nonneg fun _ => sq_nonneg _),
      ?_,energy t ht,?_,?_,?_⟩
    · have h₁ := integratedCore hG hw ha w (fun i => (weight i).2) (v t) (R t)
        (h₂ t ht) (hR t ht) (core t ht)
      have h₂' : d*(∑ i, w i*grad t i) ≤ ∑ i, D i*w i*grad t i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (diff i) (wn i)) (gn i)
      unfold J
      linarith only [h₁,h₂']
    · unfold mobileEnergy
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [(obs i).1,mul_add]
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm P]
      exact mul_le_mul_of_nonneg_left (poincare t ht i) (wn i)
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := (mul_le_mul_of_nonneg_right vol (sq_nonneg (m i))).trans (obs i).2
    change g*m i^2 ≤ 2*V i+2*J i at h
    linarith only [mul_le_mul_of_nonneg_left h (wn i)]
  refine ⟨ap,?_⟩
  intro t ht
  have h1 : L*(∑ i, ∫ x, v t i x^2 ∂μ) ≤ mobileEnergy μ w v t := by
    unfold mobileEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (weight i).1
      (integral_nonneg fun _ => sq_nonneg _)
  have h2 : mobileEnergy μ w v 0 ≤ W*(∑ i, ∫ x, v 0 i x^2 ∂μ) := by
    unfold mobileEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (weight i).2
      (integral_nonneg fun _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hl
  apply (h1.trans (bound t ht)).trans
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  rw [← mul_assoc L,← mul_assoc L,mul_div_cancel₀ _ hl.ne']

end
end SpatialMemory.Strength
