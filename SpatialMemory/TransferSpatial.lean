module

public import SpatialMemory.TransferEnergy

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset MeasureTheory

noncomputable section

variable {V E Ω : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω] (G : Network V E)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Mean of each component. -/
def avg {I : Type} (v : Ω → I → ℝ) (i : I) : ℝ := ∫ x, v x i ∂μ

/-- Integrated sum of squared deviations. -/
def err (s : Ω → V → ℝ) : ℝ := ∫ x, ∑ i, (1-s x i)^2 ∂μ

/-- Total spatial fluctuation around the componentwise mean. -/
def fluct (v : Ω → V → ℝ) : ℝ :=
  ∫ x, ∑ i, (avg μ v i - v x i)^2 ∂μ

omit [Fintype V] in
/-- The common-power field dominates the original deviation for q at least one. -/
theorem deficit_controls {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    {q : ℕ} (hq : 0 < q) (i : V) :
    1 - s i ≤ deficit q s i ∧ deficit q s i ≤ 1 := by
  have hr : Real.sqrt (s i) ≤ 1 := by simpa using Real.sqrt_le_sqrt (hs i).2
  have hl : Real.sqrt (s i) ^ (q+1) ≤ Real.sqrt (s i) ^ 2 :=
    pow_le_pow_of_le_one (Real.sqrt_nonneg _) hr (by omega)
  rw [Real.sq_sqrt (hs i).1] at hl
  exact ⟨sub_le_sub_left hl _, sub_le_self _ (by positivity)⟩

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem form_avg (w : Ω → E → ℝ) (hw : ∀ e, Integrable (fun x => w x e) μ)
    (z : V → ℝ) : G.form (avg μ w) z = ∫ x, G.form (w x) z ∂μ := by
  unfold form avg
  rw [integral_finsetSum _ (fun e _ => (hw e).mul_const ((z (G.src e)-z (G.dst e))^2))]
  simp_rw [integral_mul_const]

theorem variance_bound (s : Ω → V → ℝ) (hs : ∀ x i, s x i ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (fun x => s x i)) {q : ℕ} (hq : 0 < q) :
    let v := fun x => deficit q (s x)
    Integrable (fun x => ∑ i, (avg μ v i - v x i)^2) μ ∧
    err μ s ≤ fluct μ v + ∑ i, (avg μ v i)^2 := by
  let v := fun x => deficit q (s x)
  have hi (i : V) : Integrable (fun x => v x i) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · exact (measurable_const.sub ((hm i).sqrt.pow_const (q+1))).aestronglyMeasurable
    · obtain ⟨hl,hu⟩ := deficit_controls (hs x) hq i
      rw [Real.norm_eq_abs, abs_of_nonneg ((sub_nonneg.mpr (hs x i).2).trans hl)]
      exact hu
  have hi2 (i : V) : Integrable (fun x => v x i ^ 2) μ := by
    refine Integrable.of_bound ((hi i).aestronglyMeasurable.pow 2) 1
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨hl,hu⟩ := deficit_controls (hs x) hq i
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ ((sub_nonneg.mpr (hs x i).2).trans hl) hu
  have hsq (i : V) : Integrable (fun x => (avg μ v i - v x i)^2) μ := by
    simp_rw [sub_sq]
    exact ((integrable_const _).sub ((hi i).const_mul _)).add (hi2 i)
  have he (i : V) : Integrable (fun x => (1-s x i)^2) μ := by
    refine Integrable.of_bound ((measurable_const.sub (hm i)).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (sub_nonneg.mpr (hs x i).2) (sub_le_self _ (hs x i).1)
  refine ⟨integrable_finsetSum _ (fun i _ => hsq i), ?_⟩
  change err μ s ≤ fluct μ v + ∑ i, (avg μ v i)^2
  unfold err fluct
  rw [integral_finsetSum _ (fun i _ => he i), integral_finsetSum _ (fun i _ => hsq i),
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (integral_mono (he i) (hi2 i) (fun x =>
    pow_le_pow_left₀ (sub_nonneg.mpr (hs x i).2) (deficit_controls (hs x) hq i).1 2)).trans ?_
  simp_rw [sub_sq]
  have hii : Integrable (fun x => avg μ v i ^ 2 - 2 * avg μ v i * v x i) μ :=
    (integrable_const _).sub ((hi i).const_mul _)
  rw [integral_add hii (hi2 i),
    integral_sub (integrable_const _) ((hi i).const_mul _), integral_const, integral_const_mul]
  simp [avg]
  linarith

omit [IsProbabilityMeasure μ] in
/-- Compensation of the mean by reactions and diffusion in a probability vessel. -/
theorem integrated_comparison (p : E → ℕ) (w₀ w : Ω → E → ℝ) (s : Ω → V → ℝ)
    {q : ℕ} {α W : ℝ} (ha : 0 < α)
    (hp : ∀ e, 0 < p e ∧ p e ≤ q)
    (hc : ∀ e, α ≤ (p e:ℝ) * ((p e:ℝ)+1) / ((q:ℝ)+1)^2)
    (hw : ∀ x, G.Balanced p (w x)) (hn : ∀ x e, 0 ≤ w₀ x e)
    (hle : ∀ x e, w₀ x e ≤ w x e)
    (hs : ∀ x i, s x i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, s x G.ground = 1)
    (hd : ∀ x i, i ≠ G.ground → G.degree (w₀ x) i ≤ W)
    (hi : ∀ e, Integrable (fun x => w₀ x e) μ)
    (hl : Integrable (fun x => G.loss p (w x) (s x)) μ)
    (hv : Integrable (fun x => ∑ i, (avg μ (fun y => deficit q (s y)) i - deficit q (s x) i)^2) μ) :
    let v := fun x => deficit q (s x)
    G.form (avg μ w₀) (avg μ v) ≤
      (2 / α) * (∫ x, G.loss p (w x) (s x) ∂μ) + (4 * W) * fluct μ v := by
  let v := fun x => deficit q (s x)
  let z := avg μ v
  have hg' : z G.ground = 0 := by simp [z,avg,v,deficit,hg]
  have hfg : Integrable (fun x => G.form (w₀ x) z) μ :=
    integrable_finsetSum _ (fun e _ => (hi e).mul_const ((z (G.src e)-z (G.dst e))^2))
  dsimp only
  rw [G.form_avg μ w₀ hi]
  unfold fluct
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hl.const_mul _) (hv.const_mul _)]
  apply integral_mono hfg ((hl.const_mul _).add (hv.const_mul _))
  intro x
  have hk := G.form_le_loss ha hp hc (hw x) (hn x) (hle x) (hs x)
  have hg₁ : z G.ground = v x G.ground := by simp [hg', v, deficit, hg]
  refine (G.compare_form (hn x) (hd x) z (v x) hg₁).trans (add_le_add_left ?_ _)
  dsimp only
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  change 2 * G.form (w₀ x) (deficit q (s x)) * α ≤ _
  linarith

/-- The rate constant for the grounded kinetic and spatial dissipation bound. -/
def rateConst (A W α g : ℝ) : ℝ := max (A * (1 + 4*W/g)) (2/(α*g))

/-- Estimate for a spatial snapshot. The only diffusion input is a Poincaré
bound on the power deficits. Any positive lower bound g on the grounded
quadratic form is admissible, including the sharp gap or the cut bound. -/
theorem coercivity (p : E → ℕ) (w₀ w : Ω → E → ℝ) (s : Ω → V → ℝ)
    {q : ℕ} {α W g A D : ℝ} (ha : 0 < α) (hw' : 0 ≤ W) (hgap : 0 < g) (hD : 0 ≤ D)
    (hq : 0 < q) (hp : ∀ e, 0 < p e ∧ p e ≤ q)
    (hc : ∀ e, α ≤ (p e:ℝ) * ((p e:ℝ)+1) / ((q:ℝ)+1)^2)
    (hw : ∀ x, G.Balanced p (w x)) (hn : ∀ x e, 0 ≤ w₀ x e)
    (hle : ∀ x e, w₀ x e ≤ w x e)
    (hs : ∀ x i, s x i ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (fun x => s x i))
    (hg : ∀ x, s x G.ground = 1)
    (hd : ∀ x i, i ≠ G.ground → G.degree (w₀ x) i ≤ W)
    (hi : ∀ e, Integrable (fun x => w₀ x e) μ)
    (hl : Integrable (fun x => G.loss p (w x) (s x)) μ)
    (hP : fluct μ (fun x => deficit q (s x)) ≤ A * D)
    (hG : ∀ z : V → ℝ, z G.ground = 0 → g * ∑ i, z i ^ 2 ≤ G.form (avg μ w₀) z) :
    err μ s ≤ rateConst A W α g * (D + ∫ x, G.loss p (w x) (s x) ∂μ) := by
  let v := fun x => deficit q (s x)
  let H := ∫ x, G.loss p (w x) (s x) ∂μ
  have hH : 0 ≤ H := by
    apply integral_nonneg
    intro x
    have hf : 0 ≤ G.form (w₀ x) (deficit q (s x)) :=
      sum_nonneg fun e _ => mul_nonneg (hn x e) (sq_nonneg _)
    exact (mul_nonneg ha.le hf).trans (G.form_le_loss ha hp hc (hw x) (hn x) (hle x) (hs x))
  obtain ⟨hv,herr⟩ := variance_bound μ s hs hm hq
  have hb := (hG (avg μ v) (by simp [avg,v,deficit,hg])).trans
    (G.integrated_comparison μ p w₀ w s ha hp hc hw hn hle hs hg hd hi hl hv)
  have hb' : (∑ i, avg μ v i ^ 2) ≤ ((2 / α) * H + (4 * W) * fluct μ v) / g := by
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm]
    exact hb
  change fluct μ v ≤ _ at hP
  calc
    _ ≤ fluct μ v + (((2 / α) * H + (4 * W) * fluct μ v) / g) :=
      herr.trans (add_le_add_right hb' _)
    _ = fluct μ v * (1+4*W/g) + 2/(α*g) * H := by ring
    _ ≤ A * D * (1+4*W/g) + 2/(α*g) * H :=
      add_le_add_left (mul_le_mul_of_nonneg_right hP (by positivity)) _
    _ = A * (1+4*W/g) * D + 2/(α*g) * H := by ring
    _ ≤ _ := by
      rw [mul_add (rateConst A W α g)]
      unfold rateConst
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)

end
end SpatialMemory.Transfer.Network

