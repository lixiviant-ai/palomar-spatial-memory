module
public import SpatialMemory.Network
public import SpatialMemory.Timeline
public import SpatialMemory.Gain

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Selection Cells
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
    {μ : Measure Ω}
    {α β : E → S → ℕ} {r : S → ℝ} {enabled : P → Set E} {mobile : Set S}

omit [Fintype P] in
theorem residual (hr : ∀ i, 0 < r i) {p : P} {k : E → ℝ}
    {m v g : S → ℝ} (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ e, 0 ≤ k e) {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ)
    (hk' : ∀ e ∈ enabled p, b ≤ k e)
    (h : δ ≤ (network α β r hr enabled mobile).loss p m v) :
    min ((δ/2)^2) (b*(δ/2)) ≤ ‖mobile.indicator v - m‖^2 + diss α β r k v g := by
  have hz := diss_nonneg hr hk hv hg α β
  rcases le_total (δ/2) ‖mobile.indicator v - m‖ with H|H
  · exact (min_le_left _ _).trans (by nlinarith)
  apply (min_le_right _ _).trans
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => div_nonneg (hg i) (hv i))
  change δ ≤ ‖mobile.indicator v - m‖ + ∑ e, edgeD α β r (flag (enabled p)) v e at h
  apply (mul_le_mul_of_nonneg_left (show δ/2 ≤ ∑ e, edgeD α β r (flag (enabled p)) v e by linarith) hb.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold edgeD
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (mono_positive hr _).le
  by_cases he : e ∈ enabled p
  · simpa [flag,he] using hk' e he
  · simpa [flag,he] using hk e

open Classical in
def safeCost (μ : Measure Ω) (d : Ω → ℝ) : ℝ :=
  if Integrable d μ then ∫ x, d x ∂μ else 1

theorem safe_budget {H : F → ℝ → ℝ} {d : F → ℝ → Ω → ℝ}
    (h : Budget H (fun f t => ∫ x, d f t x ∂μ))
    (hi : ∀ f a b, 0 < a → a ≤ b → ∀ᵐ t ∂volume.restrict (Icc a b), Integrable (d f t) μ) :
    Budget H (fun f t => safeCost μ (d f t)) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨h.decreasing,B,hB,?_⟩
  intro f a b ha hab
  have eq : (fun t => safeCost μ (d f t)) =ᵐ[volume.restrict (Icc a b)]
      fun t => ∫ x, d f t x ∂μ := by
    filter_upwards [hi f a b ha hab] with t ht
    simp [safeCost, ht]
  obtain ⟨h₁,h₂⟩ := hb f a b ha hab
  exact ⟨h₁.congr eq.symm,(integral_congr_ae eq).le.trans h₂⟩

theorem rare_residual {d v : Ω → ℝ} {B z η : ℝ} (hb : 0 ≤ B) (hz : 0 < z) (_he : 0 < η)
    (hd : ∀ x, 0 ≤ d x) (hv : ∀ x, 0 ≤ v x)
    (hi : Integrable v μ) (hp : (∫ x, v x ∂μ) ≤ B * ∫ x, d x ∂μ)
    (hc : safeCost μ d < min 1 (z*η/(B+1))) :
    μ.real {x | z ≤ v x + d x} < η := by
  have h : Integrable d μ := by
    by_contra hh
    simp [safeCost,hh] at hc
  rw [safeCost, ite_eq_left h] at hc
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x =>
    add_nonneg (hv x) (hd x)) (hi.add h) z
  rw [integral_add hi h] at h1
  apply lt_of_mul_lt_mul_left _ hz.le
  linarith [(lt_div_iff₀ (by linarith : 0 < B+1)).mp (lt_min_iff.mp hc).2]

end
end SpatialMemory
