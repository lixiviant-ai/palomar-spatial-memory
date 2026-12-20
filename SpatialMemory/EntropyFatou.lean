module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpatialMemory

open MeasureTheory Set Filter Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem fatou_nonneg {f : ℕ → Ω → ℝ} {g D : Ω → ℝ} {R : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] f n)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hd : AEStronglyMeasurable D μ) (hD : 0 ≤ᵐ[μ] D) (he : D ≤ᵐ[μ] g)
    (hr : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 R)) :
    Integrable D μ ∧ (∫ x, D x ∂μ) ≤ R := by
  have hR := ge_of_tendsto' hr (fun i => integral_nonneg_of_ae (hp i))
  have h : (∫⁻ x, ENNReal.ofReal (D x) ∂μ) ≤ ENNReal.ofReal R := by
    let v := fun n x => ENNReal.ofReal (f n x)
    have hm (n : ℕ) : AEMeasurable (v n) μ := (hf n).aemeasurable.ennreal_ofReal
    have ht : Tendsto (fun n => ∫⁻ x, v n x ∂μ) atTop (𝓝 (ENNReal.ofReal R)) := by
      have heq (n : ℕ) : (∫⁻ x, v n x ∂μ) = ENNReal.ofReal (∫ x, f n x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hf n) (hp n)).symm
      simp_rw [heq]
      exact ENNReal.tendsto_ofReal hr
    refine le_trans ?_ ((lintegral_liminf_le' hm).trans_eq ht.liminf_eq)
    apply lintegral_mono_ae
    filter_upwards [hg,he] with x hx hle
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have hi : Integrable D μ := ⟨hd,(hasFiniteIntegral_iff_ofReal hD).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hD] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hR).mp h⟩

theorem fatou_lower [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g D : Ω → ℝ} {R C : ℝ}
    (hc : 0 ≤ C) (hf : ∀ n, Integrable (f n) μ) (hp : ∀ n, ∀ᵐ x ∂μ, -C ≤ f n x)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hd : AEStronglyMeasurable D μ) (hD : 0 ≤ᵐ[μ] D) (he : D ≤ᵐ[μ] g)
    (hr : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 R)) :
    Integrable D μ ∧ (∫ x, D x ∂μ) ≤ R := by
  let c : Ω → ℝ := fun _ => C
  have hi : Integrable c μ := integrable_const _
  have h1 (n) : 0 ≤ᵐ[μ] f n + c := by
    filter_upwards [hp n] with x hx
    exact neg_le_iff_add_nonneg.mp hx
  have h2 : ∀ᵐ x ∂μ, Tendsto (fun n => (f n+c) x) atTop (𝓝 ((g+c) x)) := by
    filter_upwards [hg] with x hx
    exact hx.add_const _
  have h3 : 0 ≤ᵐ[μ] D+c := by
    filter_upwards [hD] with x hx
    exact add_nonneg hx hc
  have h4 : D+c ≤ᵐ[μ] g+c := by
    filter_upwards [he] with x hx
    exact add_le_add hx le_rfl
  have h5 : Tendsto (fun n => ∫ x, (f n+c) x ∂μ) atTop (𝓝 (R+∫ x,c x ∂μ)) := by
    simp_rw [fun n => integral_add' (hf n) hi]
    exact hr.add_const _
  obtain ⟨hj,hl⟩ := fatou_nonneg (fun n => (hf n).add hi) h1 h2
    (hd.add hi.aestronglyMeasurable) h3 h4 h5
  have hk : Integrable D μ := by simpa using hj.sub hi
  rw [integral_add' hk hi] at hl
  exact ⟨hk,by linarith⟩
end
end SpatialMemory

