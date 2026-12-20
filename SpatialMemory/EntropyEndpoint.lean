module

public import SpatialMemory.EntropyLocal
public import SpatialMemory.EntropyFatou
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Filter Topology Selection
noncomputable section
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]

def cut (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem cut_pos (n) : 0 < cut n := by unfold cut; positivity

theorem cut_le (n) : cut n ≤ 1 := by
  unfold cut
  rw [div_le_one (by positivity : 0 < (n:ℝ)+1)]
  simp

theorem cut_limit : Tendsto cut atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem entropy_upper {r : S → ℝ} (hr : ∀ i, 0 < r i) (U : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : S → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ U) →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ‖entropy r (shift r u δ)‖ ≤ C := by
  have hc : IsCompact (Icc (0 : S → ℝ) (fun i => U+r i)) := isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (entropy_continuous hr).continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro u hp hu δ hd hd'
  apply le_trans _ (le_abs_self C)
  apply hC
  exact ⟨fun i => add_nonneg (hp i) (mul_nonneg hd (hr i).le),
    fun i => add_le_add (hu i) (mul_le_of_le_one_left (hr i).le hd')⟩

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {r : S → ℝ} {U : ℝ}

def shiftedH (μ : Measure Ω) (r : S → ℝ) (u : Ω → S → ℝ) (δ : ℝ) :=
  ∫ x, entropy r (shift r (u x) δ) ∂μ

theorem endpoint_limit (hr : ∀ i, 0 < r i) {u : Ω → S → ℝ} (hm : Measurable u)
    (hu : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i ∧ u x i ≤ U) :
    Tendsto (fun n => shiftedH μ r u (cut n)) atTop (𝓝 (∫ x, entropy r (u x) ∂μ)) := by
  obtain ⟨C,_,hC⟩ := entropy_upper hr U
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro n
    exact ((entropy_continuous hr).measurable.comp
      (show Measurable (fun x => shift r (u x) (cut n)) from
        Measurable.of_eval fun i => ((measurable_pi_apply i).comp hm).add measurable_const)).aestronglyMeasurable
  · intro n
    filter_upwards [hu] with x hx
    exact hC _ (fun i => (hx i).1) (fun i => (hx i).2) _ (cut_pos n).le (cut_le n)
  · apply Filter.Eventually.of_forall
    intro x
    refine (entropy_continuous hr).continuousAt.tendsto.comp (f := fun n => shift r (u x) (cut n)) ?_
    exact tendsto_pi_nhds.mpr fun i => by
      simpa [shift] using (cut_limit.mul_const (r i)).const_add (u x i)

end
end SpatialMemory

