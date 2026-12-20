module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace SpatialMemory
open Real Set
noncomputable section
variable {S : Type*} [Fintype S]

/-- The relative entropy density, with the usual continuous value at zero. -/
def entropy (r v : S → ℝ) : ℝ :=
  ∑ i, (v i * Real.log (v i / r i) - v i + r i)

/-- A tangent test at a log-coordinate vector w. Inactive coordinates
may be padded with the reference concentration. -/
def excess (r w v : S → ℝ) : ℝ :=
  entropy r v - w ⬝ᵥ v + ∑ i, (r i * exp (w i) - r i)

theorem entropy_continuous {r : S → ℝ} (hr : ∀ i, 0 < r i) : Continuous (entropy r) := by
  have eq : entropy r = fun v => ∑ i, (v i * log (v i) - v i * log (r i) - v i + r i) := by
    ext v
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : v i = 0
    · simp [h]
    · rw [log_div h (hr i).ne',mul_sub]
  rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_mul_log.comp (continuous_apply i)).sub
      ((continuous_apply i).mul continuous_const)).sub (continuous_apply i)).add continuous_const

theorem excess_continuous {r : S → ℝ} (hr : ∀ i, 0 < r i) (w : S → ℝ) :
    Continuous (excess r w) := by
  unfold excess dotProduct
  exact ((entropy_continuous hr).sub (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i))).add continuous_const

theorem scalar_fenchel {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (w : ℝ) :
    w*x ≤ (x * log (x/r) - x + r) + (r*exp w - r) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    linarith [mul_pos hr (exp_pos w)]
  · have e : exp (w - log (x/r)) * x = r * exp w := by
      rw [exp_sub, exp_log (div_pos h hr)]
      field_simp
    have g := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w-log (x/r))) hx
    rw [e] at g
    linarith

theorem excess_nonneg {r v : S → ℝ} (hr : ∀ i, 0 < r i)
    (hv : ∀ i, 0 ≤ v i) (w : S → ℝ) : 0 ≤ excess r w v := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_fenchel (hr i) (hv i) (w i)
  rw [Finset.sum_add_distrib] at h
  unfold excess entropy dotProduct
  linarith

theorem excess_at_log {r v : S → ℝ} (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 < v i) :
    excess r (fun i => log (v i / r i)) v = 0 := by
  unfold excess entropy dotProduct
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [exp_log (div_pos (hv i) (hr i)), mul_div_cancel₀ _ (hr i).ne']
  ring

/-- Charge subtraction removes all dependence on the size of q from
the upper bound. No uniform ceiling on the family of targets is needed. -/
theorem charge_excess {r u q w b : S → ℝ} (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 ≤ q i)
    (cancel : (w-b) ⬝ᵥ (u-q) = 0) :
    entropy r u - entropy r q - b ⬝ᵥ (u-q) ≤ excess r w u := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at cancel
  have h := excess_nonneg hr hq w
  unfold excess at *
  rw [dotProduct_sub]
  linarith

end
end SpatialMemory
