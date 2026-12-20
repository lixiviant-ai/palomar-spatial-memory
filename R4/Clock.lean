module
public import Mathlib

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

open Real
def clock (A t : ℝ) := √(√(1+A^2*t))
def unclock (A s : ℝ) := (s^4-1)/A^2

theorem clock_one {A t : ℝ} (ht : 0 ≤ t) : 1 ≤ clock A t := by
  have h : 1 ≤ 1+A^2*t := le_add_of_nonneg_right (by positivity)
  exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h)

theorem clock_pow {A t : ℝ} (ht : 0 ≤ t) : clock A t ^ 4 = 1 + A^2*t := by
  rw [clock,show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem clock_unclock {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : clock A (unclock A s) = s := by
  have hp := zero_lt_one.trans_le hs
  rw [clock,unclock,mul_div_cancel₀ _ (by positivity : A^2 ≠ 0),show 1+(s^4-1) = s^4 by ring,
    show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hp.le]

theorem unclock_clock {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) : unclock A (clock A t) = t := by
  rw [unclock,clock_pow ht]
  field_simp
  ring

theorem clock_cont (A : ℝ) : Continuous (clock A) := by unfold clock; fun_prop

theorem clock_deriv {A t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (clock A) (A^2 / (4 * (clock A t)^3)) t := by
  have h := (((hasDerivAt_id' t).const_mul (A^2)).const_add 1)
  have h' := h.sqrt (by positivity)
  unfold clock
  rw [show A^2/(4*√(√(1+A^2*t))^3) = A^2*1/(2*√(1+A^2*t))/(2*√(√(1+A^2*t))) by
    rw [pow_succ (√(√(1+A^2*t))) 2, Real.sq_sqrt (by positivity)]
    ring]
  exact h'.sqrt (by positivity)

end
end SpatialMemory.R4
