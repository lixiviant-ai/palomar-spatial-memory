module
public import Mathlib

@[expose] public section
open Set Real
namespace SpatialMemory.R4
noncomputable section

variable {x S A : ℝ} {B z Y : ℝ → ℝ}

/-- One-sided scalar comparison using ordinary derivatives in the interior. -/
theorem resident_mono {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 1 S))
    (df : ∀ s ∈ Ioo 1 S, ∃ d, HasDerivAt f d s ∧ 0 ≤ d) :
    MonotoneOn f (Icc 1 S) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cf
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d,h,_⟩ := df s hs
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d,h,h'⟩ := df s hs
    exact h.deriv.symm ▸ h'

theorem resident_factor {f : ℝ → ℝ} (x : ℝ) (cf : ContinuousOn f (Icc 1 S))
    (df : ∀ s ∈ Ioo 1 S, ∃ d, HasDerivAt f d s ∧ 0 ≤ d + 4*s^3*x^4*f s) :
    MonotoneOn (fun s => exp ((s*x)^4) * f s) (Icc 1 S) := by
  apply resident_mono ((show Continuous (fun s => exp ((s*x)^4)) by fun_prop).continuousOn.mul cf)
  intro s hs
  obtain ⟨d,h,h'⟩ := df s hs
  have de : HasDerivAt (fun t => exp ((t*x)^4)) (exp ((s*x)^4)*(4*s^3*x^4)) s := by
    convert ((((hasDerivAt_id' s).mul_const x).pow 4).exp) using 1
    simp only [Pi.pow_apply]
    ring
  refine ⟨_,de.mul h,?_⟩
  convert mul_nonneg (exp_pos ((s*x)^4)).le h' using 1
  ring

/-- The catalyst has released at most a fixed fraction of its initial
mass wherever the local clock has not yet rung twice. -/
theorem catalyst_floor (hA : 0 < A) (hx : x ∈ Icc (0:ℝ) 1) (hS : 1 ≤ S)
    (init : z 1 = x^3) (cz : ContinuousOn z (Icc 1 S))
    (dz : ∀ s ∈ Ioo 1 S, HasDerivAt z (4*s^3*x^4*(B s^4/A^2 - z s)) s)
    (hs : (S*x)^4 ≤ 2) : x^3/9 ≤ z S := by
  have hv := resident_factor x cz (by
    intro s ht
    refine ⟨_,dz s ht,?_⟩
    have hp : 0 < s := lt_trans zero_lt_one ht.1
    rw [mul_sub,sub_add_cancel]
    positivity)
  have H := hv (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
  dsimp only at H
  rw [init] at H
  have hx0 := hx.1
  have e : exp ((S*x)^4) ≤ 9 := by
    apply (exp_le_exp.mpr hs).trans
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    have h : exp 1 ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)
    exact (mul_self_le_mul_self (exp_pos _).le h).trans (by norm_num)
  apply le_of_mul_le_mul_left _ (exp_pos ((S*x)^4))
  calc
    _ ≤ 9 * (x^3 / 9) := mul_le_mul_of_nonneg_right e (by positivity)
    _ = x^3 := by ring
    _ ≤ exp ((1*x)^4) * x^3 := le_mul_of_one_le_left (by positivity)
      (one_le_exp_iff.mpr (by positivity))
    _ ≤ _ := H

end
end SpatialMemory.R4
