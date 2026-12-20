module
public import R4.ResidentShield

@[expose] public section
open Set Real
namespace SpatialMemory.R4
noncomputable section

variable {x s S A : ℝ} {B z Y : ℝ → ℝ}

/-- The negative term of the supersolution supplies the forcing needed
to control regeneration of the catalyst by four copies of B. -/
theorem catalyst_ceiling (hA : 0 < A) (ha : A ≤ 1/10^30)
    (hx : x ∈ Icc (0:ℝ) 1) (hS : 1 ≤ S)
    (box : ∀ s ∈ Icc 1 S, B s ∈ Icc 0 (2*A/s^3))
    (init : z 1 = x^3) (cz : ContinuousOn z (Icc 1 S))
    (dz : ∀ s ∈ Ioo 1 S, HasDerivAt z (4*s^3*x^4*(B s^4/A^2 - z s)) s) :
    ∀ s ∈ Icc 1 S, z s ≤ 2*x^3/(denom x s)^2 := by
  have cs : ContinuousOn (shield A x) (Icc 1 S) := by
    intro s hs
    exact (shield_deriv A x (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt
  have H := resident_factor x (cs.sub cz) (by
    intro s hs
    refine ⟨_,(shield_deriv A x (zero_lt_one.trans hs.1)).sub (dz s hs),?_⟩
    simp only [Pi.sub_apply]
    linarith [shield_dominates hA ha hx hs.1.le (box s (Ioo_subset_Icc_self hs))])
  intro s hs
  have m := H (left_mem_Icc.mpr hS) hs hs.1
  have m0 : 0 ≤ exp ((1*x)^4) * (shield A x 1 - z 1) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (init.trans_le (shield_init hA ha hx)))
  have h : z s ≤ shield A x s := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (m0.trans m) (exp_pos _))
  exact h.trans (sub_le_self _ (by positivity))

theorem clock_decay (_hx : 0 ≤ x) (_hs : 0 ≤ s) :
    (1+s*x)^2 ≤ 16*(denom x s)^2 := by
  have h := denom_one x s
  have h1 : (1+s*x)^2 ≤ 2*(1+(s*x)^2) := by nlinarith [sq_nonneg (1-s*x)]
  have h2 : 2*(s*x)^2 ≤ 1+(s*x)^4 := by nlinarith [sq_nonneg (1-(s*x)^2)]
  have h3 : denom x s ≤ (denom x s)^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 16 by norm_num))
  unfold denom
  nlinarith [show 0 ≤ (s*x)^4 by positivity]

def reservoir (A x s : ℝ) := 512000*A*x^2 * (s*x/(1+s*x))

theorem reservoir_deriv (_hA : 0 < A) (hx : 0 ≤ x) (hs : 0 < s) :
    HasDerivAt (reservoir A x) (512000*A*x^3/(1+s*x)^2) s := by
  have h := (hasDerivAt_id' s).mul_const x
  convert (h.div (h.const_add 1) (by positivity)).const_mul (512000*A*x^2) using 1
  · rfl
  · field_simp
    ring

theorem reservoir_ceiling (hA : 0 < A) (hx : 0 ≤ x) (hS : 1 ≤ S)
    (box : ∀ s ∈ Icc 1 S, B s ≤ 2*A/s^3 ∧ 0 ≤ z s)
    (hc : ∀ s ∈ Icc 1 S, z s ≤ 2*x^3/(denom x s)^2)
    (init : Y 1 = 0) (cy : ContinuousOn Y (Icc 1 S))
    (dy : ∀ s ∈ Ioo 1 S, HasDerivAt Y (8000*s^3*z s*(B s - Y s^2)) s) :
    Y S ≤ 512000*A*x^2 := by
  have cr : ContinuousOn (reservoir A x) (Icc 1 S) := by
    intro s hs
    exact (reservoir_deriv hA hx (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt
  have H := resident_mono (cr.sub cy) (by
    intro s h
    have hs := zero_lt_one.trans h.1
    have h' := Ioo_subset_Icc_self h
    obtain ⟨hb,hz⟩ := box s h'
    refine ⟨_,(reservoir_deriv hA hx hs).sub (dy s h),sub_nonneg.mpr ?_⟩
    calc
      _ ≤ 8000*s^3*z s*(2*A/s^3) := by
        exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hb) (by positivity)
      _ = 16000*A*z s := by field_simp; ring
      _ ≤ 16000*A*(2*x^3/(denom x s)^2) := by gcongr; exact hc s h'
      _ = 512000*A*x^3/(16*(denom x s)^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (clock_decay hx hs.le))
  have m := H (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS) hS
  simp only [Pi.sub_apply,init,sub_zero] at m
  have hr : 0 ≤ reservoir A x 1 := by unfold reservoir; positivity
  refine (sub_nonneg.mp (hr.trans m)).trans ?_
  have hp := zero_lt_one.trans_le hS
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

end
end SpatialMemory.R4
