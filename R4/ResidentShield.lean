module
public import R4.ResidentComparison

@[expose] public section
open Set Real
namespace SpatialMemory.R4
noncomputable section

variable {x s S A : ℝ} {B z Y : ℝ → ℝ}

def denom (x s : ℝ) := 1 + (s*x)^4 / 4
def shield (A x s : ℝ) := 2*x^3/(denom x s)^2 - 10*A^2*x^4/s^8

theorem denom_one (x s : ℝ) : 1 ≤ denom x s := le_add_of_nonneg_right (by positivity)

theorem shield_init (hA : 0 < A) (ha : A ≤ 1/10^30) (hx : x ∈ Icc (0:ℝ) 1) :
    x^3 ≤ shield A x 1 := by
  have hp := hx.1
  have hd : denom x 1 ≤ 5/4 := by
    unfold denom
    rw [one_mul]
    linarith [pow_le_one₀ hp hx.2 (n := 4)]
  have h1 : 2*x^3/(5/4)^2 ≤ 2*x^3/(denom x 1)^2 := by
    have hd' := zero_lt_one.trans_le (denom_one x 1)
    gcongr
  have h2 : 10*A^2*x^4 ≤ 10*(1/10)^2*x^3 := by
    have hA' : A ≤ 1/10 := ha.trans (by norm_num)
    have h4 : x^4 ≤ x^3 := pow_le_pow_of_le_one hp hx.2 (by decide)
    gcongr
  unfold shield
  rw [one_pow,div_one]
  have hn : 0 ≤ x^3 := by positivity
  linear_combination h1 + h2 + (9/50)*hn

theorem shield_deriv (A x : ℝ) (h : 0 < s) :
    HasDerivAt (shield A x)
      (-(4*x^7*s^3)/(denom x s)^3 + 80*A^2*x^4/s^9) s := by
  have hd := zero_lt_one.trans_le (denom_one x s)
  have d : HasDerivAt (denom x) (s^3*x^4) s := by
    convert (((((hasDerivAt_id' s).mul_const x).pow 4).div_const 4).const_add 1) using 1
    · rfl
    · ring
  convert ((hasDerivAt_const s (2*x^3)).div (d.pow 2) (by simp only [Pi.pow_apply]; positivity)).sub
    ((hasDerivAt_const s (10*A^2*x^4)).div ((hasDerivAt_id' s).pow 8) (by simp only [Pi.pow_apply]; positivity)) using 1
  · rfl
  · simp only [Pi.pow_apply]
    field_simp
    ring

theorem shield_dominates (hA : 0 < A) (ha : A ≤ 1/10^30) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : 1 ≤ s) {b : ℝ} (hb : b ∈ Icc 0 (2*A/s^3)) :
    4*s^3*x^4*(b^4/A^2 - shield A x s) ≤
      -(4*x^7*s^3)/(denom x s)^3 + 80*A^2*x^4/s^9 := by
  have h0 := zero_lt_one.trans_le hs
  have hx0 := hx.1
  have hd := zero_lt_one.trans_le (denom_one x s)
  have h1 : 4*s^3*x^4*(b^4/A^2) ≤ 64*A^2*x^4/s^9 := by
    have hb0 := hb.1
    have hbu := hb.2
    calc
      _ ≤ 4*s^3*x^4*((2*A/s^3)^4/A^2) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : 4*x^7*s^3/(denom x s)^3 ≤ 4*x^7*s^3/(denom x s)^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_right₀ (denom_one x s) (by decide)
  have h3 : 40*A^2*x^8/s^5 ≤ 4*x^7*s^3/(denom x s)^2 := by
    have hA' : A ≤ 1/10 := ha.trans (by norm_num)
    have hx' : x^8 ≤ x^7 := pow_le_pow_of_le_one hx0 hx.2 (by decide)
    have hd' : denom x s ≤ 2*s^4 := by
      have hv : (s*x)^4 ≤ s^4 := pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right h0.le hx.2) 4
      unfold denom
      linarith [one_le_pow₀ hs (n := 4)]
    calc
      _ ≤ 40*(1/10)^2*x^7/s^5 := by gcongr
      _ ≤ 4*x^7*s^3/(2*s^4)^2 := by field_simp; nlinarith [show 0 ≤ x^7 by positivity]
      _ ≤ _ := by gcongr
  have eq : 4*s^3*x^4*(b^4/A^2 - shield A x s) =
      4*s^3*x^4*(b^4/A^2) - 2*(4*x^7*s^3/(denom x s)^2) + 40*A^2*x^8/s^5 := by
    unfold shield
    field_simp
    ring
  rw [eq,neg_div]
  have hn : 0 ≤ A^2*x^4/s^9 := by positivity
  linear_combination h1 + h2 + h3 + 16*hn

end
end SpatialMemory.R4
