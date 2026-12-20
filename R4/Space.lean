module

public import R4.SpaceDeriv

@[expose] public section
namespace SpatialMemory.R4
open Set
noncomputable section
variable {A s x z : ℝ}

private theorem φ_upper (hs : 1 ≤ s) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ φ (s*x) ∧ φ (s*x) ≤ s := by
  have hp : 0 < s := by linarith
  have h0 := hx.1
  unfold φ
  refine ⟨by positivity, le_trans ?_ (mul_le_of_le_one_right hp.le hx.2)⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_nonneg hp.le hx.1]

private theorem small (hA : 0 < A) (hsmall : A ≤ 1/10^30) :
    16*A^2 ≤ 1 := by
  have h : A ≤ 1/4 := by linarith
  nlinarith

private theorem W_pair (hA : 0 < A) (hsmall : A ≤ 1/10^30) (hs : 1 ≤ s)
    (hx : x ∈ Icc (0:ℝ) 1) : A/(2*s^3) < W A s x ∧ W A s x ≤ 2*A/s^3 := by
  have hp : 0 < s := by linarith
  obtain ⟨h0,h1⟩ := φ_upper hs hx
  have h2 : 1/s^8*φ (s*x) ≤ 1/s^3 := by
    field_simp
    exact h1.trans (by simpa using pow_le_pow_right₀ hs (show 1 ≤ 5 by decide))
  have h3 : 1/s^7*x^2/2 ≤ 1/s^3 := by
    field_simp
    have hX : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    nlinarith [one_le_pow₀ (n := 4) hs]
  have h4 : 0 ≤ 1/s^8*φ (s*x) := by positivity
  have h5 : 0 ≤ 1/s^7*x^2/2 := by positivity
  have h6 := small hA hsmall
  have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
  have h8 := mul_le_mul_of_nonneg_left h3 (sq_nonneg A)
  have h9 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ 1/s^3)
  rw [show A/(2*s^3) = A*(1/2*(1/s^3)) by ring,
    show 2*A/s^3 = A*(2*(1/s^3)) by ring]
  unfold W
  constructor
  · apply mul_lt_mul_of_pos_left _ hA
    linarith only [h8,h9,mul_nonneg (sq_nonneg A) h4,show 0 < 1/s^3 by positivity]
  · apply mul_le_mul_of_nonneg_left _ hA.le
    linarith only [h7,h9,mul_nonneg (sq_nonneg A) h5,show 0 < 1/s^3 by positivity]

theorem W_bounds (hA : 0 < A) (hsmall : A ≤ 1/10^30) (hs : 1 ≤ s)
    (hx : x ∈ Icc (0:ℝ) 1) : A/(2*s^3) ≤ W A s x ∧ W A s x ≤ 2*A/s^3 :=
  (W_pair hA hsmall hs hx).imp_left LT.lt.le

theorem W_init (hA : 0 < A) (hsmall : A ≤ 1/10^30) (hx : x ∈ Icc (0:ℝ) 1) :
    A/2 < W A 1 x := by
  simpa using (W_pair hA hsmall le_rfl hx).1

theorem W_left (_hA : 0 < A) (_hsmall : A ≤ 1/10^30) (_hs : 1 ≤ s) :
    Wx A s 0 = 0 := by simp [Wx,φx]

theorem W_right (hA : 0 < A) (_hsmall : A ≤ 1/10^30) (hs : 1 ≤ s) :
    0 ≤ Wx A s 1 := by
  have hp : 0 < s := by linarith
  unfold Wx φx
  apply mul_nonneg (by positivity)
  rw [mul_one,sub_nonneg,le_div_iff₀ (by positivity)]
  linarith [one_le_pow₀ (n := 4) hs]

private theorem Ws_lower (hA : 0 < A) (hsmall : A ≤ 1/10^30) (hs : 1 ≤ s)
    (hx : x ∈ Icc (0:ℝ) 1) : -4*A/s^4 ≤ Ws A s x := by
  have hp : 0 < s := by linarith
  have h0 := hx.1
  have h1 : -8*s ≤ -8*φ (s*x) + s*x*φx (s*x) + 7*s*x^2/2 := by
    have h2 : 0 ≤ s*x*φx (s*x) := by unfold φx; positivity
    linarith only [(φ_upper hs hx).2,h2,show 0 ≤ 7*s*x^2/2 by positivity]
  unfold Ws
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*A^2/s^9 by positivity))) hA.le)
  field_simp
  linarith [small hA hsmall,one_le_pow₀ (n := 4) hs]

private theorem phi_estimate (hs : 1 ≤ s) (hx : x ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hl : (s*x)^4 ≤ 2 → x^3/9 ≤ z) :
    s*φxx (s*x) ≤ 180*s^4*z := by
  have hp : 0 < s := by linarith
  have h0 := hx.1
  unfold φxx
  by_cases h : (s*x)^4 ≤ 2
  · have h1 : 4*(s*x)^3*(5-3*(s*x)^4) ≤ 4*(s*x)^3*5 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show 0 ≤ (s*x)^4 by positivity]
    have h2 : (1:ℝ) ≤ (1+(s*x)^4)^3 :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have h3 := (div_le_iff₀ (by positivity : 0 < (1+(s*x)^4)^3)).mpr
      (h1.trans (le_mul_of_one_le_right (by positivity) h2))
    apply le_trans (mul_le_mul_of_nonneg_left h3 hp.le)
    linarith only [mul_le_mul_of_nonneg_left (hl h) (show 0 ≤ s^4 by positivity)]
  · apply le_trans _ (show 0 ≤ 180*s^4*z by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos hp.le
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity))

theorem W_barrier (hA : 0 < A) (hsmall : A ≤ 1/10^30) (hs : 1 ≤ s)
    (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) (hl : (s*x)^4 ≤ 2 → x^3/9 ≤ z) :
    4*s^3/A^2 * Wxx A s x + 4*s^3*(A/(10*s^7) - 1000*z*W A s x) < Ws A s x := by
  have hp : 0 < s := by linarith
  have h1 := mul_le_mul_of_nonneg_left (phi_estimate hs hx hz hl)
    (show 0 ≤ 8*A/s^4 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (W_bounds hA hsmall hs hx).1
    (show 0 ≤ 4000*s^3*z by positivity)
  have h3 : 4*s^3/A^2 * Wxx A s x =
      8*A/s^4 * (s*φxx (s*x)) - 8*A/s^4 := by
    unfold Wxx
    field_simp
    ring
  rw [h3]
  apply lt_of_lt_of_le _ (Ws_lower hA hsmall hs hx)
  rw [show 8*A/s^4 * (180*s^4*z) = 1440*A*z by field_simp; ring] at h1
  rw [show 4000*s^3*z*(A/(2*s^3)) = 2000*A*z by field_simp; ring] at h2
  rw [mul_sub,show 4*s^3*(A/(10*s^7)) = A/s^4*(2/5) by field_simp; ring]
  rw [show 8*A/s^4 = 8*(A/s^4) by ring] at h1 ⊢
  rw [show -4*A/s^4 = -4*(A/s^4) by ring]
  linarith only [h1,h2,mul_nonneg hA.le hz, show 0 < A/s^4 by positivity]

end
end SpatialMemory.R4
