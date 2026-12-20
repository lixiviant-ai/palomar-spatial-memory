module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import SpatialMemory.PlacementInverse

@[expose] public section
namespace SpatialMemory.Placement

open Real Set

noncomputable section

private theorem atEnd {f d : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hd : ∀ t ∈ Icc 0 x, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Ioo 0 x, 0 ≤ d t) :
    f 0 ≤ f x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d hx
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h := hs c hc
  rw [he] at h
  have hh := (le_div_iff₀ (sub_pos.mpr hx)).mp h
  linarith

private theorem slope_between {f d : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hz : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 x, HasDerivAt f (d t) t) :
    ∃ c ∈ Ioo 0 x, f x = d c * x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d hx
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [hz,sub_zero,sub_zero] at he
  exact ⟨c,hc,((eq_div_iff hx.ne').mp he).symm⟩

theorem tan_bounds {x : ℝ} (hx : 0 < x) (hu : x < π/2) :
    x + x^3/3 ≤ tan x ∧ tan x ≤ x + x*tan x^2/3 := by
  have mem (t : ℝ) (ht : t ∈ Icc 0 x) : t ∈ Ioo (-(π/2)) (π/2) :=
    ⟨lt_of_lt_of_le (by linarith [pi_pos]) ht.1, ht.2.trans_lt hu⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt tan (1 + tan t^2) t := by
    have hc := (Real.cos_pos_of_mem_Ioo (mem t ht)).ne'
    have he := Real.inv_one_add_tan_sq hc
    convert Real.hasDerivAt_tan hc using 1
    rw [one_div, ← he, inv_inv]
  have hb (t : ℝ) (ht : t ∈ Ioo 0 x) :
      t ≤ tan t ∧ tan t ≤ (1+tan t^2)*t := by
    obtain ⟨c,hc,he⟩ := slope_between (f := tan) (d := fun y => 1+tan y^2) ht.1
      tan_zero (fun y hy => hd y ⟨hy.1,hy.2.trans ht.2.le⟩)
    have hm := Real.strictMonoOn_tan
    have hmc := mem c ⟨hc.1.le, (hc.2.trans ht.2).le⟩
    have h0 : 0 < tan c := by
      simpa using hm (mem 0 ⟨le_rfl,hx.le⟩) hmc hc.1
    have h1 := hm hmc (mem t (Ioo_subset_Icc_self ht)) hc.2
    have h2 := mul_le_mul_of_nonneg_right (show 1+tan c^2 ≤ 1+tan t^2 by nlinarith) ht.1.le
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg (tan c)) ht.1.le], he.trans_le h2⟩
  constructor
  · have h := atEnd (f := fun t => tan t - t - t^3/3)
      (d := fun t => tan t^2-t^2) hx (by
        intro t ht
        convert ((hd t ht).sub (hasDerivAt_id' t)).sub
          (((hasDerivAt_id' t).pow 3).div_const 3) using 1
        norm_num) (by
          intro t ht; nlinarith [(hb t ht).1,ht.1])
    simp at h
    linarith
  · have h := atEnd (f := fun t => t+t*tan t^2/3 - tan t)
      (d := fun t => 2/3*tan t*((1+tan t^2)*t-tan t)) hx (by
        intro t ht
        convert ((hasDerivAt_id' t).add (((hasDerivAt_id' t).mul
          ((hd t ht).pow 2)).div_const 3)).sub (hd t ht) using 1
        norm_num
        ring) (by
          intro t ht
          exact mul_nonneg (mul_nonneg (by norm_num) (ht.1.le.trans (hb t ht).1))
            (sub_nonneg.mpr (hb t ht).2))
    simp at h
    linarith

theorem tanh_bounds {x : ℝ} (hx : 0 < x) :
    x - x^3/3 ≤ tanh x ∧ tanh x ≤ x - x*tanh x^2/3 := by
  have hd (t : ℝ) : HasDerivAt tanh (1 - tanh t^2) t := by
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (cosh_pos t).ne' using 1
    · funext y; simp [tanh_eq_sinh_div_cosh]
    · rw [Real.tanh_eq_sinh_div_cosh]
      have ht := cosh_pos t
      field_simp
  have hb (t : ℝ) (ht : 0 < t) :
      0 ≤ tanh t ∧ tanh t ≤ t ∧ (1-tanh t^2)*t ≤ tanh t := by
    obtain ⟨c,hc,he⟩ := slope_between (f := tanh) (d := fun y => 1-tanh y^2) ht
      tanh_zero (fun y _ => hd y)
    have h0 : 0 < tanh c := by simpa using tanh_increases hc.1
    have h1 := tanh_increases hc.2
    have h2 := mul_le_mul_of_nonneg_right
      (show 1-tanh t^2 ≤ 1-tanh c^2 by nlinarith) ht.le
    exact ⟨(h0.trans h1).le,by nlinarith [mul_nonneg (sq_nonneg (tanh c)) ht.le],
      h2.trans_eq he.symm⟩
  constructor
  · have h := atEnd (f := fun t => tanh t - t + t^3/3)
      (d := fun t => t^2-tanh t^2) hx (by
        intro t _
        convert ((hd t).sub (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 3).div_const 3) using 1
        norm_num
        ring) (by
          intro t ht; nlinarith [(hb t ht.1).1,(hb t ht.1).2.1])
    simp at h
    linarith
  · have h := atEnd (f := fun t => t-t*tanh t^2/3 - tanh t)
      (d := fun t => 2/3*tanh t*(tanh t-(1-tanh t^2)*t)) hx (by
        intro t _
        convert ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).mul
          ((hd t).pow 2)).div_const 3)).sub (hd t) using 1
        norm_num
        ring) (by
          intro t ht
          exact mul_nonneg (mul_nonneg (by norm_num) (hb t ht.1).1)
            (sub_nonneg.mpr (hb t ht.1).2.2))
    simp at h
    linarith

theorem tan_scaled {r s l : ℝ} (hr : 0 < r) (hs : 0 < s) (hl : 0 < l)
    (hu : s*l/r < π/2) :
    let z := r*s*tan (s*l/r)
    (s^2*l)^2*l ≤ 3*r^2*(z-s^2*l) ∧ 3*r^2*(z-s^2*l) ≤ z^2*l := by
  obtain ⟨h1,h2⟩ := tan_bounds (by positivity) hu
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*r^3*s by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*r^3*s by positivity)
  field_simp at h3 h4
  dsimp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]
  · nlinarith [mul_le_mul_of_nonneg_left h4 hs.le]

theorem tanh_scaled {r p l : ℝ} (hr : 0 < r) (hp : 0 < p) (hl : 0 < l) :
    let z := r*p*tanh (p*l/r)
    z^2*l ≤ 3*r^2*(p^2*l-z) ∧ 3*r^2*(p^2*l-z) ≤ (p^2*l)^2*l := by
  obtain ⟨h1,h2⟩ := tanh_bounds (show 0 < p*l/r by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*r^3*p by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*r^3*p by positivity)
  field_simp at h3 h4
  dsimp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]

