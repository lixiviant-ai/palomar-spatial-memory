module

public import SpatialMemory.PlacementWalk

@[expose] public section
namespace SpatialMemory.Placement

open Real Set

noncomputable section

def residual (β h m t : ℝ) : ℝ :=
  √t * (1-h) - m * phase (√(β-t)) (√t) (h/m)

variable {β h m x y : ℝ}

theorem tanh_increases : StrictMono Real.tanh := by
  intro x y h
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have h' : 0 < sinh (y-x) := by
    simpa using Real.sinh_strictMono (sub_pos.mpr h)
  rw [sinh_sub] at h'
  linarith

theorem phase_le {p q s t r : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (ht : 0 < t) (hts : t ≤ s) (hr : 0 ≤ r) : phase p s r ≤ phase q t r := by
  apply arctan_strictMono.monotone
  have h0 : 0 ≤ tanh (p*r) := by
    simpa [Real.tanh_zero] using tanh_increases.monotone (mul_nonneg hp hr)
  have h1 : p / s ≤ q / t :=
    (div_le_div_of_nonneg_left hp ht hts).trans (div_le_div_of_nonneg_right hpq ht.le)
  exact mul_le_mul h1 (tanh_increases.monotone (mul_le_mul_of_nonneg_right hpq hr))
    h0 (div_nonneg (hp.trans hpq) ht.le)

theorem residual_strict (hh : 0 < h) (hu : h < 1) (hm : 0 < m)
    (hx : 0 < x) (hxy : x < y) :
    residual β h m x < residual β h m y := by
  have h1 := phase_le (sqrt_nonneg (β-y)) (sqrt_le_sqrt (show β-y ≤ β-x by linarith))
    (sqrt_pos.mpr hx) (sqrt_le_sqrt hxy.le) (div_pos hh hm).le
  have h2 := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hx.le hxy) (sub_pos.mpr hu)
  have h3 := mul_le_mul_of_nonneg_left h1 hm.le
  unfold residual
  linarith

theorem residual_order (hh : 0 < h) (hu : h < 1) (hm : 0 < m)
    (hy : 0 < y) (he : residual β h m x ≤ residual β h m y) : x ≤ y :=
  le_of_not_gt fun hxy => (residual_strict hh hu hm hy hxy).not_ge he

theorem root_exists (hb : 0 < β) (hh : 0 < h) (hu : h < 1) (hm : 0 < m) :
    ∃! x : ℝ, x ∈ Ioo 0 β ∧ residual β h m x = 0 := by
  let A := m * phase (√(β-β/2)) (√(β/2)) (h/m)
  have hA : 0 < A := mul_pos hm (phase_pos (sqrt_pos.mpr (by linarith))
    (sqrt_pos.mpr (by linarith)) (div_pos hh hm))
  let t := min (β/2) (A^2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ β/2 := min_le_left _ _
  have htt : t ≤ β := by linarith
  have ht0 : √t ≤ A := (Real.sqrt_le_iff.mpr ⟨hA.le, min_le_right _ _⟩)
  have hlt : residual β h m t < 0 := by
    have he : A ≤ m * phase (√(β-t)) (√t) (h/m) :=
      mul_le_mul_of_nonneg_left (phase_le (sqrt_nonneg _)
        (sqrt_le_sqrt (by linarith)) (sqrt_pos.mpr ht)
        (sqrt_le_sqrt ht') (div_pos hh hm).le) hm.le
    unfold residual
    nlinarith [mul_pos hh (sqrt_pos.mpr ht)]
  have hgt : 0 < residual β h m β := by
    simp [residual, phase, mul_pos (sqrt_pos.mpr hb) (sub_pos.mpr hu)]
  have hc : ContinuousOn (residual β h m) (Icc t β) := by
    unfold residual phase
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    have hx (x) (hx : x ∈ Icc t β) : √x ≠ 0 := (sqrt_pos.mpr (ht.trans_le hx.1)).ne'
    intro x hx'
    apply ContinuousAt.continuousWithinAt
    have hxx := hx x hx'
    fun_prop (disch := first | assumption | exact (cosh_pos _).ne')
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc htt hc (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le,hgt.le⟩)
  have hxp := ht.trans_le hx.1
  refine ⟨x, ⟨⟨hxp,hx.2.lt_of_ne (by rintro rfl; linarith)⟩, he⟩, ?_⟩
  intro y hy
  exact le_antisymm (residual_order hh hu hm hxp (hy.2.trans he.symm).le)
    (residual_order hh hu hm hy.1.1 (he.trans hy.2.symm).le)

