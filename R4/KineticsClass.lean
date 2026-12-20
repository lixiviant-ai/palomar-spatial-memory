module
public import R4.KineticsTime

@[expose] public section
namespace SpatialMemory.R4
open MeasureTheory Set
noncomputable section

variable {A : ℝ} {b y c : Field}

theorem vessel_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂vessel) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_eq_integral_Ioc

private theorem integrable_slice {f : Field} {t : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) : Integrable (f t) vessel := by
  have h : ContinuousOn (f t) (Icc (0:ℝ) 1) :=
    hf.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨ht,hx⟩)
  exact h.integrableOn_compact isCompact_Icc

private theorem total_integral {t : ℝ}
    (hb : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Icc 0 1))
    (hy : ContinuousOn (Function.uncurry y) (Ici 0 ×ˢ Icc 0 1))
    (hc : ContinuousOn (Function.uncurry c) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) :
    total b y c t = ∫ x, b t x + y t x / 2 + 4*c t x ∂vessel := by
  have ib := integrable_slice hb ht
  have iy := (integrable_slice hy ht).div_const 2
  have ic := (integrable_slice hc ht).const_mul 4
  have iadd : Integrable (fun x => b t x + y t x / 2) vessel := ib.add iy
  rw [integral_add iadd ic,integral_add ib iy,integral_const_mul,integral_div]
  rfl

private theorem cum_zero {p q r : Field} {t x : ℝ}
    (hp : ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Icc 0 1))
    (hq : ContinuousOn (Function.uncurry q) (Ici 0 ×ˢ Icc 0 1))
    (hr : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Icc 0 1))
    (h : ∀ s v, p s v + q s v / 2 + 4*r s v = 0)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    cum p t x + cum q t x / 2 + 4*cum r t x = 0 := by
  have hs : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have h₁ := ((time_slice hp hx).mono hs).intervalIntegrable (μ := volume)
  have h₂ := (((time_slice hq hx).mono hs).div_const 2).intervalIntegrable (μ := volume)
  have h₃ : IntervalIntegrable (fun s => 4*r s x) volume 0 t := ((continuousOn_const (c := (4:ℝ))).mul
    ((time_slice hr hx).mono hs)).intervalIntegrable (μ := volume)
  unfold cum
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂,← intervalIntegral.integral_add (h₁.add h₂) h₃]
  simp [h]

/-- The weak mobile mean equation and the two resident integral equations imply
one time-independent positive compatibility class, even before removing the clips. -/
theorem physical_class (hA : 0 < A)
    (hb : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Icc 0 1))
    (hy : ContinuousOn (Function.uncurry y) (Ici 0 ×ˢ Icc 0 1))
    (hc : ContinuousOn (Function.uncurry c) (Ici 0 ×ˢ Icc 0 1))
    (hb0 : ∀ x ∈ Icc (0:ℝ) 1, b 0 x = A/2)
    (hycum : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0:ℝ) 1,
      y t x = cum (fun s v => FY A v (b s v) (y s v) (c s v)) t x)
    (hccum : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0:ℝ) 1,
      c t x = A^2*x^3 + cum (fun s v => FC A v (b s v) (y s v) (c s v)) t x)
    (hbmean : ∀ t, 0 ≤ t → (∫ x in (0:ℝ)..1, b t x - A/2) =
      ∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..1, FB A x (b s x) (y s x) (c s x)) :
    (∀ t, 0 ≤ t → total b y c t = total b y c 0) ∧ 0 < total b y c 0 := by
  let p := fun s v => FB A v (b s v) (y s v) (c s v)
  let q := fun s v => FY A v (b s v) (y s v) (c s v)
  let r := fun s v => FC A v (b s v) (y s v) (c s v)
  have hp : ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Icc 0 1) := by
    unfold p FB clip Function.uncurry
    unfold Function.uncurry at hb hy hc
    fun_prop
  have hq : ContinuousOn (Function.uncurry q) (Ici 0 ×ˢ Icc 0 1) := by
    unfold q FY clip Function.uncurry
    unfold Function.uncurry at hb hy hc
    fun_prop
  have hr : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Icc 0 1) := by
    unfold r FC clip Function.uncurry
    unfold Function.uncurry at hb hy hc
    fun_prop
  have hz (s v : ℝ) : p s v + q s v / 2 + 4*r s v = 0 := by
    unfold p q r FB FY FC
    ring
  have hinit (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      b 0 x + y 0 x / 2 + 4*c 0 x = A/2 + 4*(A^2*x^3) := by
    simp [hb0 x hx,hycum 0 le_rfl x hx,hccum 0 le_rfl x hx,cum]
  have hi : Integrable (fun x => b 0 x + y 0 x / 2 + 4*c 0 x) vessel := ((integrable_slice hb le_rfl).add
    ((integrable_slice hy le_rfl).div_const 2)).add ((integrable_slice hc le_rfl).const_mul 4)
  constructor
  · intro t ht
    have hmean : (∫ x, b t x - A/2 ∂vessel) = ∫ x, cum p t x ∂vessel := by
      rw [vessel_interval,cum_mean hp ht]
      simp_rw [vessel_interval]
      exact hbmean t ht
    rw [total_integral hb hy hc ht,total_integral hb hy hc le_rfl]
    calc
      _ = ∫ x, (b 0 x + y 0 x / 2 + 4*c 0 x) + ((b t x - A/2) - cum p t x) ∂vessel := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [hinit x hx,hycum t ht x hx,hccum t ht x hx]
        have hv := cum_zero hp hq hr hz ht hx
        unfold q r at hv
        linarith
      _ = _ := by
        have ib : Integrable (fun x => b t x - A/2) vessel := (integrable_slice hb ht).sub (integrable_const (A/2))
        have ip := integrable_slice (cum_cont hp) ht
        have isum : Integrable (fun x => (b t x - A/2) - cum p t x) vessel := ib.sub ip
        rw [integral_add hi isum,integral_sub ib ip,hmean,sub_self,add_zero]
  · rw [total_integral hb hy hc le_rfl]
    have hle : (∫ _x, A/2 ∂vessel) ≤ ∫ x, b 0 x + y 0 x / 2 + 4*c 0 x ∂vessel := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [hinit x hx]
      have h₀ := hx.1
      exact le_add_of_nonneg_right (by positivity)
    exact lt_of_lt_of_le (by simpa using half_pos hA) hle

end
end SpatialMemory.R4
