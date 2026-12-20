module
public import R4.Kinetics

@[expose] public section
namespace SpatialMemory.R4

open MeasureTheory Set Real
noncomputable section

def cum (f : Field) : Field := fun t x => ∫ s in (0:ℝ)..t, f s x

variable {f g : Field} {D T t x : ℝ}

theorem cum_cont (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1)) :
    ContinuousOn (Function.uncurry (cum f)) (Ici 0 ×ˢ Icc 0 1) := by
  let F : ℝ → ℝ → ℝ := fun u v => f (max 0 v) (clip u)
  have h : Continuous (Function.uncurry F) :=
    hf.comp_continuous (f := fun p : ℝ × ℝ => (max 0 p.2,clip p.1))
      (by unfold clip; fun_prop) (fun p => ⟨le_max_left _ _,clip_mem _⟩)
  have h' := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) (μ := volume) h
  apply (h'.comp continuous_swap).continuousOn.congr
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change (∫ u in (0:ℝ)..t, f u x) = (∫ u in (0:ℝ)..t, F x u)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ t from ht)]
  intro u hu
  simp [F,max_eq_right hu.1,clip_id hx]

theorem time_slice (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) : ContinuousOn (fun s => f s x) (Ici 0) :=
  hf.comp (f := fun t => (t,x)) (by fun_prop) (fun _ ht => ⟨ht,hx⟩)

theorem cum_deriv (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => cum f s x) (f t x) t := by
  have h := time_slice hf hx
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact h.mono Icc_subset_Ici_self
  · exact (h.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  · exact h.continuousAt (Ici_mem_nhds ht)

theorem cum_mean (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) :
    (∫ x, cum f t x ∂vessel) = ∫ s in (0:ℝ)..t, ∫ x, f s x ∂vessel := by
  apply (intervalIntegral_integral_swap (μ := vessel) (f := f) ?_).symm
  rw [uIoc_of_le ht,vessel,Measure.prod_restrict]
  have h := hf.mono (show Icc 0 t ×ˢ Icc (0:ℝ) 1 ⊆ Ici 0 ×ˢ Icc 0 1 from
    fun _ hp => ⟨hp.1.1,hp.2⟩)
  exact (h.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
    (fun _ hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩)

theorem cum_lip (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Icc 0 1))
    (hD : 0 ≤ D)
    (h : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |f s x - g s x| ≤ 20000*(D*exp (40000*s))) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1,
      |cum f t x - cum g t x| ≤ D/2*exp (40000*t) := by
  intro t ht x hx
  have hs : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
  have h₁ := ((time_slice hf hx).mono hs).intervalIntegrable (μ := volume)
  have h₂ := ((time_slice hg hx).mono hs).intervalIntegrable (μ := volume)
  let w := fun s : ℝ => 20000*(D*exp (40000*s))
  have hw : IntervalIntegrable w volume 0 t :=
    (show Continuous w by unfold w; fun_prop).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt (fun r => D/2*exp (40000*r)) (w s) s := by
    convert (((hasDerivAt_id' s).const_mul 40000).exp.const_mul (D/2)) using 1
    unfold w
    ring
  unfold cum
  rw [← intervalIntegral.integral_sub h₁ h₂]
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  refine (intervalIntegral.integral_mono_on ht.1 (h₁.sub h₂).abs hw
    (fun s h' => h s ⟨h'.1,h'.2.trans ht.2⟩ x hx)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hw]
  exact sub_le_self _ (by positivity)

end
end SpatialMemory.R4
