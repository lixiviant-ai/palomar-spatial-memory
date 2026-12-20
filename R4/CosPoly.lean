module

public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4
open Real Set MeasureTheory
noncomputable section

def wave (n : ℤ) (k : ℝ → ℝ) : Field :=
  fun t x => k t * cos (n * π * x)

inductive CosForce : Field → Prop
  | wave (n : ℤ) (k : ℝ → ℝ) (hk : Continuous k) : CosForce (wave n k)
  | add {f g} (hf : CosForce f) (hg : CosForce g) : CosForce (f+g)

theorem CosForce.mul {f g : Field} (hf : CosForce f) (hg : CosForce g) : CosForce (f*g) := by
  induction hf with
  | add _ _ hf hg => rw [add_mul]; exact hf.add hg
  | wave m k hk =>
    induction hg with
    | add _ _ hf hg => rw [mul_add]; exact hf.add hg
    | wave n l hl =>
      let w := fun t => k t * l t / 2
      have hw : Continuous w := by unfold w; fun_prop
      have heq : R4.wave m k * R4.wave n l = R4.wave (m+n) w + R4.wave (m-n) w := by
        ext t x
        simp only [Pi.mul_apply, Pi.add_apply, R4.wave, Int.cast_add, Int.cast_sub,
          add_mul, sub_mul, cos_add, cos_sub, w]
        ring
      rw [heq]
      exact (CosForce.wave _ _ hw).add (CosForce.wave _ _ hw)

theorem CosForce.continuous {f : Field} (hf : CosForce f) : Continuous (Function.uncurry f) := by
  induction hf with
  | add _ _ hf hg => exact hf.add hg
  | wave n k hk =>
    change Continuous (fun p : ℝ × ℝ => k p.1 * cos (n * π * p.2))
    fun_prop

def cosAlg (T : ℝ) : Subalgebra ℝ C(↥(slab T), ℝ) where
  carrier := {v | ∃ g : Field, CosForce g ∧ ∀ p : slab T, v p = g p.val.1 p.val.2}
  mul_mem' := by
    rintro f g ⟨u,hu,h⟩ ⟨v,hv,h'⟩
    exact ⟨u*v,hu.mul hv,fun p => congrArg₂ (· * ·) (h p) (h' p)⟩
  add_mem' := by
    rintro f g ⟨u,hu,h⟩ ⟨v,hv,h'⟩
    exact ⟨u+v,hu.add hv,fun p => congrArg₂ (· + ·) (h p) (h' p)⟩
  algebraMap_mem' := by
    intro r
    refine ⟨_,CosForce.wave 0 (fun _ => r) continuous_const,fun p => ?_⟩
    change r = wave _ _ _ _
    simp [wave]

theorem cosAlg_separates (T : ℝ) : (cosAlg T).SeparatesPoints := by
  intro p q hpq
  simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
  by_cases h : p.val.1 = q.val.1
  · let v : C(↥(slab T), ℝ) := ⟨fun z => cos (π*z.val.2), by fun_prop⟩
    refine ⟨v,?_,?_⟩
    · exact ⟨_,CosForce.wave 1 (fun _ => 1) continuous_const,fun z => by simp [wave,v]⟩
    · intro he
      have hm (z : slab T) : π*z.val.2 ∈ Icc 0 π :=
        ⟨mul_nonneg pi_pos.le z.property.2.1,mul_le_of_le_one_right pi_pos.le z.property.2.2⟩
      have he' := strictAntiOn_cos.injOn (hm p) (hm q) he
      exact hpq (Subtype.ext (Prod.ext h (mul_left_cancel₀ pi_pos.ne' he')))
  · let v : C(↥(slab T), ℝ) := ⟨fun z => z.val.1, by fun_prop⟩
    exact ⟨v,⟨_,CosForce.wave 0 id continuous_id,fun z => by simp [wave,v]⟩,h⟩

theorem cos_dense {T : ℝ} {f : Field} (hf : Cont T f) {δ : ℝ} (hd : 0 < δ) :
    ∃ g, CosForce g ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |g t x - f t x| ≤ δ := by
  have : CompactSpace ↥(slab T) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨v,hv⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (cosAlg T) (cosAlg_separates T) _ (continuousOn_iff_continuous_domRestrict.mp hf) _ hd
  obtain ⟨g,hg,he⟩ := v.property
  refine ⟨g,hg,?_⟩
  intro t ht x hx
  have h := hv ⟨(t,x),ht,hx⟩
  rw [he,Real.norm_eq_abs] at h
  exact h.le

def modeAmp (n : ℤ) (k : ℝ → ℝ) (t : ℝ) :=
  exp (-((n * π)^2)*t) * ∫ s in (0:ℝ)..t, exp ((n * π)^2*s) * k s

theorem mode_deriv (n : ℤ) {k : ℝ → ℝ} (hk : Continuous k) (t : ℝ) :
    HasDerivAt (modeAmp n k) (-((n * π)^2)*modeAmp n k t + k t) t := by
  let a := (n * π)^2
  let f (s : ℝ) := exp (a*s)*k s
  have hf : Continuous f := by unfold f; fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h := (((hasDerivAt_id' t).const_mul (-a)).exp).mul hI
  convert h using 1 <;> try rfl
  change -a * (exp (-a*t)*(∫ s in (0:ℝ)..t, f s)) + k t =
    exp (-a*t)*(-a*1)*(∫ s in (0:ℝ)..t, f s) + exp (-a*t)*(exp (a*t)*k t)
  rw [← mul_assoc (exp (-a*t)) (exp (a*t)),← exp_add,show -a*t+a*t=0 by ring,exp_zero]
  ring

theorem mode_heat (T : ℝ) (n : ℤ) {k : ℝ → ℝ} (hk : Continuous k) :
    Heat T (wave n (modeAmp n k)) (wave n k) := by
  have hcont : Continuous (modeAmp n k) := continuous_iff_continuousAt.mpr fun t =>
    (mode_deriv n hk t).continuousAt
  refine ⟨(CosForce.wave n _ hcont).continuous.continuousOn,?_,?_⟩
  · intro x _
    simp [modeAmp,wave]
  intro t _
  let a := n * π
  let u := modeAmp n k t
  refine ⟨fun x => u * (-a * sin (a*x)),fun x => u * (-a^2 * cos (a*x)),?_,?_,?_⟩
  · simp
  · simp [a,sin_int_mul_pi]
  intro x _
  have h := (hasDerivAt_id' x).const_mul a
  refine ⟨?_,?_,?_⟩
  · convert (mode_deriv n hk t).mul_const (cos (a*x)) using 1 <;> try rfl
    unfold u a wave
    ring
  · convert h.cos.const_mul u using 1 <;> try rfl
    ring
  · convert (h.sin.const_mul (-a)).const_mul u using 1
    ring

def Moment (T : ℝ) (v g : Field) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, (∫ x in (0:ℝ)..1, v t x) =
    ∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..1, g s x

theorem mode_moment (T : ℝ) (n : ℤ) (k : ℝ → ℝ) :
    Moment T (wave n (modeAmp n k)) (wave n k) := by
  intro t _
  by_cases hn : n = 0
  · simp [hn,wave,modeAmp]
  have h0 : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hn) pi_pos.ne'
  have he : (∫ x in (0:ℝ)..1, cos (n*π*x)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left _ h0, integral_cos]
    simp [sin_int_mul_pi]
  simp [wave, intervalIntegral.integral_const_mul, he]

theorem heat_sum {T : ℝ} {u v f g : Field} (hu : Heat T u f) (hv : Heat T v g) :
    Heat T (u+v) (f+g) := by
  refine ⟨hu.cont.add hv.cont,fun x hx => by simp [hu.initial x hx,hv.initial x hx],?_⟩
  intro t ht
  obtain ⟨p,q,hp,hp',he⟩ := hu.equation t ht
  obtain ⟨a,b,ha,ha',he'⟩ := hv.equation t ht
  refine ⟨p+a,q+b,by simp [hp,ha],by simp [hp',ha'],?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := he x hx
  obtain ⟨k1,k2,k3⟩ := he' x hx
  refine ⟨?_,h2.add k2,h3.add k3⟩
  convert h1.add k1 using 1
  simp only [Pi.add_apply]
  ring

theorem moment_sum {T : ℝ} {u v f g : Field} (hu : Heat T u f) (hv : Heat T v g)
    (hf : CosForce f) (hg : CosForce g) (hm : Moment T u f) (hn : Moment T v g) :
    Moment T (u+v) (f+g) := by
  intro t ht
  have hI {w : Field} (hw : Cont T w) : IntervalIntegrable (w t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have hm1 (s : ℝ) : (∫ x in (0:ℝ)..1, (f+g) s x) =
      (∫ x in (0:ℝ)..1, f s x) + ∫ x in (0:ℝ)..1, g s x := by
    exact intervalIntegral.integral_add
      ((hf.continuous.uncurry_left s).intervalIntegrable _ _)
      ((hg.continuous.uncurry_left s).intervalIntegrable _ _)
  simp_rw [hm1]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf.continuous 0 1).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hg.continuous 0 1).intervalIntegrable _ _),← hm t ht,← hn t ht]
  exact intervalIntegral.integral_add (hI hu.cont) (hI hv.cont)

theorem CosForce.solve {g : Field} (hg : CosForce g) (T : ℝ) :
    ∃ v, Heat T v g ∧ Moment T v g := by
  induction hg with
  | wave n k hk => exact ⟨_,mode_heat T n hk,mode_moment T n k⟩
  | add hf hg ih ih' =>
    obtain ⟨u,hu,hm⟩ := ih
    obtain ⟨v,hv,hn⟩ := ih'
    exact ⟨_,heat_sum hu hv,moment_sum hu hv hf hg hm hn⟩

theorem dense_heat_mean {T : ℝ} (_hT : 0 < T) {f : Field} (hf : Cont T f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ v g : Field, Heat T v g ∧ Cont T g ∧ Moment T v g ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |g t x - f t x| ≤ δ := by
  obtain ⟨g,hg,he⟩ := cos_dense hf hd
  obtain ⟨v,hv,hm⟩ := hg.solve T
  exact ⟨v,g,hv,hg.continuous.continuousOn,hm,he⟩

theorem dense_heat {T : ℝ} (hT : 0 < T) {f : Field} (hf : Cont T f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ v g : Field, Heat T v g ∧ Cont T g ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |g t x - f t x| ≤ δ := by
  obtain ⟨v,g,hv,hg,_,he⟩ := dense_heat_mean hT hf hd
  exact ⟨v,g,hv,hg,he⟩

end
end SpatialMemory.R4
