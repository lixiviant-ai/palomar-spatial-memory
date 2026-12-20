module
public import R4.Kinetics
public import R4.Max

@[expose] public section
namespace SpatialMemory.R4
open Set Real
noncomputable section

variable {A x T : ℝ} {b y c : ℝ → ℝ}

private theorem inward {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 T)) (hi : f 0 ≤ 0)
    (hd : ∀ t ∈ Ioc 0 T, 0 ≤ f t → ∃ d, HasDerivAt f d t ∧ d ≤ 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ 0 := by
  by_contra! h
  have hp : 0 < t := ht.1.lt_of_ne (by rintro rfl; linarith)
  let δ := f t/(2*t)
  have hδ : 0 < δ := by unfold δ; positivity
  let g := fun u => f u - δ*u
  have hpos : 0 < g t := by
    unfold g δ
    field_simp
    linarith
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 T).Nonempty from ⟨t,ht⟩)
    (show ContinuousOn g (Icc 0 T) from hc.sub (continuousOn_const.mul continuousOn_id))
  have h₀ := hpos.trans_le (hm ht)
  have hs' : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact hi.not_gt (by simpa [g] using h₀))
  obtain ⟨d,h₁,h₂⟩ := hd s ⟨hs',hs.2⟩ (by unfold g at h₀; linarith [mul_pos hδ hs'])
  have h₃ := left_max hs' (f := g) (fun _ hu => hm ⟨hu.1,hu.2.trans hs.2⟩)
    (h₁.sub ((hasDerivAt_id' s).const_mul δ))
  linarith

theorem resident_box (hA : 0 < A) (hs : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : ContinuousOn y (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hy0 : y 0 = 0) (hc0 : c 0 = A^2*x^3)
    (hdy : ∀ t ∈ Ioc 0 T, HasDerivAt y (FY A x (b t) (y t) (c t)) t)
    (hdc : ∀ t ∈ Ioc 0 T, HasDerivAt c (FC A x (b t) (y t) (c t)) t) :
    ∀ t ∈ Icc 0 T, y t ∈ Icc (0:ℝ) 1 ∧ c t ∈ Icc (0:ℝ) 1 := by
  intro t ht
  have h₀ := hx.1
  have h₁ : A^2*x^3 ≤ 1 := (mul_le_of_le_one_right (sq_nonneg A) (pow_le_one₀ h₀ hx.2)).trans
    (pow_le_one₀ hA.le hs)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply neg_nonpos.mp
    apply inward (f := fun t => -y t) hy.neg (by simp [hy0]) _ t ht
    intro s h hp
    refine ⟨_,(hdy s h).neg,neg_nonpos.mpr ?_⟩
    rw [FY,clip_low (neg_nonneg.mp hp)]
    have hb := (clip_mem (b s)).1
    have hc' := (clip_mem (c s)).1
    norm_num
    positivity
  · apply sub_nonpos.mp
    apply inward (f := fun t => y t - 1) (hy.sub continuousOn_const) (by simp [hy0]) _ t ht
    intro s h hp
    refine ⟨_,(hdy s h).sub_const 1,?_⟩
    rw [FY,clip_high (sub_nonneg.mp hp),one_pow]
    have hc' := (clip_mem (c s)).1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (clip_mem (b s)).2)
  · apply neg_nonpos.mp
    apply inward (f := fun t => -c t) hc.neg (by rw [hc0]; exact neg_nonpos.mpr (by positivity)) _ t ht
    intro s h hp
    refine ⟨_,(hdc s h).neg,neg_nonpos.mpr ?_⟩
    rw [FC,clip_low (neg_nonneg.mp hp),zero_sub,neg_mul_neg]
    positivity
  · apply sub_nonpos.mp
    apply inward (f := fun t => c t - 1) (hc.sub continuousOn_const)
      (by rw [hc0]; exact sub_nonpos.mpr h₁) _ t ht
    intro s h hp
    refine ⟨_,(hdc s h).sub_const 1,?_⟩
    rw [FC,clip_high (sub_nonneg.mp hp),neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ (clip_mem (b s)).1 (clip_mem (b s)).2)))

theorem resident_pos (hA : 0 < A) (hs : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : ContinuousOn y (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hy0 : y 0 = 0) (hc0 : c 0 = A^2*x^3)
    (hdy : ∀ t ∈ Ioc 0 T, HasDerivAt y (FY A x (b t) (y t) (c t)) t)
    (hdc : ∀ t ∈ Ioc 0 T, HasDerivAt c (FC A x (b t) (y t) (c t)) t)
    (hxp : 0 < x) (hb : ∀ t ∈ Ioc 0 T, 0 < b t) :
    ∀ t ∈ Ioc 0 T, 0 < y t ∧ 0 < c t := by
  intro t ht
  have hbox := resident_box hA hs hx hy hc hy0 hc0 hdy hdc
  have h₁ : 0 < clip (b t) := lt_of_lt_of_le (lt_min one_pos (hb t ht)) (le_max_right _ _)
  have hp : 0 < c t := by
    by_contra! hn
    have hl := left_max ht.1 (f := fun u => -c u) (fun u hu =>
      neg_le_neg (hn.trans (hbox u ⟨hu.1,hu.2.trans ht.2⟩).2.1)) (hdc t ht).neg
    rw [FC,clip_low hn,zero_sub,neg_mul_neg] at hl
    exact (not_lt_of_ge (neg_nonneg.mp hl)) (by positivity)
  refine ⟨?_,hp⟩
  by_contra! hn
  have hl := left_max ht.1 (f := fun u => -y u) (fun u hu =>
    neg_le_neg (hn.trans (hbox u ⟨hu.1,hu.2.trans ht.2⟩).1.1)) (hdy t ht).neg
  rw [FY,clip_id (hbox t ⟨ht.1.le,ht.2⟩).2,clip_low hn] at hl
  norm_num at hl
  exact (not_lt_of_ge hl) (by positivity)

end
end SpatialMemory.R4
