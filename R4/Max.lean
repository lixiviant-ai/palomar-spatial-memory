module
public import Mathlib

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

theorem left_max {f : ℝ → ℝ} {a b d : ℝ} (h : a < b)
    (m : ∀ t ∈ Icc a b, f t ≤ f b) (hd : HasDerivAt f d b) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (m t ⟨ht.1.le,ht.2.le⟩))
    (sub_nonpos.mpr ht.2.le)

theorem right_max {f : ℝ → ℝ} {a b d : ℝ} (h : a < b)
    (m : ∀ t ∈ Icc a b, f t ≤ f a) (hd : HasDerivAt f d a) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [Ioo_mem_nhdsGT h] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m t ⟨ht.1.le,ht.2.le⟩))
    (sub_nonneg.mpr ht.1.le)

theorem curvature {f g : ℝ → ℝ} {x d : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (m : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ f x)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hd : HasDerivAt g d x) (l : 0 ≤ g 0) (r : g 1 ≤ 0) : d ≤ 0 := by
  have a : 0 ≤ g x := by
    rcases hx.1.eq_or_lt with he|he
    · exact he ▸ l
    exact left_max he (fun t ht => m t ⟨ht.1,ht.2.trans hx.2⟩) (h x hx)
  have b : g x ≤ 0 := by
    rcases hx.2.eq_or_lt with he|he
    · rwa [he]
    exact right_max he (fun t ht => m t ⟨hx.1.trans ht.1,ht.2⟩) (h x hx)
  by_contra! hp
  rcases hx.2.eq_or_lt with he|he
  · subst x
    have hm := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hp)
    obtain ⟨u,hu,hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hm
    have hu' : max 0 u < 1 := max_lt zero_lt_one hu
    have hs : Icc (max 0 u) 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (le_max_left _ _) le_rfl
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f g hu'
      (fun y hy => (h y (hs hy)).continuousAt.continuousWithinAt)
      (fun y hy => h y (hs (Ioo_subset_Icc_self hy)))
    have hpos : 0 < slope g 1 t := hU ⟨(le_max_right _ _).trans_lt ht.1,ht.2⟩
    rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr ht.2),zero_mul] at hpos
    have hn : 0 ≤ g t := ht'.symm ▸ div_nonneg
      (sub_nonneg.mpr (m _ (hs ⟨le_rfl,hu'.le⟩))) (sub_nonneg.mpr hu'.le)
    linarith
  · have hm := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (lt_mem_nhds hp)
    obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
    have hu' : x < min 1 u := lt_min he hu
    have hs : Icc x (min 1 u) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 (min_le_left _ _)
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f g hu'
      (fun y hy => (h y (hs hy)).continuousAt.continuousWithinAt)
      (fun y hy => h y (hs (Ioo_subset_Icc_self hy)))
    have hpos : 0 < slope g x t := hU ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr ht.1),zero_mul] at hpos
    have hn : g t ≤ 0 := by
      rw [ht']
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m _ (hs ⟨hu'.le,le_rfl⟩)))
        (sub_nonneg.mpr hu'.le)
    linarith

/-- Earliest point on a compact parabolic cylinder touching zero from below. -/
theorem contact {f : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (0:ℝ) 1))
    (hi : ∀ x ∈ Icc (0:ℝ) 1, f a x < 0)
    (hb : ∃ x ∈ Icc (0:ℝ) 1, 0 ≤ f b x) :
    ∃ t ∈ Ioc a b, ∃ x ∈ Icc (0:ℝ) 1, f t x = 0 ∧
      ∀ s ∈ Icc a t, ∀ y ∈ Icc (0:ℝ) 1, f s y ≤ 0 := by
  let K := Icc a b ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h : IsCompact {z ∈ K | 0 ≤ f z.1 z.2} :=
    hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici hK 0
  obtain ⟨x,hx,hbx⟩ := hb
  obtain ⟨⟨t,y⟩,⟨⟨ht,hy⟩,hp⟩,hm⟩ := h.exists_isMinOn
    ⟨(b,x),⟨⟨hab,le_rfl⟩,hx⟩,hbx⟩ continuous_fst.continuousOn
  change t ∈ Icc a b at ht
  change 0 ≤ f t y at hp
  have ha : a < t := ht.1.lt_of_ne (fun e => (hi y hy).not_ge (e.symm ▸ hp))
  have hl (s) (hs : s ∈ Icc a t) (z) (hz : z ∈ Icc (0:ℝ) 1) : f s z ≤ 0 := by
    by_contra! hpos
    have H : ContinuousOn (fun u => f u z) (Icc a s) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨⟨hu.1,hu.2.trans (hs.2.trans ht.2)⟩,hz⟩)
    obtain ⟨u,hu,h0⟩ := intermediate_value_Ioo hs.1 H (show (0:ℝ) ∈ Ioo (f a z) (f s z)
      from ⟨hi z hz,hpos⟩)
    have hmin : t ≤ u := hm (show (u,z) ∈ {p ∈ K | 0 ≤ f p.1 p.2} from
      ⟨⟨⟨hu.1.le,hu.2.le.trans (hs.2.trans ht.2)⟩,hz⟩,h0.ge⟩)
    exact (hu.2.trans_le hs.2).not_ge hmin
  exact ⟨t,⟨ha,ht.2⟩,y,hy,le_antisymm (hl _ ⟨ha.le,le_rfl⟩ _ hy) hp,hl⟩

end
end SpatialMemory.R4
