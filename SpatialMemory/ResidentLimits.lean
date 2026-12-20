module
public import SpatialMemory.ResidentClock
@[expose] public section
namespace SpatialMemory.Strength
open Set Real Filter Topology
noncomputable section

/-- The tail of the integrable envelope controls the remaining increase. -/
theorem tailEnvelope {u : ℝ → ℝ} {C : ℝ}
    (hu : ContinuousOn u (Ici 1))
    (hd : ∀ t : ℝ, 1 < t → ∃ v : ℝ, HasDerivAt u v t ∧ v ≤ C/t^((3:ℝ)/2)) :
    AntitoneOn (fun t => u t+2*C/t^((1:ℝ)/2)) (Ici 1) := by
  have h : ∀ t ∈ interior (Ici (1:ℝ)), ∃ d : ℝ,
      HasDerivAt (fun s => u s+2*C/s^((1:ℝ)/2)) d t ∧ d ≤ 0 := by
    rw [interior_Ici]
    intro t ht
    have tp := zero_lt_one.trans (mem_Ioi.mp ht)
    obtain ⟨v,hv,hb⟩ := hd t ht
    have h' := ((hasDerivAt_id' t).rpow_const (p := -(1:ℝ)/2)
      (Or.inl tp.ne')).const_mul (2*C)
    have hh : (fun s : ℝ => 2*C/s^((1:ℝ)/2)) =ᶠ[𝓝 t]
        (fun s : ℝ => 2*C*s^(-(1:ℝ)/2)) := by
      filter_upwards [Ioi_mem_nhds tp] with s hs
      rw [neg_div, Real.rpow_neg (mem_Ioi.mp hs).le,div_eq_mul_inv]
    refine ⟨_,hv.add (h'.congr_of_eventuallyEq hh),?_⟩
    rw [show -(1:ℝ)/2-1 = -(3/2:ℝ) by norm_num,Real.rpow_neg tp.le]
    rw [div_eq_mul_inv] at hb
    linarith
  have cont : ContinuousOn (fun t => t^((1:ℝ)/2)) (Ici (1:ℝ)) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (zero_lt_one.trans_le (mem_Ici.mp ht)).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (hu.add (continuousOn_const.div cont fun t ht =>
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (mem_Ici.mp ht)) _).ne'))
  · intro t ht
    obtain ⟨_,h',_⟩ := h t ht
    exact h'.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,h',h''⟩ := h t ht
  exact h'.deriv.le.trans h''

/-- Intersect the nested intervals determined by the two derivative bounds.
    Their radii are uniform over the spatial variable. -/
theorem tailLimit {Ω : Type} {u : ℝ → Ω → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hu : ∀ x, ContinuousOn (fun t => u t x) (Ici 1))
    (hd : ∀ t : ℝ, 1 < t → ∀ x, ∃ v : ℝ, HasDerivAt (fun s => u s x) v t ∧
      |v| ≤ C/t^((3:ℝ)/2)) :
    ∃ l : Ω → ℝ, ∀ t : ℝ, 1 ≤ t → ∀ x, |u t x-l x| ≤ 2*C/t^((1:ℝ)/2) := by
  let S := fun x => (fun t => u t x-2*C/t^((1:ℝ)/2)) '' Ici (1:ℝ)
  refine ⟨fun x => sSup (S x),?_⟩
  intro t ht x
  have up := tailEnvelope (C := C) (hu x) (by
    intro s hs
    obtain ⟨v,hv,hb⟩ := hd s hs x
    exact ⟨v,hv,(le_abs_self v).trans hb⟩)
  have lo := tailEnvelope (C := C) (u := fun s => -u s x) (hu x).neg (by
    intro s hs
    obtain ⟨v,hv,hb⟩ := hd s hs x
    exact ⟨-v,hv.neg,(neg_le_abs v).trans hb⟩)
  have mem : u t x-2*C/t^((1:ℝ)/2) ∈ S x := ⟨t,ht,rfl⟩
  have bound : ∀ y ∈ S x, y ≤ u t x+2*C/t^((1:ℝ)/2) := by
    rintro _ ⟨s,hs,rfl⟩
    rcases le_total s t with h|h
    · have tp := zero_lt_one.trans_le ht
      linarith only [lo hs ht h,show 0 ≤ 2*C/t^((1:ℝ)/2) by positivity]
    have sp := zero_lt_one.trans_le (mem_Ici.mp hs)
    linarith only [up ht hs h,show 0 ≤ 2*C/s^((1:ℝ)/2) by positivity]
  have lhs := le_csSup (show BddAbove (S x) from ⟨_,bound⟩) mem
  have rhs := csSup_le (show (S x).Nonempty from ⟨_,mem⟩) bound
  exact abs_le.mpr ⟨by linarith only [rhs],by linarith only [lhs]⟩

/-- A multiplicative lower bound on the derivative gives a positive limit
    even when the absolute tail estimate alone would allow zero. -/
theorem positiveLimit {u : ℝ → ℝ} {C l : ℝ} (hc : 0 ≤ C)
    (hu : ContinuousOn u (Ici 1)) (hp : ∀ t ∈ Ici (1:ℝ), 0 < u t)
    (hd : ∀ t : ℝ, 1 < t → ∃ v : ℝ, HasDerivAt u v t ∧ -(C/t^((3:ℝ)/2))*u t ≤ v)
    (hl : Tendsto u atTop (𝓝 l)) : 0 < l := by
  have H := tailEnvelope (C := C) (u := fun t => -log (u t))
    (hu.log (fun t ht => (hp t ht).ne')).neg (by
      intro t ht
      obtain ⟨v,hv,hb⟩ := hd t ht
      have ep := hp t ht.le
      refine ⟨_,(hv.log ep.ne').neg,?_⟩
      rw [neg_le,le_div_iff₀ ep]
      exact hb)
  apply (Real.exp_pos (log (u 1)-2*C)).trans_le
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have h := H (show (1:ℝ) ∈ Ici 1 from le_rfl) ht ht
  simp only [Real.one_rpow,div_one] at h
  have tp := zero_lt_one.trans_le ht
  apply (Real.le_log_iff_exp_le (hp t ht)).mp
  linarith only [h,show 0 ≤ 2*C/t^((1:ℝ)/2) by positivity]

end
end SpatialMemory.Strength
