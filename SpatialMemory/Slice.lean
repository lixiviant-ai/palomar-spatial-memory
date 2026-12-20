module

public import SpatialMemory.Static

@[expose] public section
namespace SpatialMemory
open Set MeasureTheory Filter Topology Real
noncomputable section
variable {P S F Ω : Type*} [Fintype P] [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Cells
variable {N : Cells P S} {s : F → Sample Ω P S}

omit [Fintype P] in
/-- A non-realizable common mobile center cannot arise with small cost
if each retained type keeps a fixed positive volume. -/
theorem Collection.exclude (h : Collection μ N s) {C : Set P} {m : S → ℝ}
    (hm : ¬ N.Admissible C m) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, dist (s f).center m < d →
      (∀ p ∈ C, r ≤ (s f).mass μ p) → (s f).cost < d → False := by
  obtain ⟨K,hK,hp,ht⟩ := h.tight r hr
  obtain ⟨p,hpc,z,hz,hz'⟩ := N.separate hm hK hp
  obtain ⟨δ,hδ,hs⟩ := ht _ (half_pos hz)
  refine ⟨min (z/2) δ,lt_min (half_pos hz) hδ,?_⟩
  intro f hd hmass hc
  have hu := hs f (lt_min_iff.mp hc).2
  apply hu.not_ge
  refine (hmass p hpc).trans (measureReal_mono ?_)
  intro x hx
  change (s f).cell x = p at hx
  refine or_iff_not_imp_left.mpr ?_
  intro hv
  have hl := hz' _ (not_not.mp hv)
  rw [← hx] at hl
  exact le_of_not_gt fun hlow => by
    linarith [N.shift ((s f).cell x) m (s f).center ((s f).value x),
      (lt_min_iff.mp hd).1]

/-- Combine a finite list of type-specific bounds without requiring
any retained collection to exhaust the universe of possible types. -/
theorem jointBound (R : P → ℝ → Prop) (hm : ∀ p a b, a ≤ b → R p a → R p b)
    (hs : ∀ p, ∃ a : ℝ, 0 ≤ a ∧ R p a) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ p, R p a := by
  choose a ha using hs
  exact ⟨∑ p, a p,Finset.sum_nonneg fun p _ => (ha p).1,fun p => hm p (a p) _
    (Finset.single_le_sum (fun j _ => (ha j).1) (Finset.mem_univ p)) (ha p).2⟩

theorem Collection.control (h : Collection μ N s) {C : Set P} {m : S → ℝ}
    (hm : N.Admissible C m) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, dist (s f).center m < d →
      N.small μ C d (s f) → (∫ x, N.gap (s f) x ∂μ) < ε := by
  classical
  obtain ⟨w,hw,hzero⟩ := N.lift_from_center hm
  obtain ⟨U,hU,hvu⟩ := h.bounded
  let e := fun f x => N.gap (s f) x - (s f).pair w x
  obtain ⟨B,hB,hcap⟩ := jointBound
    (fun p B => ∀ f x, (s f).cell x = p → e f x ≤ B)
    (fun _ _ _ hl h f x hx => (h f x hx).trans hl) (by
      intro p
      obtain ⟨B,hB,hcap⟩ := compact_upper N.positive (w p) hU
      refine ⟨B,hB,fun f x hx => ?_⟩
      unfold e gap Sample.pair
      rw [hx]
      exact hcap _ (hvu f x) _ (h.positive f x))
  let η := ε / 4 / (B+1) / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hp,ht⟩ := h.tight η hη
  obtain ⟨L,hL,hbound⟩ := jointBound
    (fun p L => p ∈ C → ∀ f x, (s f).cell x = p → (s f).value x ∈ K →
      e f x ≤ ε/8 + L * N.loss p m ((s f).value x))
    (fun p l l' hle H hc f x hx hv => (H hc f x hx hv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (N.nonneg _ _ _)))) (by
      intro p
      by_cases hc : p ∈ C
      · obtain ⟨L,hL,hl⟩ := compact_defect (b := w p) N.positive hK hp (N.localLaw p)
          (N.cont p m) (fun _ _ => N.nonneg _ _ _) (fun v hv => hzero p hc v (hp v hv))
          (show 0 < ε/8 by positivity)
        refine ⟨L,hL,fun _ f x hx hv => ?_⟩
        unfold e gap Sample.pair
        rw [← hx] at hl ⊢
        exact hl _ hv _ (h.positive f x) (h.compatible f x)
      · exact ⟨0,le_rfl,fun h => False.elim (hc h)⟩)
  let z := ε/16/(L+1)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨a,ha,hsmall⟩ := ht z hz
  let b := ε/2/(‖w‖+1)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min (min η a) (min z b),lt_min (lt_min hη ha) (lt_min hz hb),?_⟩
  intro f hd hs
  have hbad := hsmall f (hs.2.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have ho := hs.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hn := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hi : (∫ x, e f x ∂μ) < 2 * (ε/4) := by
    apply integrate_defect ((h.integrable f).sub (h.pairing f w)) hB
      (by positivity : 0 < ε/4) (fun x => hcap _ f x rfl)
    have hvol := (measureReal_union_le _ _).trans_lt (add_lt_add ho hbad)
    rw [show η + η = ε / 4 / (B + 1) by unfold η; ring] at hvol
    refine lt_of_le_of_lt (measureReal_mono ?_) hvol
    intro x hx
    by_contra hx'
    obtain ⟨hc,hk,hl⟩ := (not_or.mp hx').imp_right (fun h => not_or.mp h)
    have he' := hbound _ (not_not.mp hc) f x rfl (not_not.mp hk)
    have ht' := N.shift ((s f).cell x) m (s f).center ((s f).value x)
    have hlt := not_le.mp hl
    have hz' : z * (L+1) = ε/16 := div_mul_cancel₀ _ (by positivity)
    have hsum : N.loss ((s f).cell x) m ((s f).value x) ≤ 2*z := by linarith
    change ε/4 < e f x at hx
    linarith [mul_le_mul_of_nonneg_left hsum hL]
  have hpair := small.pair_bound N hs hw
  have hq : |∫ x, (s f).pair w x ∂μ| < ε/2 := by
    apply hpair.trans_le
    rw [← le_div_iff₀ (by positivity : 0 < ‖w‖ + 1)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  unfold e at hi
  rw [integral_sub (h.integrable f) (h.pairing f w)] at hi
  linarith [(abs_lt.mp hq).2]


/-- A single smallness tolerance works on a whole stratum, without
choosing a convergent sequence of target fields. -/
theorem Collection.test (h : Collection μ N s) (C : Set P) {r ε : ℝ}
    (hr : 0 < r) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, (∀ p ∈ C, r ≤ (s f).mass μ p) →
      N.small μ C d (s f) → (∫ x, N.gap (s f) x ∂μ) < ε := by
  obtain ⟨K,hK,hc⟩ := h.centers
  refine compact_test hK (fun f => (s f).center) hc
    (fun d f => (∀ p ∈ C, r ≤ (s f).mass μ p) ∧ N.small μ C d (s f))
    (fun _ _ hl _ H => ⟨H.1,small.mono N hl H.2⟩)
    (fun f => (∫ x, N.gap (s f) x ∂μ) < ε) ?_ |>.imp fun d H =>
      ⟨H.1,fun f hp hs => H.2 f ⟨hp,hs⟩⟩
  intro m _
  by_cases hm : N.Admissible C m
  · obtain ⟨d,hd,H⟩ := h.control hm he
    exact ⟨d,hd,fun f hdist hs => H f hdist hs.2⟩
  · obtain ⟨d,hd,H⟩ := h.exclude hm hr
    exact ⟨d,hd,fun f hdist hs => False.elim (H f hdist hs.1 hs.2.2.1)⟩

end Cells

end
end SpatialMemory
