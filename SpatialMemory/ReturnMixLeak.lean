module
public import SpatialMemory.ReturnMix
public import SpatialMemory.LeakageFlux

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology Real Cells Selection
noncomputable section

variable {Ω P S E F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Cells P S}
  {s : F → ℝ → Sample Ω P S} {α β : E → S → ℕ} {k : F → Ω → E → ℝ}


private theorem liftCancellation {D : Set E} {k₀ : E → ℝ} {v b : S → ℝ}
    (hk : ∀ e, k₀ e ≠ 0 → e ∈ D)
    (hb : ∀ e ∈ D, (∑ i, (α e i:ℝ)*b i) = ∑ i, (β e i:ℝ)*b i) :
    b ⬝ᵥ reaction α β k₀ v = 0 := by
  unfold dotProduct reaction
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : k₀ e = 0
  · simp [h]
  calc
    _ = k₀ e * mono v (α e) * ((∑ i, (β e i:ℝ)*b i) - ∑ i, (α e i:ℝ)*b i) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [hb e (hk e h),sub_self,mul_zero]


/-- Uniform spatial integrability of the reaction magnitudes integrated
over unit windows. The bound need not hold separately at every time. -/
def unitReactionUI (μ : Measure Ω) (s : F → ℝ → Sample Ω P S)
    (α β : E → S → ℕ) (k : F → Ω → E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f a, 0 ≤ a →
    ∀ U, MeasurableSet U → μ.real U < δ →
    let g := fun b x => ∑ i, |reaction α β (k f x) ((s f b).value x) i|
    (∀ᵐ b ∂volume.restrict (Icc a (a+1)), IntegrableOn (g b) U μ) ∧
    IntegrableOn (fun b => ∫ x in U, g b x ∂μ) (Icc a (a+1)) volume ∧
    (∫ b in Icc a (a+1), ∫ x in U, g b x ∂μ) ≤ ε

/-- Small spatial sets give small drift on finite time horizons.
The input balance is tested on arbitrary subintervals of length at most one.
The unit-window bound on magnitudes alone does not give time measurability
of the averaged signed flux. -/
theorem smallLeaksOfReactions {D : P → Set E}
    (hlaw : ∀ p, ∀ b ∈ N.laws p, ∀ e ∈ D p,
      (∑ i, (α e i : ℝ)*b i) = ∑ i, (β e i : ℝ)*b i)
    (he : ∀ f x e, k f x e ≠ 0 → e ∈ D ((s f 0).cell x))
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (ui : unitReactionUI μ s α β k)
    (bal : ∀ f a t, 0 ≤ a → t ∈ Icc a (a+1) →
      ∀ w : P → S → ℝ, (∀ p q, ∀ i ∈ N.mobile, w p i = w q i) →
      let flux := fun (b : ℝ) (x : Ω) =>
        w ((s f b).cell x) ⬝ᵥ reaction α β (k f x) ((s f b).value x)
      Integrable ((s f t).pair w) μ ∧
      (∀ᵐ b ∂volume.restrict (Icc a t), Integrable (flux b) μ) ∧
      IntegrableOn (fun b => ∫ x, flux b x ∂μ) (Icc a t) volume ∧
      (∫ x, (s f t).pair w x ∂μ) - (∫ x, (s f a).pair w x ∂μ) =
        ∫ b in Icc a t, ∫ x, flux b x ∂μ) :
    SmallLeaks μ N s := by
  apply smallLeaksOfUnit
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := ui ε hε
  refine ⟨δ,hδ,?_⟩
  intro f a t ha ht C hC w hw
  let B := {x | (s f 0).cell x ∉ C}
  have hmB : MeasurableSet B := by
    have hb : B = ⋃ p : {p // p ∉ C}, {x | (s f 0).cell x = p.val} := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨⟨(s f 0).cell x,hx⟩,rfl⟩, fun hx => by
        obtain ⟨p,hp⟩ := mem_iUnion.mp hx
        exact fun hC => p.property ((show (s f 0).cell x = p.val from hp) ▸ hC)⟩
    rw [hb]
    exact MeasurableSet.iUnion fun p => hm _ _
  have hmass : μ.real B = omitted (masses μ s) C f := volume_sum μ _ (hm f) C
  have hnorm (p : P) (i : S) : |w p i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (w p) i).trans ((norm_le_pi_norm w p).trans hw.2)
  obtain ⟨hi,hg,hg'⟩ := h f a ha B hmB (hmass.trans_lt hC)
  let g := fun b x => ∑ i, |reaction α β (k f x) ((s f b).value x) i|
  have hsub : Icc a t ⊆ Icc a (a+1) := Icc_subset_Icc_right ht.2
  have bound : (∫ b in Icc a t, ∫ x in B, g b x ∂μ) ≤ ε := by
    refine (setIntegral_mono_set hg ?_ (Filter.Eventually.of_forall fun _ hx => hsub hx)).trans hg'
    exact Filter.Eventually.of_forall fun b => integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold Cells.charge
  obtain ⟨_,hspace,htime,hbal⟩ := bal f a t ha ht w hw.1.2.1
  rw [hbal]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_ae htime.integrable.abs (hg.mono_set hsub) ?_).trans bound
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hi, hspace] with b hb hf
  apply abs_integral_le_integral_abs.trans
  rw [← integral_indicator hmB]
  apply integral_mono_ae hf.abs
    (integrable_indicator_iff hmB |>.mpr hb)
  apply Filter.Eventually.of_forall
  intro x
  simp only [hc]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hnorm _ _)
  rw [indicator_of_notMem hx,liftCancellation (he f x)
    (hlaw _ _ (hw.1.1 _ (not_not.mp hx))),abs_zero]

end
end SpatialMemory.Strength
