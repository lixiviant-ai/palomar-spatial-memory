module

public import SpatialMemory.EntropyEvolution
public import SpatialMemory.Attraction

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Filter Topology Selection
noncomputable section
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {k : F → Ω → E → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U B : ℝ}


theorem EntropyEvolution.control (H : EntropyEvolution μ α β r k u G U B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f t, 0 ≤ t →
      Integrable (fun x => entropy r (u f t x)) μ ∧
      (∫ x, entropy r (u f t x) ∂μ) ∈ Icc 0 C := by
  obtain ⟨C,hC,hc⟩ := entropy_upper H.refPos U
  refine ⟨C,hC,?_⟩
  intro f t ht
  have hm := ((entropy_continuous H.refPos).measurable.comp (H.meas f t ht)).aestronglyMeasurable (μ := μ)
  have hb : ∀ᵐ x ∂μ, ‖entropy r (u f t x)‖ ≤ C := by
    filter_upwards [H.box f t ht] with x hx
    have hz : shift r (u f t x) 0 = u f t x := by ext; simp [shift]
    simpa [hz] using hc _ (fun i => (hx i).1) (fun i => (hx i).2) 0 le_rfl zero_le_one
  have hi : Integrable (fun x => entropy r (u f t x)) μ :=
    (integrable_const C).mono' hm hb
  refine ⟨hi,integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [H.box f t ht] with x hx
    exact (entropy_positive H.refPos (fun i => (hx i).1)).1
  · have he : (∫ x, entropy r (u f t x) ∂μ) ≤ ∫ _ : Ω, C ∂μ := by
      apply integral_mono_ae hi (integrable_const C)
      filter_upwards [hb] with x hx
      exact (le_abs_self _).trans hx
    simpa using he

theorem EntropyEvolution.integral_nonneg (H : EntropyEvolution μ α β r k u G U B)
    (f : F) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ t in Icc a b, totalD μ α β r k u G f t := by
  apply integral_nonneg_of_ae
  have hh := H.interior f a b ha hab
  unfold slab at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with t ht
  apply integral_nonneg_of_ae
  filter_upwards [ht] with x hx
  exact diss_nonneg H.refPos (fun e => (hx.2.2.1 e).1) (fun i => (hx.1 i).1.le) hx.2.1 α β

theorem EntropyEvolution.budget (H : EntropyEvolution μ α β r k u G U B)
    {P : F → Type*} [∀ f, Fintype (P f)] (D : ∀ f, Data Ω (P f) S)
    {A : ∀ f, P f → Set S} {R : ∀ f, P f → Set E} {q : F → Ω → S → ℝ}
    (hr : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t)) :
    Budget (totalH μ q u) (totalD μ α β r k u G) ∧
    ∀ f a b, 0 ≤ a → a ≤ b →
      (∀ᵐ t ∂volume.restrict (Icc a b), Integrable
        (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ) ∧
      totalH μ q u f b + (∫ t in Icc a b, totalD μ α β r k u G f t) ≤ totalH μ q u f a := by
  obtain ⟨C,hC,hc⟩ := H.control
  have hid (f : F) (t : ℝ) (ht : 0 ≤ t) :
      totalH μ q u f t = (∫ x, entropy r (u f t x) ∂μ) - ∫ x, entropy r (q f x) ∂μ := by
    have hs := ((D f).target_iff μ (hD f) (q f)).mp (hq f)
    obtain ⟨v,hv,_,hi⟩ := (D f).exists_selected μ
    have hi' : Integrable (fun x => entropy (D f).r (q f x)) μ := by
      apply hi.congr
      filter_upwards [(D f).unique μ hv hs] with x hx
      exact congrArg (entropy (D f).r) hx
    rw [← hr f]
    refine ((D f).identity μ hs (hu f t ht) ?_ hi' ?_).2.1
    · filter_upwards [H.box f t ht] with x hx i
      exact (hx i).1
    · rw [hr f]
      exact (hc f t ht).1
  have hsub (f : F) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      totalH μ q u f b + (∫ t in Icc a b, totalD μ α β r k u G f t) ≤ totalH μ q u f a := by
    rw [hid f b (ha.trans hab),hid f a ha]
    linarith only [(H.dissipation f ha hab).2.2]
  refine ⟨⟨?_,C,hC,?_⟩,fun f a b ha hab => ⟨(H.dissipation f ha hab).2.1,hsub f a b ha hab⟩⟩
  · intro f a ha b _ hab
    exact (le_add_of_nonneg_right (H.integral_nonneg f ha hab)).trans (hsub f a b ha hab)
  · intro f a b ha hab
    exact ⟨(H.dissipation f ha.le hab).1,(H.dissipation f ha.le hab).2.2.trans
      ((sub_le_self _ (hc f b (ha.le.trans hab)).2.1).trans (hc f a ha.le).2.2)⟩

end
end SpatialMemory
