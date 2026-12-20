module

public import SpatialMemory.EntropyBudget

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Filter Topology Selection
noncomputable section
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {k : F → Ω → E → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U B : ℝ}


theorem EntropyEvolution.targets (H : EntropyEvolution μ α β r k u G U B)
    {P : F → Type*} [∀ f, Fintype (P f)] (D : ∀ f, Data Ω (P f) S)
    {A : ∀ f, P f → Set S} {R : ∀ f, P f → Set E} {q : F → Ω → S → ℝ}
    (hr : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f t, 0 ≤ t →
      Integrable (fun x => entropy r (q f x)) μ ∧
      Integrable (fun x => entropy (q f x) (u f t x)) μ ∧
      totalH μ q u f t = (∫ x, entropy r (u f t x) ∂μ) - (∫ x, entropy r (q f x) ∂μ) ∧
      (∫ x, ∑ i, q f x i ∂μ) ≤ M ∧
      ∀ i, Integrable (fun x => q f x i) μ ∧ Integrable (fun x => u f t x i) μ := by
  obtain ⟨C,hC,hc⟩ := H.control
  let K := ∑ i, (r i * exp 1 - r i)
  refine ⟨C + |K|,add_nonneg hC (abs_nonneg _),?_⟩
  intro f t ht
  have hs := ((D f).target_iff μ (hD f) (q f)).mp (hq f)
  obtain ⟨v,hv,_,hi⟩ := (D f).exists_selected μ
  have hi' : Integrable (fun x => entropy (D f).r (q f x)) μ := by
    apply hi.congr
    filter_upwards [(D f).unique μ hv hs] with x hx
    exact congrArg (entropy (D f).r) hx
  have hs' := (D f).identity μ hs (hu f t ht) (by
    filter_upwards [H.box f t ht] with x hx i
    exact (hx i).1) hi' (by rw [hr f]; exact (hc f t ht).1)
  rw [hr f] at hi' hs'
  refine ⟨hi',hs'.1,hs'.2.1,?_,fun i => ⟨hs.1.1 i,(hu f t ht).1 i⟩⟩
  have hj : Integrable (fun x => ∑ i, q f x i) μ :=
    integrable_finsetSum _ fun i _ => hs.1.1 i
  have he : (∫ x, ∑ i, q f x i ∂μ) ≤ ∫ x, entropy r (q f x) + K ∂μ := by
    apply integral_mono_ae hj (hi'.add (integrable_const K))
    filter_upwards [hs.2.1] with x hx
    have h := excess_nonneg H.refPos (fun i => (hx i).le) (fun _ => 1)
    simp only [excess,dotProduct,one_mul] at h
    change ∑ i, q f x i ≤ entropy r (q f x) + K
    unfold K
    linarith
  rw [integral_add hi' (integrable_const K),integral_const] at he
  simp only [probReal_univ,one_smul] at he
  exact he.trans (add_le_add (hs'.2.2.trans (hc f t ht).2.2) (le_abs_self _))

end
end SpatialMemory
