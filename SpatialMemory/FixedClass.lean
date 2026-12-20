module

public import SpatialMemory.Criterion
public import SpatialMemory.BoundaryEntropy

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Selection Cells
noncomputable section

variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- With fixed tags a retained collection either has a positive omitted
volume independent of preparation or covers almost every site. In the
latter case its lifts are global conservation laws. -/
theorem fixed_emerging {s : F → ℝ → Sample Ω P S} {tag : Ω → P} {N : Cells P S}
    (hm : ∀ p, MeasurableSet {x | tag x = p}) (hc : ∀ f, (s f 0).cell = tag)
    (hz : ∀ C, (∀ᵐ x ∂μ, tag x ∈ C) → ∀ w, N.Lift C w → ∀ f,
      (∫ x, (s f 0).pair w x ∂μ) = 0) :
    Emerging (masses μ s) N.Allowed (charge μ s) := by
  intro C _ ε hε
  by_cases h : ∀ᵐ x ∂μ, tag x ∈ C
  · refine ⟨1,one_pos,?_⟩
    intro f _ w hw
    rw [charge,hz C h w hw.1 f,abs_zero]
    exact hε
  · have hp : 0 < μ.real {x | tag x ∉ C} := by
      refine lt_of_le_of_ne measureReal_nonneg ?_
      exact fun he => h (ae_iff.mpr ((measureReal_eq_zero_iff).mp he.symm))
    refine ⟨_,hp,?_⟩
    intro f hf
    have eq : μ.real {x | tag x ∉ C} = omitted (masses μ s) C f := by
      rw [volume_sum μ tag hm C]
      unfold omitted masses Sample.mass
      rw [hc f]
    exact False.elim (hf.not_ge eq.le)

variable {α β : E → S → ℕ} {r : S → ℝ} {enabled : P → Set E} {mobile : Set S}
    {tag : Ω → P} {κ : Ω → E → ℝ} {k : F → Ω → E → ℝ}
    {q : Ω → S → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U K : ℝ}
    {hr : ∀ i, 0 < r i}

/-- The fixed-class finite-time criterion using the entropy evolution,
the common preparation constraints and the original weak charge test.
Inactive sites use the same positive padding in the state and the target. -/
theorem fixed_entropy_test
    (V : Vessel μ α β r hr enabled mobile (fun _ => tag) κ k (fun _ => q) u G U K)
    (H : EntropyEvolution μ α β r k u G U K)
    {J : F → Type*} [∀ f, Fintype (J f)] (D : ∀ f, Data Ω (J f) S)
    {A : ∀ f, J f → Set S} {R : ∀ f, J f → Set E}
    (href : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) q)
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t))
    (test : ChargeTest μ mobile
      (frame μ α β r mobile (fun _ => tag) k (fun _ => q) u G) α β k)
    (hz : ∀ C, (∀ᵐ x ∂μ, tag x ∈ C) → ∀ w, (network α β r hr enabled mobile).Lift C w →
      ∀ f, (∫ x, w (tag x) ⬝ᵥ (u f 0 x - q x) ∂μ) = 0)
    (h : RestartData μ α β κ (fun _ _ => univ) (fun _ x => enabled (tag x))
      u (fun _ => mobile) U)
    (fixed : ∀ L I, Restart.FixedStart (Restart.project α L I) (Restart.project β L I))
    (ha : Act μ (fun _ _ => univ) u)
    {Q : S → ℝ} {m : ℝ} (hm : 0 < m)
    (hc : ∀ i ∈ mobile, m ≤ Q i ∧ ∀ x, q x i = Q i) :
    Attracted (totalH μ (fun _ => q) u) ↔
      ∃ T ≥ 0, ∃ B < m, ∀ f, totalH μ (fun _ => q) u f T ≤ B := by
  cases isEmpty_or_nonempty F with
  | inl he =>
    exact iff_of_true (fun _ _ => ⟨1,one_pos,fun f => isEmptyElim f⟩)
      ⟨0,le_rfl,0,hm,fun f => isEmptyElim f⟩
  | inr hn =>
    obtain ⟨f₀⟩ := hn
    obtain ⟨_,_,htarget⟩ := H.targets (q := fun _ => q) D href hD hq hu
    have budget := (H.budget (q := fun _ => q) D href hD hq hu).1
    refine entropy_test h fixed ha (V.target f₀) hm (fun _ => hc)
      (fun f t ht => (htarget f t ht.le).2.1) budget.decreasing ?_
    intro tail
    apply (criterion V H D href hD hq hu test tail).1.mpr
    exact fixed_emerging (V.meas f₀) (fun _ => rfl) hz

end
end SpatialMemory
