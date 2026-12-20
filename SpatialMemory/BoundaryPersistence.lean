module

public import SpatialMemory.RestartFamily

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace SpatialMemory

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {U : ℝ}
    {M : F → Set S} {A : F → Ω → Set S} {D : F → Ω → Set E}
    {u : F → ℝ → Ω → S → ℝ} {k : Ω → E → ℝ}

/-- Restart data. The only heat comparison here is the unit-delay
Neumann lower bound. Sitewise integral equations use the original
reactant concentrations, including all mobile factors. -/
structure RestartData (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (A : F → Ω → Set S) (D : F → Ω → Set E) (u : F → ℝ → Ω → S → ℝ)
    (M : F → Set S) (U : ℝ) : Prop where
  measurable : ∀ e, Measurable fun x => k x e
  rate : ∀ f x, ∀ e ∈ D f x, 0 < k x e ∧ k x e ≤ U
  enabled : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x
  cycles : ∀ f x, Restart.Cycles α β (D f x)
  mobile : ∀ f x, M f ⊆ A f x
  integrable : ∀ f t, 0 < t → ∀ i ∈ M f, Integrable (fun x => u f t x i) μ
  nonneg : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i
  upper : ∀ f t, 0 < t → ∀ x i, u f t x i ≤ U
  heat : ∃ c > 0, ∀ f t, 0 < t → ∀ i ∈ M f, ∀ x,
    c * (∫ y, u f t y i ∂μ) ≤ u f (t+1) x i
  equation : ∀ f x s T, 0 < s → 0 ≤ T →
    Restart.Immobile α β (D f x) (A f x \ M f) (k x) (fun t => u f (s+t) x) T

/-- The persistence equivalence for varying local laws and active lists,
using the fixed-start permanence input on projected networks. -/
theorem persistence_iff (h : RestartData μ α β k A D u M U)
    (fixed : ∀ L I, Restart.FixedStart (Restart.project α L I) (Restart.project β L I))
    (ha : Act μ A u) : Pers μ M u ↔ Tail μ A u := by
  classical
  refine ⟨?_, fun ht => ht.persistent h.mobile h.integrable h.nonneg⟩
  rintro ⟨a,m,ha0,hm,hp⟩
  obtain ⟨c,hc,hheat⟩ := h.heat
  let s := a+1
  have hs : 0 < s := by unfold s; linarith
  have mobile (f : F) (t : ℝ) (ht : s ≤ t) (i : S) (hi : i ∈ M f) (x : Ω) :
      c*m ≤ u f t x i := by
    have hz : a ≤ t - 1 := by unfold s at ht; linarith
    have he := hheat f (t-1) (ha0.trans_le hz) i hi x
    rw [sub_add_cancel] at he
    exact (mul_le_mul_of_nonneg_left (hp f _ hz i hi) hc.le).trans he
  refine ⟨s,hs,?_⟩
  intro ε he
  obtain ⟨r,hr,hsmall⟩ := rateTails_of_measurable (μ := μ) h.measurable (ε/2) (half_pos he)
  obtain ⟨d,hd,hstart⟩ := ha s (s+1) hs (by linarith) (ε/2) (half_pos he)
  obtain ⟨b,hb,H⟩ := Restart.common_floor fixed hr (mul_pos hc hm) hd (U := U)
  refine ⟨min b (c*m), lt_min hb (mul_pos hc hm), ?_⟩
  intro f t ht
  let bad := {x | ∃ e, 0 < k x e ∧ k x e < r}
  let low := {x | ∃ i ∈ A f x, u f s x i < d}
  have sub : {x | ∃ i ∈ A f x, u f t x i < min b (c*m)} ⊆ bad ∪ low := by
    rintro x ⟨i, hi, hlt⟩
    by_contra hn
    have h1 : x ∉ bad := fun hx => hn (Or.inl hx)
    have h2 : x ∉ low := fun hx => hn (Or.inr hx)
    by_cases hi' : i ∈ M f
    · exact (lt_min_iff.mp hlt).2.not_ge (mobile f t ht i hi' x)
    have hT : 0 ≤ t - s := sub_nonneg.mpr ht
    have B := H _ _ (h.cycles f x) (k x) (by
      intro e he
      have z := h.rate f x e he
      exact ⟨le_of_not_gt fun l => h1 ⟨e,z.1,l⟩,z.2⟩)
      _ hT _ (h.equation f x s (t-s) hs hT) (by
        intro j hj
        rw [add_zero]
        exact le_of_not_gt fun l => h2 ⟨j,hj.1,l⟩)
      (fun τ hτ j => h.upper f _ (add_pos_of_pos_of_nonneg hs hτ.1) x j)
      (by
        intro τ hτ e he j hj nj
        exact mobile f (s+τ) (by linarith [hτ.1]) j
          (Classical.byContradiction fun hno => nj ⟨h.enabled f x e he hj,hno⟩) x)
      i ⟨hi,hi'⟩
    rw [add_sub_cancel] at B
    exact (lt_min_iff.mp hlt).1.not_ge B
  have lo : μ.real low < ε/2 := hstart f s ⟨le_rfl, by linarith⟩
  refine (measureReal_mono sub).trans_lt ((measureReal_union_le bad low).trans_lt ?_)
  linarith

end SpatialMemory

