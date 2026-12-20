module

public import SpatialMemory.Closure
public import SpatialMemory.Activation

@[expose] public section

namespace SpatialMemory

open MeasureTheory Set
noncomputable section
variable {Ω B S E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Sites with usable rates, grouped by the same finite signature. -/
def sites (tag : Ω → B) (bad : Set Ω) (b : B) : Set Ω :=
  {x | tag x = b ∧ x ∉ bad}

def large (μ : Measure Ω) (tag : Ω → B) (bad : Set Ω) (η : ℝ) : Set B :=
  {b | η ≤ μ.real (sites tag bad b)}

/-- Discarding small categories costs at most one threshold per category,
even if the categories depend on the preparation. -/
theorem discard [Finite B] (tag : Ω → B) (bad : Set Ω) {η : ℝ} (he : 0 < η) :
    μ.real {x | x ∈ bad ∨ tag x ∉ large μ tag bad η} ≤ μ.real bad + Nat.card B * η := by
  classical
  let _ := Fintype.ofFinite B
  let rare := fun b => if b ∈ large μ tag bad η then (∅ : Set Ω) else sites tag bad b
  have h (b : B) : μ.real (rare b) ≤ η := by
    unfold rare
    split
    · simpa using he.le
    · rename_i hn
      exact (not_le.mp hn).le
  have hs : {x | x ∈ bad ∨ tag x ∉ large μ tag bad η} ⊆ bad ∪ ⋃ b, rare b := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inl hb
    · have hn := Or.resolve_left hx hb
      refine Or.inr (mem_iUnion.mpr ⟨tag x,?_⟩)
      simp [rare,hn,sites,hb]
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le rare).trans ?_)))
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

/-- A quantitative witness for a mobile part. All local siphons with
that mobile part are hit at the same site. -/
def Hit (src dst : E → Set S) (M J : Set S) (b : Bin S E) : Prop :=
  ∀ Z, Siphon src dst b Z → Z ∩ M = J → ∃ i ∈ Z, i ∈ b.seeded

/-- Positive mass of witnesses survives discarding rare and unreliable sites.
The intersection is taken before spreading, so no independence is used. -/
theorem retained_witness [Finite B] (tag : Ω → B) (bad : Set Ω) {η : ℝ} (he : 0 < η)
    (P : B → Prop) (hp : μ.real bad + Nat.card B * η < μ.real {x | P (tag x)}) :
    ∃ b ∈ large μ tag bad η, P b := by
  by_contra h
  have hs : {x | P (tag x)} ⊆ {x | x ∈ bad ∨ tag x ∉ large μ tag bad η} :=
    fun x hx => Or.inr fun hb => h ⟨tag x,hb,hx⟩
  exact (not_lt.mpr ((measureReal_mono hs).trans (discard tag bad he))) hp

/-- A positive lower bound on the integral of the capped minimum provides
a set of witnesses with an explicit volume. -/
theorem witnesses {σ : Ω → ℝ} (hi : Integrable σ μ) (hu : ∀ x, σ x ≤ 1)
    {δ : ℝ} (hl : 2*δ ≤ ∫ x, σ x ∂μ) :
    δ ≤ μ.real {x | δ < σ x} := by
  let U := {x | δ < σ x}
  let V := toMeasurable μ U
  have hv : MeasurableSet V := measurableSet_toMeasurable μ U
  let f := V.indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const _).indicator hv
  have hδ : 0 ≤ δ ∨ δ < 0 := le_or_gt _ _
  rcases hδ with hd|hd
  · have hb : σ ≤ fun x => δ + f x := by
      intro x
      change σ x ≤ δ + f x
      by_cases h : x ∈ V
      · unfold f
        rw [indicator_of_mem h]
        linarith [hu x]
      · have hn : σ x ≤ δ := not_lt.mp fun h' => h (subset_toMeasurable μ U h')
        unfold f
        rw [indicator_of_notMem h,add_zero]
        exact hn
    have h := integral_mono hi ((integrable_const δ).add hf) hb
    change (∫ x, σ x ∂μ) ≤ ∫ x, δ + f x ∂μ at h
    rw [integral_add (integrable_const δ) hf,integral_const,probReal_univ,one_smul] at h
    have he : (∫ x, f x ∂μ) = μ.real U := by
      unfold f
      rw [integral_indicator hv,setIntegral_const,smul_eq_mul,mul_one]
      simp [V,Measure.real]
    rw [he] at h
    change δ ≤ μ.real U
    linarith
  · exact hd.le.trans measureReal_nonneg

end
end SpatialMemory
