module

public import SpatialMemory.Slice

@[expose] public section

namespace SpatialMemory
open Set MeasureTheory Filter Topology
noncomputable section
variable {P S F Ω : Type*} [Fintype P] [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Cells
variable {N : Cells P S} {s : F → ℝ → Sample Ω P S}

omit [Fintype S] in
theorem volume_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → P)
    (hm : ∀ p, MeasurableSet {x | tag x = p}) (C : Set P) :
    μ.real {x | tag x ∉ C} = omitted (fun _ : Unit => fun p =>
      μ.real {x | tag x = p}) C () := by
  classical
  let U := fun p => {x | tag x = p ∧ p ∉ C}
  have hu : {x | tag x ∉ C} = ⋃ p, U p := by ext; simp [U]
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  have hm' (p : P) : MeasurableSet (U p) := by
    by_cases h : p ∈ C
    · simp [U,h]
    · simpa [U,h] using hm p
  rw [hu,measureReal_iUnion_fintype hd hm']
  unfold omitted
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∈ C <;> simp [U,h]

def charge (μ : Measure Ω) (s : F → ℝ → Sample Ω P S)
    (f : F) (t : ℝ) (_ : Set P) (w : P → S → ℝ) := ∫ x, (s f t).pair w x ∂μ

def masses (μ : Measure Ω) (s : F → ℝ → Sample Ω P S)
    (f : F) : P → ℝ := (s f 0).mass μ

def Leaks (μ : Measure Ω) (N : Cells P S) (s : F → ℝ → Sample Ω P S) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ L : ℝ, 0 < L ∧ ∀ f t, t ∈ Icc 0 T →
      ∀ C, ∀ w ∈ N.Allowed C, |charge μ s f t C w - charge μ s f 0 C w| ≤
        L * omitted (masses μ s) C f

/-- The charge criterion suffices. The slice is taken inside a fixed
time window chosen before controlling the omitted volume. -/
theorem sufficient {a : ℝ} (ha : 0 < a)
    (hcol : Collection μ N (fun z : F × Ici a => s z.1 z.2))
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (budget : Budget (fun f t => ∫ x, N.gap (s f t) x ∂μ) (fun f t => (s f t).cost))
    (leak : Leaks μ N s) (hem : Emerging (masses μ s) N.Allowed (charge μ s)) :
    Attracted (fun f t => ∫ x, N.gap (s f t) x ∂μ) := by
  have hsum (f : F) : ∑ p, masses μ s f p = 1 := by
    have h := volume_sum μ (s f 0).cell (hm f) ∅
    simpa [omitted,masses,Sample.mass] using h.symm
  refine attraction_of_slices (fun _ _ => measureReal_nonneg) hsum budget hem leak ?_
  intro C _ r ε hr he
  obtain ⟨d,hd,H⟩ := hcol.test C hr he
  refine ⟨a,d,ha,hd,?_⟩
  intro f t ht hret ho hD hQ
  apply H (f,⟨t,ht⟩)
  · simpa [Sample.mass,hc,masses] using hret
  · refine ⟨?_,hD,hQ⟩
    change μ.real {x | (s f t).cell x ∉ C} < d
    rw [hc, volume_sum μ _ (hm f) C]
    exact ho

end Cells

end
end SpatialMemory
