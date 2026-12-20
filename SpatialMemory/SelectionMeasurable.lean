module

public import SpatialMemory.SelectionLocal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω]

private theorem measurable_projection {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [ProperSpace X] [ProperSpace Y]
    [BorelSpace X] {G : Set (X × Y)} (hc : IsClosed G) :
    MeasurableSet (Prod.fst '' G) := by
  have he : G = ⋃ n : ℕ, Metric.closedBall (0 : X × Y) (n : ℝ) ∩ G := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,Metric.mem_closedBall]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      exact ⟨n,hn.le,hx⟩
    · rintro ⟨_,_,h⟩
      exact h
  rw [he,image_iUnion]
  exact MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall _ _).inter_right hc).image continuous_fst).measurableSet

theorem measurable_selected (K : Submodule ℝ (S → ℝ)) {q m : Ω → S → ℝ}
    (hq : ∀ x i, 0 < q x i) (hm : ∀ x i, 0 < m x i)
    (mq : Measurable q) (mm : Measurable m) :
    Measurable (fun x => selected K (q x) (m x)) := by
  apply measurable_of_isClosed
  intro A hA
  let G : Set (((S → ℝ) × (S → ℝ)) × (S → ℝ)) :=
    {z | z.2 ∈ A ∧ z.2 ∈ K ∧ ∀ v ∈ K,
      dualEnergy z.1.1 z.1.2 z.2 ≤ dualEnergy z.1.1 z.1.2 v}
  have hc : IsClosed G := by
    refine (hA.preimage continuous_snd).inter
      ((K.closed_of_finiteDimensional.preimage continuous_snd).inter ?_)
    change IsClosed {z : (((S → ℝ) × (S → ℝ)) × (S → ℝ)) | ∀ v ∈ K,
      dualEnergy z.1.1 z.1.2 z.2 ≤ dualEnergy z.1.1 z.1.2 v}
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (by unfold dualEnergy; fun_prop) (by unfold dualEnergy; fun_prop)
  have he : (fun x => selected K (q x) (m x)) ⁻¹' A =
      (fun x => (q x,m x)) ⁻¹' (Prod.fst '' G) := by
    ext x
    obtain ⟨hw,hl,hs⟩ := selected_spec K (hq x) (hm x)
    constructor
    · intro ha
      exact ⟨((q x,m x),selected K (q x) (m x)),⟨ha,hw,hl⟩,rfl⟩
    · rintro ⟨⟨y,z⟩,⟨ha,hk,hv⟩,hy⟩
      change y = (q x,m x) at hy
      subst y
      have heq := dualUnique K (hq x) hw hk hs (dualClass K _ _ _ hk hv)
      change selected K (q x) (m x) ∈ A
      rw [heq]
      exact ha
  rw [he]
  exact (mq.prodMk mm) (measurable_projection hc)

end
end SpatialMemory.Selection

