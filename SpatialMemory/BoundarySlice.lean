module

public import SpatialMemory.Attraction
public import SpatialMemory.Persistence

@[expose] public section
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SpatialMemory

variable {S Ω F : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} {u : F → ℝ → Ω → S → ℝ}
    {H D : F → ℝ → ℝ} {M : Set S}

/-- If joint persistence fails, one fixed mobile has no late mean floor. -/
theorem missing_mean (h : ¬ Pers μ (fun _ => M) u) :
    ∃ i ∈ M, ∀ a > 0, ∀ m > 0, ∃ f t, a ≤ t ∧
      (∫ x, u f t x i ∂μ) < m := by
  by_contra! hb
  apply h
  have P (s : Set S) (hs : s.Finite) (hsub : s ⊆ M) : Pers μ (fun _ => s) u := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ h => False.elim h⟩
    | @insert i s _ _ ih =>
      obtain ⟨a,ha,m,hm,hz⟩ := hb i (hsub (mem_insert _ _))
      obtain ⟨b,n,hb,hn,hg⟩ := ih (subset_trans (subset_insert _ _) hsub)
      refine ⟨max a b,min m n,ha.trans_le (le_max_left _ _),lt_min hm hn,?_⟩
      intro f t ht j hj
      rcases hj with rfl | hj
      · exact (min_le_left _ _).trans (hz f t ((le_max_left _ _).trans ht))
      · exact (min_le_right _ _).trans (hg f t ((le_max_right _ _).trans ht) _ hj)
  exact P M (Set.toFinite M) (Subset.rfl)

/-- Low dissipation and low mobile mass occur at the same time.
The delay length is selected from the integrated budget before the
failure of persistence is tested at an exponentially small mean. -/
theorem boundary_slices (h : ¬ Pers μ (fun _ => M) u) (b : Budget H D)
    (loss : ∀ L > 0, ∃ c > 0, ∀ f i, i ∈ M → ∀ t > L,
      ∀ s ∈ Icc (t-L) t, (∫ x, u f s x i ∂μ) ≤ c * (∫ x, u f t x i ∂μ)) :
    ∃ i ∈ M, ∀ ε > 0, ∃ f s, 0 < s ∧ D f s < ε ∧
      (∫ x, u f s x i ∂μ) < ε := by
  obtain ⟨i,hi,hfail⟩ := missing_mean h
  obtain ⟨B,hB,hbound⟩ := b.bound
  refine ⟨i,hi,?_⟩
  intro ε he
  let L := (B+1)/ε
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨c,hc,hl⟩ := loss L hL
  obtain ⟨f,t,ht,hm⟩ := hfail (L+1) (by positivity) (ε/c) (by positivity)
  have hp : 0 < t-L := by linarith
  have hz : t-L ≤ t := by linarith
  have low : ∃ s ∈ Icc (t-L) t, D f s < ε := by
    by_contra! bad
    obtain ⟨hint,hb⟩ := hbound f _ _ hp hz
    have hh := setIntegral_mono_on (integrableOn_const (s := Icc (t-L) t)
      (μ := volume) (C := ε) (isCompact_Icc.measure_lt_top.ne)) hint measurableSet_Icc bad
    rw [setIntegral_const, Real.volume_real_Icc_of_le hz, smul_eq_mul,
      sub_sub_cancel, show L * ε = B+1 from div_mul_cancel₀ _ he.ne'] at hh
    linarith
  obtain ⟨s,hs,hd⟩ := low
  refine ⟨f,s,hp.trans_le hs.1,hd,(hl f i hi t (by linarith) s hs).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hc).mp hm

end SpatialMemory

