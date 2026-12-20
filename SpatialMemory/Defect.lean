module

public import SpatialMemory.Fenchel

@[expose] public section

namespace SpatialMemory
open Set Real
noncomputable section
variable {S : Type*} [Fintype S] {r b : S → ℝ}

/-- A uniform upper bound for the entropy gap after subtracting a charge.
The bound is independent of q, even when the target profiles are unbounded
as a family. -/
theorem compact_upper (hr : ∀ i, 0 < r i) (b : S → ℝ)
    {K : Set (S → ℝ)} (hc : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ K, ∀ q : S → ℝ, (∀ i, 0 ≤ q i) →
      entropy r v - entropy r q - b ⬝ᵥ (v-q) ≤ B := by
  obtain ⟨B,hB⟩ := (hc.image (excess_continuous hr b)).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun v hv q hq => ?_⟩
  exact (charge_excess (u := v) (b := b) (w := b) hr hq (by simp)).trans
    ((hB (mem_image_of_mem _ hv)).trans (le_max_left _ _))

/-- On a compact positive box, local dissipation going to zero forces the
entropy defect to go to zero from above, uniformly over compatible targets.
Only exact zero-dissipation points need a logarithmic lift. -/
theorem compact_defect (hr : ∀ i, 0 < r i) {K : Set (S → ℝ)} (hc : IsCompact K)
    (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (L : Submodule ℝ (S → ℝ)) {D : (S → ℝ) → ℝ} (hd : Continuous D)
    (hn : ∀ v ∈ K, 0 ≤ D v)
    (hzero : ∀ v ∈ K, D v = 0 → (fun i => log (v i / r i)) - b ∈ L)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ K, ∀ q : S → ℝ, (∀ i, 0 ≤ q i) →
      (∀ k ∈ L, k ⬝ᵥ (v-q) = 0) →
      entropy r v - entropy r q - b ⬝ᵥ (v-q) ≤ ε + C * D v := by
  let F := ⋂ w : S → ℝ, ⋂ (_ : w - b ∈ L), {v | ε ≤ excess r w v}
  have hf : IsClosed F :=
    isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const (excess_continuous hr w)
  have bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ K ∩ F, ∀ q : S → ℝ, (∀ i, 0 ≤ q i) →
      entropy r v - entropy r q - b ⬝ᵥ (v-q) ≤ C * D v := by
    by_cases h : (K ∩ F).Nonempty
    · obtain ⟨v,hv,hmin⟩ := (hc.inter_right hf).exists_isMinOn h hd.continuousOn
      have hvp : 0 < D v := by
        apply lt_of_le_of_ne (hn v hv.1)
        intro hz
        have hm : ε ≤ excess r (fun i => log (v i / r i)) v :=
          mem_iInter.mp (mem_iInter.mp hv.2 _) (hzero v hv.1 hz.symm)
        exact he.not_ge (hm.trans_eq (excess_at_log hr (hp v hv.1)))
      obtain ⟨B,hB,hbound⟩ := compact_upper hr b hc
      refine ⟨B / D v,div_nonneg hB hvp.le,?_⟩
      intro u hu q hq
      calc
        _ ≤ B := hbound u hu.1 q hq
        _ = B / D v * D v := (div_mul_cancel₀ _ hvp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmin hu) (div_nonneg hB hvp.le)
    · exact ⟨0,le_rfl,fun v hv => False.elim (h ⟨v,hv⟩)⟩
  obtain ⟨C,hC,H⟩ := bound
  refine ⟨C,hC,?_⟩
  intro v hv q hq hk
  by_cases h : v ∈ F
  · exact (H v ⟨hv,h⟩ q hq).trans (le_add_of_nonneg_left he.le)
  · simp only [F, mem_iInter, mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨w,hw,hl⟩ := h
    exact (charge_excess hr hq (hk _ hw)).trans
      (hl.le.trans (le_add_of_nonneg_right (mul_nonneg hC (hn v hv))))

end
end SpatialMemory
