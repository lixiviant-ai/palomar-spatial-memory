module

public import SpatialMemory.BoundarySite

@[expose] public section
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SpatialMemory.Boundary
open Selection
variable {S E B Ω F : Type*} [Fintype S] [Fintype E] [MetricSpace B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : S → ℝ}

/-- The joint law uses the original mark paired with the observed boxed profile.
The compact mark space can include discrete types, rates and projected invariants.
All common continuous integrals and all continuous local constraints survive. -/
theorem boxed_law {mark : Ω → B} (hm : Measurable mark)
    {α β : E → S → ℕ} {r : S → ℝ} (hr : ∀ i, 0 < r i)
    {k : C(B,E → ℝ)} (hk : ∀ b e, 0 ≤ k b e)
    {v : F → ℝ → Ω → Icc (0 : S → ℝ) U} (hv : ∀ f t, Measurable (v f t))
    {M : Set S} {q : Ω → S → ℝ} {Q : S → ℝ}
    (hq : ∀ x i, 0 < q x i) (hqM : ∀ i ∈ M, ∀ x, q x i = Q i)
    {G : F → ℝ → Ω → S → ℝ}
    (hG : ∀ f t, 0 < t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ G f t x i)
    (fail : ¬ Pers μ (fun _ => M) (fun f t x => (v f t x).val))
    (back : ∀ L > 0, ∃ c > 0, ∀ f i, i ∈ M → ∀ t > L,
      ∀ s ∈ Icc (t-L) t, (∫ x, (v f s x).val i ∂μ) ≤ c * (∫ x, (v f t x).val i ∂μ))
    (hD : ∀ f t, 0 < t →
      Integrable (fun x => diss α β r (k (mark x)) (v f t x).val (G f t x)) μ)
    (hH : ∀ f t, 0 < t → Integrable (fun x => entropy (q x) (v f t x).val) μ)
    (budget : Budget (totalH μ (fun _ => q) (fun f t x => (v f t x).val))
      (totalD μ α β r (fun _ x => k (mark x)) (fun f t x => (v f t x).val) G))
    {A : ℝ} (energy : ∀ f t, 0 < t →
      (∫ x, entropy r (v f t x).val - A ∂μ) = ∫ x, entropy (q x) (v f t x).val ∂μ)
    (poincare : ∃ C > 0, ∀ f t, 0 < t → ∀ i ∈ M,
      (∫ x, (v f t x).val i * (v f t x).val i ∂μ) - (∫ x, (v f t x).val i ∂μ)^2 ≤
      C * totalD μ α β r (fun _ x => k (mark x)) (fun a b x => (v a b x).val) G f t) :
    ∃ i ∈ M, ∃ p : ProbabilityMeasure (Site B U),
      (∃ a : ℕ → F, ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
        Tendsto (fun n => joint μ mark (v (a n) (b n)) hm (hv _ _)) atTop (𝓝 p)) ∧
      (∀ g : C(Site B U,ℝ), ∀ c : ℝ, (∀ f t, 0 < t →
        (∫ x, g (mark x,v f t x) ∂μ) = c) → expect g p = c) ∧
      (∀ g : C(Site B U,ℝ), (∀ f t, 0 < t → ∀ᵐ x ∂μ, g (mark x,v f t x) = 0) →
        ∀ᵐ z ∂(p : Measure (Site B U)), g z = 0) ∧
      (∀ j ∈ M, ∀ᵐ z ∂(p : Measure (Site B U)), value z j = expect (coord j) p) ∧
      (∀ᵐ z ∂(p : Measure (Site B U)), value z i = 0) ∧
      (∀ᵐ z ∂(p : Measure (Site B U)), ∀ e, 0 < k z.1 e →
        mono (value z / r) (α e) = mono (value z / r) (β e)) ∧
      Q i ≤ expect (cost hr A) p := by
  let law := fun f t => joint μ mark (v f t) hm (hv f t)
  have J (f : F) (t : ℝ) (g : C(Site B U,ℝ)) :
      expect g (law f t) = ∫ x, g (mark x,v f t x) ∂μ := joint_expect g hm (hv f t)
  have nloss (z : Site B U) : 0 ≤ loss α β r k z :=
    Finset.sum_nonneg fun e _ => edge_nonneg hr hk z e
  obtain ⟨i,hi,p,hlim,hcommon,hconst,hzero,hl,hcost⟩ :=
    boundary_law fail budget back law coord (loss α β r k) (cost hr A) Q
      (fun i _ z => z.2.property.1 i) nloss
      (fun f t _ i _ => J f t (coord i))
      (fun f t ht => (J f t _).trans (energy f t ht))
      (by
        intro f t ht
        rw [J]
        refine integral_mono_of_nonneg (.of_forall fun x => nloss _) (hD f t ht) ?_
        filter_upwards [hG f t ht] with x hx
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
          div_nonneg (hx j) ((v f t x).property.1 j)))
      (by
        obtain ⟨C,hC,hp⟩ := poincare
        refine ⟨C,hC,?_⟩
        intro f t ht j hj
        rw [variance,J,J]
        exact hp f t ht j hj)
      (fun f t ht j hj L => mobile_fenchel (u := fun x => (v f t x).val)
        hq (fun x a => (v f t x).property.1 a) (hqM j hj)
        (joint_integrable (coord j) hm (hv f t)) (hH f t ht) L)
  have hc (g : C(Site B U,ℝ)) (c : ℝ) (h : ∀ f t, 0 < t →
      (∫ x, g (mark x,v f t x) ∂μ) = c) : expect g p = c :=
    hcommon g c (fun f t ht => (J f t g).trans (h f t ht))
  refine ⟨i,hi,p,hlim,hc,common_constraints hc,hconst,hzero,?_,hcost⟩
  filter_upwards [hl] with z hz
  exact enabled_equal hr hk z hz

end SpatialMemory.Boundary
