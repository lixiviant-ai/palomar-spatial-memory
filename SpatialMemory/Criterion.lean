module
public import SpatialMemory.Vessel
public import SpatialMemory.EntropyTargets
public import SpatialMemory.LeakageFlux
public import SpatialMemory.Pinsker

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Selection Cells
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β : E → S → ℕ} {r : S → ℝ} {enabled : P → Set E} {mobile : Set S}


variable {tag : F → Ω → P} {κ : Ω → E → ℝ} {k : F → Ω → E → ℝ}
    {q : F → Ω → S → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U K a : ℝ}
    {hr : ∀ i, 0 < r i}


omit [IsProbabilityMeasure μ] in
theorem weighted_integrable {f : F} {t : ℝ} (hm : ∀ p, MeasurableSet {x | tag f x = p})
    (hi : ∀ i, Integrable (fun x => q f x i) μ ∧ Integrable (fun x => u f t x i) μ)
    (w : P → S → ℝ) :
    Integrable ((frame μ α β r mobile tag k q u G f t).pair w) μ := by
  classical
  have H : Integrable (fun x => ∑ p, {y | tag f y = p}.indicator
      (fun y => w p ⬝ᵥ (u f t y - q f y)) x) μ := by
    apply integrable_finsetSum
    intro p _
    apply Integrable.indicator _ (hm p)
    unfold dotProduct
    exact integrable_finsetSum _ (fun i _ => ((hi i).2.sub (hi i).1).const_mul _)
  apply H.congr
  filter_upwards with x
  rw [Finset.sum_eq_single (tag f x)]
  · rw [indicator_of_mem (show x ∈ {y | tag f y = tag f x} from rfl)]
    rfl
  · intro p _ hp
    rw [indicator_of_notMem (show x ∉ {y | tag f y = p} from Ne.symm hp)]
  · simp

theorem criterion (V : Vessel μ α β r hr enabled mobile tag κ k q u G U K)
    (H : EntropyEvolution μ α β r k u G U K)
    {J : F → Type*} [∀ f, Fintype (J f)] (D : ∀ f, Data Ω (J f) S)
    {A : ∀ f, J f → Set S} {R : ∀ f, J f → Set E}
    (href : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t))
    (test : ChargeTest μ mobile (frame μ α β r mobile tag k q u G) α β k)
    (ht : Tail μ (fun _ _ => univ) u) :
    let s := frame μ α β r mobile tag k q u G
    let N := network α β r hr enabled mobile
    (Attracted (totalH μ q u) ↔ Emerging (masses μ s) N.Allowed (charge μ s)) ∧
    (Attracted (l1 μ s) ↔ Emerging (masses μ s) N.Allowed (charge μ s)) := by
  intro s N
  obtain ⟨M,hM,hm⟩ := H.targets D href hD hq hu
  obtain ⟨_,_,hb⟩ := H.control
  have hl : Leaks μ N s :=
    leaks_of_mass (N := N) (D := enabled) (α := α) (β := β) V.Upos V.Kpos
      (fun _ _ h => h) V.cap V.offEdge V.box V.meas (fun _ _ => rfl) test
  have h₁ : Attracted (totalH μ q u) → Attracted (l1 μ s) := by
    intro h
    apply l1_of_attraction hM h
    intro f t ht'
    obtain ⟨_,hi,_,hM',hI⟩ := hm f t ht'.le
    exact ⟨Filter.Eventually.of_forall fun x i => ⟨(V.box f t ht'.le x i).1,V.target f x i⟩,
      fun i => (hI i).symm,hi,le_rfl,hM'⟩
  have h₂ : Attracted (l1 μ s) → Emerging (masses μ s) N.Allowed (charge μ s) :=
    fun h => emerging_of_l1 h hl (fun f t ht' i => ((hm f t ht'.le).2.2.2.2 i).symm)
  have h₃ : Emerging (masses μ s) N.Allowed (charge μ s) → Attracted (totalH μ q u) := by
    intro he
    obtain ⟨a,ha,hT⟩ := ht
    have hc := V.collection ha hT (fun f t h => (hb f t h).1.sub (hm f t h).1)
      (fun f t h => weighted_integrable (V.meas f) (hm f t h).2.2.2.2)
      (fun f t h i => ((hm f t h).2.2.2.2 i).2)
    obtain ⟨hB,hI⟩ := H.budget D href hD hq hu
    have hsafe : Budget (totalH μ q u) (fun f t => (s f t).cost) :=
      safe_budget (d := fun f t x => diss α β r (k f x) (u f t x) (G f t x))
        hB (fun f b c h h' => (hI f b c h.le h').1)
    have eq (f : F) (t : ℝ) (h : 0 ≤ t) :
        (∫ x, N.gap (s f t) x ∂μ) = totalH μ q u f t := by
      rw [(hm f t h).2.2.1]
      exact integral_sub (hb f t h).1 (hm f t h).1
    have hg : Budget (fun f t => ∫ x, N.gap (s f t) x ∂μ) (fun f t => (s f t).cost) := by
      refine ⟨?_,hsafe.bound⟩
      intro f b hb' c hc' h
      dsimp only
      rw [eq f b hb',eq f c hc']
      exact hsafe.decreasing f hb' hc' h
    have att := Cells.sufficient (s := s) ha hc V.meas (fun _ _ => rfl) hg hl he
    intro ε hε
    obtain ⟨T,hT',h⟩ := att ε hε
    refine ⟨T,hT',fun f t ht' => ?_⟩
    rw [← eq f t (hT'.le.trans ht')]
    exact h f t ht'
  exact ⟨⟨h₂ ∘ h₁,h₃⟩,⟨h₂,h₁ ∘ h₃⟩⟩

end
end SpatialMemory
