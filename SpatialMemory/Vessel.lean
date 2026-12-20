module
public import SpatialMemory.Physical

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Selection Cells
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β : E → S → ℕ} {r : S → ℝ} {enabled : P → Set E} {mobile : Set S}


def frame (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ) (mobile : Set S)
    (tag : F → Ω → P) (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (f : F) (t : ℝ) : Sample Ω P S where
  cell := tag f
  target := q f
  value := u f t
  center := mobile.indicator (fun i => ∫ x, u f t x i ∂μ)
  cost := safeCost μ (fun x => diss α β r (k f x) (u f t x) (G f t x))

/-- Site labels record which reactions are enabled. The variance estimate
is the spatial Poincaré input for the mobile species. -/
structure Vessel (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ) (hr : ∀ i, 0 < r i)
    (enabled : P → Set E) (mobile : Set S) (tag : F → Ω → P) (κ : Ω → E → ℝ)
    (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (U K : ℝ) : Prop where
  Upos : 0 ≤ U
  Kpos : 0 ≤ K
  meas : ∀ f p, MeasurableSet {x | tag f x = p}
  rates : ∀ e, Measurable fun x => κ x e
  cap : ∀ f x e, k f x e ∈ Icc 0 K
  onEdge : ∀ f x, ∀ e ∈ enabled (tag f x), k f x e = κ x e ∧ 0 < κ x e
  offEdge : ∀ f x e, k f x e ≠ 0 → e ∈ enabled (tag f x)
  box : ∀ f t, 0 ≤ t → ∀ x i, u f t x i ∈ Icc 0 U
  grad : ∀ f t, 0 ≤ t → ∀ x i, 0 ≤ G f t x i
  target : ∀ f x i, 0 < q f x i
  localCompat : ∀ f t, 0 ≤ t → ∀ x, ∀ w ∈ (network α β r hr enabled mobile).localLaw (tag f x),
    w ⬝ᵥ (u f t x - q f x) = 0
  poincare : ∃ B : ℝ, 0 ≤ B ∧ ∀ f t, 0 < t →
    Integrable (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ →
    let v := fun x => ‖mobile.indicator (u f t x) -
      mobile.indicator (fun i => ∫ y, u f t y i ∂μ)‖^2
    Integrable v μ ∧ (∫ x, v x ∂μ) ≤ B * totalD μ α β r k u G f t

variable {tag : F → Ω → P} {κ : Ω → E → ℝ} {k : F → Ω → E → ℝ}
    {q : F → Ω → S → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U K a : ℝ}
    {hr : ∀ i, 0 < r i}

omit [Fintype P] in
theorem Vessel.collection (V : Vessel μ α β r hr enabled mobile tag κ k q u G U K)
    (ha : 0 < a) (ht : TightOn μ (fun _ _ => univ) u (Ici a))
    (hi : ∀ f t, 0 ≤ t → Integrable (fun x => entropy r (u f t x) - entropy r (q f x)) μ)
    (hw : ∀ f t, 0 ≤ t → ∀ w, Integrable ((frame μ α β r mobile tag k q u G f t).pair w) μ)
    (hu : ∀ f t, 0 ≤ t → ∀ i, Integrable (fun x => u f t x i) μ) :
    Collection μ (network α β r hr enabled mobile)
      (fun z : F × Ici a => frame μ α β r mobile tag k q u G z.1 z.2) := by
  have pos (z : F × Ici a) : 0 < z.2.val := ha.trans_le z.2.property
  refine ⟨⟨Icc 0 (fun _ => U),isCompact_Icc,?_⟩,⟨Icc 0 (fun _ => U),isCompact_Icc,?_⟩,
    fun z x i => (V.target z.1 x i).le,fun z => V.localCompat _ _ (pos z).le,
    fun z => hi _ _ (pos z).le,fun z => hw _ _ (pos z).le,?_⟩
  · intro z x
    exact ⟨fun i => (V.box _ _ (pos z).le x i).1,fun i => (V.box _ _ (pos z).le x i).2⟩
  · rintro ⟨f,t⟩
    have H (i : S) : (mobile.indicator (fun j => ∫ x, u f t x j ∂μ)) i ∈ Icc 0 U := by
      by_cases h : i ∈ mobile
      · rw [indicator_of_mem h]
        refine ⟨integral_nonneg (fun x => (V.box f t (pos (f,t)).le x i).1),?_⟩
        have hb := integral_mono (hu f t (pos (f,t)).le i) (integrable_const U)
          (fun x => (V.box f t (pos (f,t)).le x i).2)
        simpa using hb
      · rw [indicator_of_notMem h]; exact ⟨le_rfl,V.Upos⟩
    exact ⟨fun i => (H i).1,fun i => (H i).2⟩
  intro η he
  have he' : 0 < η / 3 := by positivity
  obtain ⟨l,hl,hL⟩ := ht _ he'
  obtain ⟨b,hb,hR⟩ := rateTails_of_measurable (μ := μ) V.rates _ he'
  obtain ⟨B,hB,hP⟩ := V.poincare
  refine ⟨Icc (fun _ => l) (fun _ => U),isCompact_Icc,fun v hv i => hl.trans_le (hv.1 i),?_⟩
  intro δ hd
  let z := min ((δ/2)^2) (b*(δ/2))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨min 1 (z*(η/3)/(B+1)),by positivity,?_⟩
  rintro ⟨f,⟨t,hat⟩⟩ hc
  have ht' : 0 < t := ha.trans_le hat
  let m := mobile.indicator (fun i => ∫ x, u f t x i ∂μ)
  let v := fun x => ‖mobile.indicator (u f t x) - m‖^2
  let d := fun x => diss α β r (k f x) (u f t x) (G f t x)
  change safeCost μ d < min 1 (z*(η/3)/(B+1)) at hc
  have hd' : Integrable d μ := by
    by_contra hh
    simp [safeCost,hh] at hc
  obtain ⟨h₁,h₂⟩ := hP f t ht' hd'
  have hD := rare_residual (μ := μ) (v := v) (d := d) hB hz he'
    (fun x => diss_nonneg hr (fun e => (V.cap f x e).1)
      (fun i => (V.box f t ht'.le x i).1) (V.grad f t ht'.le x) α β)
    (fun _ => sq_nonneg _) h₁ h₂ hc
  have hM := hL f t hat
  have hsum := add_lt_add hM (add_lt_add hR hD)
  rw [show η/3 + (η/3 + η/3) = η by ring] at hsum
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_le_add le_rfl (measureReal_union_le _ _)).trans_lt hsum))
  intro x hx
  by_cases h : ∃ i ∈ (univ : Set S), u f t x i < l
  · exact Or.inl h
  right
  by_cases h' : ∃ e, 0 < κ x e ∧ κ x e < b
  · exact Or.inl h'
  right
  have hv : u f t x ∈ Icc (fun _ => l) (fun _ => U) :=
    ⟨fun i => not_lt.mp fun H => h ⟨i,mem_univ _,H⟩,fun i => (V.box f t ht'.le x i).2⟩
  apply residual (α := α) (β := β) (enabled := enabled) (p := tag f x)
    (mobile := mobile) (m := m) hr (fun i => (V.box f t ht'.le x i).1)
    (V.grad f t ht'.le x) (fun e => (V.cap f x e).1) hb hd _ (hx.resolve_left (not_not.mpr hv))
  intro e he
  obtain ⟨h₃,h₄⟩ := V.onEdge f x e he
  rw [h₃]
  exact not_lt.mp fun H => h' ⟨e,h₄,H⟩

end
end SpatialMemory
