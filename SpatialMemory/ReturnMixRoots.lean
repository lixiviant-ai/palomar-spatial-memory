module

public import SpatialMemory.ReturnMix
public import SpatialMemory.Vessel

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology Real Cells Selection
noncomputable section
variable {P S F Ω E : Type} [Fintype P] [Fintype S] [Fintype E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The second factor in rootMix costs at most twice the square root of
the mass. The Poincaré hypothesis concerns the root, with no upper box. -/
theorem rootL1 {u : Ω → ℝ} {A B : ℝ}
    (hu : ∀ x, 0 ≤ u x) (hi : Integrable u μ) (hw : Integrable (fun x => √(u x)) μ)
    (ha : 0 ≤ A) (hb : 0 < B) (mass : (∫ x, u x ∂μ) ≤ B^2)
    (small : (∫ x, (√(u x)-(∫ y, √(u y) ∂μ))^2 ∂μ) ≤ A^2) :
    (∫ x, √(u x) ∂μ)^2 ≤ B^2 ∧
    (∫ x, |u x-(∫ y, √(u y) ∂μ)^2| ∂μ) ≤ A*(2*B) := by
  let w := fun x => √(u x)
  have hw' : Integrable w μ := hw
  let m := ∫ x, w x ∂μ
  have h (x) : w x ^ 2 = u x := Real.sq_sqrt (hu x)
  have hd : Integrable (fun x => (w x-m)^2) μ ∧
      (∫ x, (w x-m)^2 ∂μ) = (∫ x, u x ∂μ)-m^2 := by
    rw [show (fun x => (w x-m)^2) = fun x => u x-2*m*w x+m^2 by
      ext x; rw [← h x]; ring]
    refine ⟨(hi.sub (hw.const_mul _)).add (integrable_const _),?_⟩
    have hg : Integrable (fun x => u x-2*m*w x) μ := hi.sub (hw'.const_mul _)
    rw [integral_add hg (integrable_const (m^2)),
      integral_sub hi (hw'.const_mul (2*m)),integral_const_mul,integral_const,probReal_univ,one_smul]
    change (∫ x, u x ∂μ)-2*m*m+m^2 = _
    ring
  have hm : m^2 ≤ B^2 := by
    have ht := integral_nonneg (μ := μ) (f := fun x => (w x-m)^2) (fun _ => sq_nonneg _)
    rw [hd.2] at ht
    exact (sub_nonneg.mp ht).trans mass
  have hs : Integrable (fun x => (w x+m)^2) μ ∧
      (∫ x, (w x+m)^2 ∂μ) ≤ (2*B)^2 := by
    rw [show (fun x => (w x+m)^2) = fun x => u x+2*m*w x+m^2 by
      ext x; rw [← h x]; ring]
    refine ⟨(hi.add (hw.const_mul _)).add (integrable_const _),?_⟩
    have hg : Integrable (fun x => u x+2*m*w x) μ := hi.add (hw'.const_mul _)
    rw [integral_add hg (integrable_const (m^2)),
      integral_add hi (hw'.const_mul (2*m)),integral_const_mul,integral_const,probReal_univ,one_smul]
    change (∫ x, u x ∂μ)+2*m*m+m^2 ≤ _
    linarith only [mass,hm]
  have hint : Integrable (fun x => |w x^2-m^2|) μ := by
    simp only [h]
    exact (hi.sub (integrable_const _)).abs
  have mix := rootMix μ w m A (2*B) ha (by positivity) hint hd.1 hs.1 small hs.2
  simp only [h] at mix
  exact ⟨hm,mix⟩

/-- The actual square-root mobile center, padded by zero on residents. -/
def rootCenter (μ : Measure Ω) (M : Set S) (u : Ω → S → ℝ) :=
  M.indicator (fun i => (∫ x, √(u x i) ∂μ)^2)

theorem rareRoot {u : Ω → S → ℝ} {d : Ω → ℝ} {M : Set S}
    {η z B A : ℝ} (hz : 0 < z) (hb : 0 < B) (ha : 0 < A)
    (hn : ∀ x i, 0 ≤ u x i)
    (hi : ∀ i, Integrable (fun x => u x i) μ)
    (hw : ∀ i, Integrable (fun x => √(u x i)) μ)
    (mass : ∀ i, (∫ x, u x i ∂μ) ≤ B^2)
    (hd : ∀ x, 0 ≤ d x) (hint : Integrable d μ)
    (grad : ∀ i ∈ M, (∫ x, (√(u x i)-(∫ y, √(u y i) ∂μ))^2 ∂μ) ≤ A^2)
    (small : (Fintype.card S:ℝ)*(A*(2*B)) + (∫ x, d x ∂μ) < z*η) :
    μ.real {x | z ≤ ‖M.indicator (u x) - rootCenter μ M u‖ + d x} < η := by
  let m := rootCenter μ M u
  let v := fun i x => |M.indicator (u x) i-m i|
  have h (i) : Integrable (v i) μ ∧ (∫ x, v i x ∂μ) ≤ A*(2*B) := by
    by_cases hm : i ∈ M
    · simp only [v,m,rootCenter,indicator_of_mem hm]
      exact ⟨((hi i).sub (integrable_const _)).abs,
        (rootL1 (fun x => hn x i) (hi i) (hw i) ha.le hb (mass i) (grad i hm)).2⟩
    simp only [v,m,rootCenter,indicator_of_notMem hm,sub_zero,abs_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,by positivity⟩
  have hv (x) : 0 ≤ ∑ i, v i x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hn' (x) : ‖M.indicator (u x)-m‖ ≤ ∑ i, v i x := by
    apply (pi_norm_le_iff_of_nonneg (hv x)).mpr
    intro i
    exact Finset.single_le_sum (f := fun j => v j x) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hI := integrable_finsetSum Finset.univ (fun i _ => (h i).1)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => add_nonneg (hv x) (hd x)) (hI.add hint) z
  rw [integral_add hI hint,integral_finsetSum _ (fun i _ => (h i).1)] at hmark
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  apply lt_of_le_of_lt _ (lt_of_mul_lt_mul_left (hmark.trans_lt
    ((add_le_add hsum le_rfl).trans_lt small)) hz.le)
  refine measureReal_mono ?_
  intro x hx
  exact le_trans hx (add_le_add (hn' x) le_rfl)

variable {α β : E → S → ℕ} {r : S → ℝ} {enabled : P → Set E} {mobile : Set S}
omit [Fintype P] in
theorem residualL1 (hr : ∀ i, 0 < r i) {p : P} {k : E → ℝ}
    {m v g : S → ℝ} (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ e, 0 ≤ k e) {b δ : ℝ} (hb : 0 < b) (_hd : 0 < δ)
    (hk' : ∀ e ∈ enabled p, b ≤ k e)
    (h : δ ≤ (network α β r hr enabled mobile).loss p m v) :
    min (δ/2) (b*(δ/2)) ≤ ‖mobile.indicator v - m‖ + diss α β r k v g := by
  have hz := diss_nonneg hr hk hv hg α β
  rcases le_total (δ/2) ‖mobile.indicator v - m‖ with H|H
  · exact (min_le_left _ _).trans (by linarith)
  apply (min_le_right _ _).trans
  apply le_add_of_nonneg_of_le (norm_nonneg _)
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => div_nonneg (hg i) (hv i))
  change δ ≤ ‖mobile.indicator v - m‖ + ∑ e, edgeD α β r (flag (enabled p)) v e at h
  apply (mul_le_mul_of_nonneg_left (show δ/2 ≤ ∑ e, edgeD α β r (flag (enabled p)) v e by linarith) hb.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold edgeD
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (mono_positive hr _).le
  by_cases he : e ∈ enabled p
  · simpa [flag,he] using hk' e he
  · simpa [flag,he] using hk e


theorem upperRare {u : Ω → S → ℝ} {η B : ℝ} (he : 0 < η)
    (hn : ∀ x i, 0 ≤ u x i) (hi : ∀ i, Integrable (fun x => u x i) μ)
    (mass : ∀ i, (∫ x, u x i ∂μ) ≤ B^2) :
    μ.real {x | ∃ i, ((Fintype.card S:ℝ)*B^2+1)/η < u x i} < η := by
  let L := ((Fintype.card S:ℝ)*B^2+1)/η
  have hl : 0 < L := by unfold L; positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mass i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => Finset.sum_nonneg (fun i _ => hn x i))
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) L
  rw [integral_finsetSum _ (fun i _ => hi i)] at h
  have hl' : L*η = (Fintype.card S:ℝ)*B^2+1 := div_mul_cancel₀ _ he.ne'
  apply lt_of_le_of_lt _ (lt_of_mul_lt_mul_left ((h.trans hsum).trans_lt
    (show (Fintype.card S:ℝ)*B^2 < L*η by rw [hl']; linarith)) hl.le)
  refine measureReal_mono ?_
  rintro x ⟨i,hx⟩
  exact hx.le.trans (Finset.single_le_sum (fun j _ => hn x j) (Finset.mem_univ i))

def rootFrame (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ) (mobile : Set S)
    (tag : F → Ω → P) (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (f : F) (t : ℝ) : Sample Ω P S :=
  { frame μ α β r mobile tag k q u G f t with center := rootCenter μ mobile (u f t) }

/-- A spatial vessel with only integrated mass bounds. -/
structure RootVessel (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ) (hr : ∀ i, 0 < r i)
    (enabled : P → Set E) (mobile : Set S) (tag : F → Ω → P) (κ : Ω → E → ℝ)
    (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (B : ℝ) : Prop where
  Bpos : 0 < B
  rates : ∀ e, Measurable fun x => κ x e
  cap : ∀ f x e, 0 ≤ k f x e
  onEdge : ∀ f x, ∀ e ∈ enabled (tag f x), k f x e = κ x e ∧ 0 < κ x e
  nn : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i
  mass : ∀ f t, 0 < t → ∀ i, (∫ x, u f t x i ∂μ) ≤ B^2
  grad : ∀ f t, 0 < t → ∀ x i, 0 ≤ G f t x i
  target : ∀ f x i, 0 < q f x i
  localCompat : ∀ f t, 0 < t → ∀ x, ∀ w ∈ (network α β r hr enabled mobile).localLaw (tag f x),
    w ⬝ᵥ (u f t x - q f x) = 0
  poincare : ∃ C : ℝ, 0 < C ∧ ∀ f t, 0 < t →
    Integrable (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ →
    ∀ i ∈ mobile, (∫ x, (√(u f t x i)-(∫ y, √(u f t y i) ∂μ))^2 ∂μ) ≤
      C * totalD μ α β r k u G f t

variable {tag : F → Ω → P} {κ : Ω → E → ℝ} {k : F → Ω → E → ℝ}
    {q : F → Ω → S → ℝ} {u G : F → ℝ → Ω → S → ℝ} {B a : ℝ}
    {hr : ∀ i, 0 < r i}

omit [Fintype P] in
/-- The static Vitali hypotheses follow from lower tails, integrated mass
and the Poincaré bound for square roots, with the actual reaction loss. -/
theorem RootVessel.collection (V : RootVessel μ α β r hr enabled mobile tag κ k q u G B)
    (ha : 0 < a) (ht : TightOn μ (fun _ _ => univ) u (Ici a))
    (hi : ∀ f t, 0 < t → Integrable (fun x => entropy r (u f t x) - entropy r (q f x)) μ)
    (hw : ∀ f t, 0 < t → ∀ w, Integrable ((frame μ α β r mobile tag k q u G f t).pair w) μ)
    (hu : ∀ f t, 0 < t → ∀ i, Integrable (fun x => u f t x i) μ)
    (hs : ∀ f t, 0 < t → ∀ i, Integrable (fun x => √(u f t x i)) μ)
    (hf : ∀ f t, 0 < t → Integrable (fun x => entropy r (u f t x)) μ)
    (ui : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f t, 0 < t →
      ∀ A, MeasurableSet A → μ.real A < δ → (∫ x in A, entropy r (u f t x) ∂μ) < ε) :
    VitaliCollection μ (network α β r hr enabled mobile)
      (fun z : F × Ici a => rootFrame μ α β r mobile tag k q u G z.1 z.2) := by
  have pos (z : F × Ici a) : 0 < z.2.val := ha.trans_le z.2.property
  refine ⟨fun z => V.nn _ _ (pos z),fun z => hf _ _ (pos z),?_,
    ⟨Icc 0 (fun _ => B^2),isCompact_Icc,?_⟩,fun z x i => (V.target z.1 x i).le,
    fun z => V.localCompat _ _ (pos z),fun z => hi _ _ (pos z),fun z => hw _ _ (pos z),?_⟩
  · intro ε he
    obtain ⟨δ,hδ,h⟩ := ui ε he
    exact ⟨δ,hδ,fun z => h _ _ (pos z)⟩
  · rintro ⟨f,t⟩
    have hp : 0 < t.val := ha.trans_le t.property
    have H (i : S) : rootCenter μ mobile (u f t) i ∈ Icc 0 (B^2) := by
      unfold rootCenter
      by_cases h : i ∈ mobile
      · rw [indicator_of_mem h]
        let A := ∫ x, (√(u f t x i)-(∫ y, √(u f t y i) ∂μ))^2 ∂μ
        have he : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
        exact ⟨sq_nonneg _,(rootL1 (fun x => V.nn f t hp x i) (hu f t hp i) (hs f t hp i)
          (Real.sqrt_nonneg A) V.Bpos (V.mass f t hp i) (Real.sq_sqrt he).symm.le).1⟩
      rw [indicator_of_notMem h]; exact ⟨le_rfl,sq_nonneg _⟩
    exact ⟨fun i => (H i).1,fun i => (H i).2⟩
  intro η he
  have he' : 0 < η / 4 := by positivity
  obtain ⟨l,hl,hL⟩ := ht _ he'
  obtain ⟨b,hb,hR⟩ := rateTails_of_measurable (μ := μ) V.rates _ he'
  obtain ⟨C,hC,hP⟩ := V.poincare
  let U := ((Fintype.card S:ℝ)*B^2+1)/(η/4)
  refine ⟨Icc (fun _ => l) (fun _ => U),isCompact_Icc,fun v hv i => hl.trans_le (hv.1 i),?_⟩
  intro δ hd
  let z := min (δ/2) (b*(δ/2))
  let A := z*(η/4)/2/((Fintype.card S:ℝ)*(2*B)+1)
  have hB := V.Bpos
  have hz : 0 < z := by unfold z; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min 1 (min (A^2/C) (z*(η/4)/2)),by positivity,?_⟩
  rintro ⟨f,⟨t,hat⟩⟩ hc
  have hp : 0 < t := ha.trans_le hat
  let m := rootCenter μ mobile (u f t)
  let d := fun x => diss α β r (k f x) (u f t x) (G f t x)
  change safeCost μ d < min 1 (min (A^2/C) (z*(η/4)/2)) at hc
  have hd' : Integrable d μ := by
    by_contra hh
    simp [safeCost,hh] at hc
  rw [safeCost,ite_eq_left hd'] at hc
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hc).2
  have hD := rareRoot (η := η/4) (M := mobile) hz hB hA (V.nn f t hp)
    (hu f t hp) (hs f t hp) (V.mass f t hp)
    (fun x => diss_nonneg hr (V.cap f x) (V.nn f t hp x) (V.grad f t hp x) α β)
    hd' (fun i hi => (hP f t hp hd' i hi).trans (by
      rw [mul_comm]; exact ((lt_div_iff₀ hC).mp h₁).le)) (by
      have hA' : A*((Fintype.card S:ℝ)*(2*B)+1) = z*(η/4)/2 := div_mul_cancel₀ _ (by positivity)
      linarith only [h₂,hA',hA])
  have hU := upperRare he' (V.nn f t hp) (hu f t hp) (V.mass f t hp)
  have hsum := add_lt_add (add_lt_add (hL f t hat) hU) (add_lt_add hR hD)
  rw [show η/4 + η/4 + (η/4 + η/4) = η by ring] at hsum
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans_lt hsum))
  intro x hx
  by_cases h : ∃ i ∈ (univ : Set S), u f t x i < l
  · exact Or.inl (Or.inl h)
  by_cases hu' : ∃ i, U < u f t x i
  · exact Or.inl (Or.inr hu')
  right
  by_cases h' : ∃ e, 0 < κ x e ∧ κ x e < b
  · exact Or.inl h'
  right
  have hv : u f t x ∈ Icc (fun _ => l) (fun _ => U) :=
    ⟨fun i => not_lt.mp fun H => h ⟨i,mem_univ _,H⟩,fun i => not_lt.mp fun H => hu' ⟨i,H⟩⟩
  apply residualL1 (α := α) (β := β) (enabled := enabled) (p := tag f x)
    (mobile := mobile) (m := m) hr (V.nn f t hp x)
    (V.grad f t hp x) (V.cap f x) hb hd _ (hx.resolve_left (not_not.mpr hv))
  intro e he
  obtain ⟨h₃,h₄⟩ := V.onEdge f x e he
  rw [h₃]
  exact not_lt.mp fun H => h' ⟨e,h₄,H⟩

end
end SpatialMemory.Strength
