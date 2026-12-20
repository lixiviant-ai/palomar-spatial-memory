module

public import SpatialMemory.Seeds

@[expose] public section

namespace SpatialMemory.Transfer

open MeasureTheory Set
noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {src dst : E → Set S} {A B : F → Ω → Set S} {D : F → Ω → Set E}
    {u v : F → ℝ → Ω → S → ℝ} {M : F → Set S}

omit [MeasurableSpace Ω] in
private theorem supply_compare {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (f : F) (x : Ω) (J : Set S)
    (hv : ∀ i, 0 ≤ v f 0 x i) (h : ∀ i, δ * v f 0 x i ≤ u f 0 x i) :
    δ * supplyAt src dst A D v M f J x ≤ supplyAt src dst A D u M f J x := by
  classical
  have H := sigma_le (src := src) (dst := dst) (b := tagAt A D v 0 f x) (M := M f) (J := J) hv
  unfold supplyAt sigma
  apply le_csInf (Set.insert_nonempty _ _)
  rintro y (rfl | ⟨Z,hZ,hj,rfl⟩)
  · exact (mul_le_of_le_one_right hd H.1).trans hd'
  refine (mul_le_mul_of_nonneg_left (H.2 Z hZ hj) hd).trans ?_
  unfold stock
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Z
  · rw [indicator_of_mem hi,indicator_of_mem hi]; exact h i
  · simp [hi]

omit [MeasurableSpace Ω] in
private theorem supply_nonneg (f : F) (x : Ω) (J : Set S) (hu : ∀ i, 0 ≤ u f 0 x i) :
    0 ≤ supplyAt src dst A D u M f J x := by
  simpa using supply_compare (src := src) (dst := dst) (A := A) (D := D) (M := M)
    (u := u) (v := u) (δ := 0) le_rfl zero_le_one f x J hu (by simpa using hu)

/-- Uniformly outside small exceptional sets, the second initial profile
dominates a positive rescaling of the first. -/
def Dominates (μ : Measure Ω) (u v : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f,
    μ.real {x | ∃ i, u f 0 x i < δ * v f 0 x i} < ε

theorem transfer_si (hu : Dominates μ u v) (hv : ∀ f x i, 0 ≤ v f 0 x i)
    (h : SI μ src dst A D v M) : SI μ src dst A D u M := by
  intro ε he
  obtain ⟨δ,hd,hd',hbad⟩ := hu (ε/2) (half_pos he)
  obtain ⟨b,hb,hsmall⟩ := h (ε/2) (half_pos he)
  refine ⟨δ*b,mul_pos hd hb,?_⟩
  intro f
  have hs : {x | supplyAt src dst A D u M f ∅ x ≤ δ * b} ⊆
      {x | ∃ i, u f 0 x i < δ * v f 0 x i} ∪ {x | supplyAt src dst A D v M f ∅ x ≤ b} := by
    intro x hx
    by_cases hb' : ∃ i, u f 0 x i < δ * v f 0 x i
    · exact Or.inl hb'
    push Not at hb'
    exact Or.inr (le_of_mul_le_mul_left ((supply_compare hd.le hd' f x ∅ (hv f x) hb').trans hx) hd)
  exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans_lt
    (by linarith [hbad f,hsmall f])

theorem transfer_sm (hdom : Dominates μ u v) (hv : ∀ f x i, 0 ≤ v f 0 x i)
    (hu : ∀ f x i, 0 ≤ u f 0 x i)
    (hI : ∀ f J, Integrable (supplyAt src dst A D u M f J) μ)
    (h : SM μ src dst A D v M) : SM μ src dst A D u M := by
  obtain ⟨m,hm,hμ⟩ := h
  obtain ⟨δ,hd,hd',hbad⟩ := hdom (m/2) (half_pos hm)
  refine ⟨δ * (m/2), by positivity, ?_⟩
  intro f J hj hne
  let X := {x | ∃ i, u f 0 x i < δ * v f 0 x i}
  let C := toMeasurable μ X
  have hc : MeasurableSet C := measurableSet_toMeasurable _ _
  have hC : μ.real C < m/2 := by simpa [C,Measure.real] using hbad f
  let U := supplyAt src dst A D u M f J
  let V := supplyAt src dst A D v M f J
  have hpos : 0 < ∫ x, V x ∂μ := hm.trans_le (hμ f J hj hne)
  have hi : Integrable V μ := Integrable.of_integral_ne_zero hpos.ne'
  have hk : Integrable (C.indicator (fun _ => δ)) μ := (integrable_const _).indicator hc
  have hle : ∀ x, δ * V x ≤ U x + C.indicator (fun _ => δ) x := by
    intro x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      exact (mul_le_of_le_one_right hd.le (sigma_le (hv f x)).1).trans
        (le_add_of_nonneg_left (supply_nonneg f x J (hu f x)))
    rw [indicator_of_notMem hx,add_zero]
    exact supply_compare hd.le hd' f x J (hv f x) (fun i => le_of_not_gt fun hl =>
      hx (subset_toMeasurable μ X (show x ∈ X from ⟨i,hl⟩)))
  have hcomp := integral_mono (hi.const_mul δ) ((hI f J).add hk) hle
  simp only [Pi.add_apply, integral_const_mul, integral_add (hI f J) hk,
    integral_indicator hc, setIntegral_const,smul_eq_mul] at hcomp
  change δ * (∫ x, V x ∂μ) ≤ (∫ x, U x ∂μ) + μ.real C * δ at hcomp
  have hV : m ≤ ∫ x, V x ∂μ := hμ f J hj hne
  change _ ≤ ∫ x, U x ∂μ
  nlinarith

/-- Initial test profile of the selected site-species pairs. -/
def marked (B : F → Ω → Set S) (f : F) (_ : ℝ) (x : Ω) (i : S) : ℝ :=
  (B f x).indicator (fun _ => 1) i

/-- Trajectory restarted at a time in the late half-line. -/
def shifted (a : ℝ) (u : F → ℝ → Ω → S → ℝ) (j : F × Ici a) (t : ℝ) :=
  u j.1 (j.2.val+t)

set_option maxHeartbeats 600000 in
/-- A sufficient late restart test for any pattern of selected entries,
including entries varying from site to site and preparation to preparation. -/
theorem restart [Finite E] {a : ℝ} (ha : 0 < a)
    (ht : TightOn μ B u (Ici a))
    (hs : SM μ src dst A D (marked B) M) (hi : SI μ src dst A D (marked B) M)
    (hu : ∀ f t, a ≤ t → ∀ x i, 0 ≤ u f t x i)
    (hm : ∀ f x, M f ⊆ A f x)
    (he : ∀ f x, ∀ e ∈ D f x, src e ⊆ A f x)
    (hc : CanPropagate μ src dst (A ∘ Prod.fst) (D ∘ Prod.fst) (shifted a u) (M ∘ Prod.fst))
    (hI : ∀ f J, Integrable (supplyAt src dst (A ∘ Prod.fst) (D ∘ Prod.fst)
      (shifted a u) (M ∘ Prod.fst) f J) μ) :
    Tail μ A u := by
  let v : F × Ici a → ℝ → Ω → S → ℝ := marked B ∘ Prod.fst
  have hv : ∀ j x i, 0 ≤ v j 0 x i := fun _ _ _ => indicator_nonneg (fun i _ => zero_le_one) _
  have h₀ (j : F × Ici a) (x : Ω) (i : S) : 0 ≤ shifted a u j 0 x i := by
    simpa [shifted] using hu j.1 j.2 j.2.property x i
  have hdom : Dominates μ (shifted a u) v := by
    intro ε hε
    obtain ⟨d,hd,hδ⟩ := ht ε hε
    refine ⟨min d 1, lt_min hd one_pos,min_le_right _ _,?_⟩
    intro j
    apply lt_of_le_of_lt _ (hδ j.1 j.2 j.2.property)
    refine measureReal_mono ?_
    rintro x ⟨i,hx⟩
    by_cases hi' : i ∈ B j.1 x
    · refine ⟨i,hi',?_⟩
      simpa [shifted] using show shifted a u j 0 x i < d from hx.trans_le
        (by simp [v,marked,hi'])
    · exact ((h₀ j x i).not_gt (by simpa [v,marked,hi'] using hx)).elim
  have hsm : SM μ src dst (A ∘ Prod.fst) (D ∘ Prod.fst) v (M ∘ Prod.fst) := by
    obtain ⟨m,hpos,hmin⟩ := hs
    exact ⟨m,hpos,fun j => hmin j.1⟩
  have hsi : SI μ src dst (A ∘ Prod.fst) (D ∘ Prod.fst) v (M ∘ Prod.fst) := by
    intro ε hε
    obtain ⟨d,hd,hδ⟩ := hi ε hε
    exact ⟨d,hd,fun j => hδ j.1⟩
  have hact := activate (A := A ∘ Prod.fst) (D := D ∘ Prod.fst) (mobile := M ∘ Prod.fst)
    (u := shifted a u) (src := src) (dst := dst) (fun j => hm j.1) (fun j => he j.1) h₀
    (transfer_sm hdom hv h₀ hI hsm) (transfer_si hdom hv hsi) hc
  refine ⟨a+1,by linarith,?_⟩
  intro ε hε
  obtain ⟨d,hd,hδ⟩ := hact 1 2 one_pos (by norm_num) ε hε
  refine ⟨d,hd,?_⟩
  intro f t ht'
  change a+1 ≤ t at ht'
  simpa [shifted] using hδ (f,⟨t-1,by change a ≤ _; linarith⟩) 1
    (by constructor <;> norm_num)

end
end SpatialMemory.Transfer

