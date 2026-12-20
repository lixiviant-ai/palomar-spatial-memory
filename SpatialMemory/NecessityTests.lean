module

public import SpatialMemory.NecessityGrowth

@[expose] public section

namespace SpatialMemory.Necessity

open MeasureTheory Set
noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {α β : E → S → ℕ} {k : Ω → E → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {D : F → Ω → Set E} {A : F → Ω → Set S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : F → Set S} {U K : ℝ}

private theorem lower_at_one {f : F} {δ : ℝ}
    (hd : 0 < δ) (hu : ∀ x i, 0 ≤ u f 1 x i)
    {Z : Ω → Set S} (hi : Integrable (fun x => stock (u f 1 x) (Z x)) μ)
    {X : Set Ω} (hz : ∀ x ∈ X, ∃ i ∈ A f x, i ∈ Z x) :
    δ * (μ.real X - μ.real {x | ∃ i ∈ A f x, u f 1 x i < δ}) ≤ total μ u f Z 1 := by
  let B := {x | ∃ i ∈ A f x, u f 1 x i < δ}
  let C := {x | δ ≤ stock (u f 1 x) (Z x)}
  have hs : X ⊆ C ∪ B := by
    intro x hx
    obtain ⟨i,ha,hz'⟩ := hz x hx
    by_cases hb : u f 1 x i < δ
    · exact Or.inr ⟨i,ha,hb⟩
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun l => (Z x).indicator (u f 1 x) l)
      (fun l _ => indicator_nonneg (fun j _ => hu x j) l) (Finset.mem_univ i)
    rw [indicator_of_mem hz'] at hh
    exact Or.inl ((not_lt.mp hb).trans hh)
  have hc : μ.real X - μ.real B ≤ μ.real C :=
    sub_le_iff_le_add.mpr ((measureReal_mono hs).trans (measureReal_union_le _ _))
  exact (mul_le_mul_of_nonneg_left hc hd.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x =>
      Finset.sum_nonneg fun i _ => indicator_nonneg (fun j _ => hu x j) _) hi δ)

/-- Uniform averaged seeding is necessary. For a mobile subset the penalty
on sites lacking a siphon is absorbed by the cap in the supply function. -/
theorem necessary_sm (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K)
    (hu : ∀ f t, t ∈ Icc (0:ℝ) 1 → ∀ x i, u f t x i ∈ Icc (0:ℝ) U)
    (h : MassTest μ α β k D M u)
    (hdata : SiteData (inputs α) (inputs β) A D u)
    (hm : ∀ f x, M f ⊆ A f x)
    (ha : Act μ A u) : SM μ (inputs α) (inputs β) A D u M := by
  classical
  obtain ⟨δ,hd,hact⟩ := ha 1 2 one_pos (by norm_num) (1/2) (by norm_num)
  let B := (Fintype.card S:ℝ)*U + 1
  let C := Real.exp (envelope α β U K)
  have hC : 0 < C := Real.exp_pos _
  have hB : 0 < B := by have := zero_lt_one.trans_le hU; unfold B; positivity
  refine ⟨δ/2/(C*(B+1)),by positivity,?_⟩
  intro f J hj hne
  let v := supplyAt (inputs α) (inputs β) A D u M f J
  obtain ⟨Z,hZ,hsel⟩ := select (M := M) hdata f J
  have hmob : ∃ J', ∀ x, Z x ∩ M f = J' := by
    refine ⟨J,?_⟩
    intro x
    rcases hsel x with ⟨he,_⟩ | ⟨_,he,_⟩
    · rw [he,inter_eq_self_of_subset_left hj]
    · exact he
  have hn (x : Ω) : 0 ≤ v x := (sigma_bounds hdata f J x (M := M)).1
  have hi : Integrable v μ := by
    apply Integrable.of_bound (supply_measurable (M := M) hdata f J).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
      exact (sigma_bounds hdata f J x (M := M)).2
  have htot := transport (A := A) hU hK hk hu h f Z hZ hmob v hi hn (fun x =>
    (hsel x).elim (fun hx => Or.inr (Or.inr hx.2.ge)) (fun hx => Or.inl hx.1))
  have hi' := (h f Z hZ hmob).1
  have hhi : total μ u f Z 0 ≤ B * ∫ x, v x ∂μ := by
    unfold total
    rw [← integral_const_mul]
    apply integral_mono (hi' 0 (by simp)) (hi.const_mul B)
    intro x
    change stock (u f 0 x) (Z x) ≤ B * v x
    have hB1 : 1 ≤ B := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hU))
    rcases hsel x with ⟨_,he⟩ | ⟨_,_,he⟩
    · change v x = 1 at he
      rw [he,mul_one]
      have hh (i : S) : (Z x).indicator (u f 0 x) i ≤ U := by
        by_cases hi'' : i ∈ Z x
        · rw [indicator_of_mem hi'']; exact (hu f 0 (by simp) x i).2
        · rw [indicator_of_notMem hi'']; exact zero_le_one.trans hU
      exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans
        (by simp [B])
    · rw [← he]; exact le_mul_of_one_le_left (hn x) hB1
  obtain ⟨i,hiJ⟩ := hne
  have hlow := lower_at_one (A := A) (X := univ) hd
    (fun x i => (hu f 1 (by simp) x i).1) (hi' 1 (by simp))
    (fun x _ => ⟨i,hm f x (hj hiJ), by
      rcases hsel x with ⟨hz,_⟩|⟨_,hz,_⟩
      · rwa [hz]
      · exact (show i ∈ Z x ∩ M f from hz.symm ▸ hiJ).1⟩)
  rw [probReal_univ] at hlow
  have h₁ : δ/2 ≤ total μ u f Z 1 := by
    have hvol := hact f 1 (by norm_num)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hv : 0 ≤ ∫ x, v x ∂μ := integral_nonneg hn
  change δ / 2 ≤ (∫ x, v x ∂μ) * (C * (B+1))
  change _ ≤ C * _ at htot
  linarith only [h₁,hv,htot,mul_le_mul_of_nonneg_left hhi hC.le]

/-- Uniform purely immobile seeding is necessary. Localize the stock test
to the thinly seeded set by taking the empty selection on its complement. -/
theorem necessary_si (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K)
    (hu : ∀ f t, t ∈ Icc (0:ℝ) 1 → ∀ x i, u f t x i ∈ Icc (0:ℝ) U)
    (h : MassTest μ α β k D M u)
    (hdata : SiteData (inputs α) (inputs β) A D u)
    (ha : Act μ A u) : SI μ (inputs α) (inputs β) A D u M := by
  classical
  intro ε he
  obtain ⟨δ,hd,hact⟩ := ha 1 2 one_pos (by norm_num) (ε/2) (half_pos he)
  let C := Real.exp (envelope α β U K)
  have hC : 0 < C := Real.exp_pos _
  let d := min (1/2) (δ * (ε/2) / C)
  have hd' : 0 < d := by unfold d; positivity
  have hd1 : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨d,hd',?_⟩
  intro f
  let v := supplyAt (inputs α) (inputs β) A D u M f ∅
  obtain ⟨Y,hY,hsel⟩ := select (M := M) hdata f ∅
  let X := {x | v x ≤ d}
  have hX : MeasurableSet X :=
    measurableSet_le (supply_measurable (M := M) hdata f ∅) measurable_const
  let Z := fun x => if x ∈ X then Y x else ∅
  have hZ (I : Set S) : MeasurableSet {x | Z x = I} := by
    have hme : MeasurableSet {x : Ω | (∅ : Set S) = I} := by
      by_cases hi : ∅ = I <;> simp [hi]
    have heq : {x | Z x = I} = X ∩ {x | Y x = I} ∪ Xᶜ ∩ {x : Ω | (∅ : Set S) = I} := by
      ext x
      by_cases hx : x ∈ X <;> simp [Z,hx]
    rw [heq]
    exact (hX.inter (hY I)).union (hX.compl.inter hme)
  have hgood (x : Ω) (hx : x ∈ X) : Siphon (inputs α) (inputs β) (tagAt A D u 0 f x) (Z x)
      ∧ Z x ∩ M f = ∅ ∧ v x = stock (u f 0 x) (Z x) := by
    simp only [Z,hx,↓reduceIte]
    exact (hsel x).resolve_left fun h' => ((show v x ≤ d from hx).trans_lt hd1).ne h'.2
  have hmob : ∃ J, ∀ x, Z x ∩ M f = J := by
    refine ⟨∅,?_⟩
    intro x
    by_cases hx : x ∈ X
    · exact (hgood x hx).2.1
    · simp [Z,hx]
  have htot := transport (A := A) hU hK hk hu h f Z hZ hmob (fun _ => 0)
    (integrable_const _) (fun _ => le_rfl) (fun x => by
      by_cases hx : x ∈ X
      · exact Or.inl (hgood x hx).1
      · exact Or.inr (Or.inl (by simp [Z,hx])))
  simp only [integral_zero,add_zero] at htot
  have hi := (h f Z hZ hmob).1
  have hstart : total μ u f Z 0 ≤ d := by
    have hh (x : Ω) : stock (u f 0 x) (Z x) ≤ d := by
      by_cases hx : x ∈ X
      · rw [← (hgood x hx).2.2]; exact hx
      · simpa [Z,hx,stock] using hd'.le
    exact (integral_mono (hi 0 (by norm_num)) (integrable_const d) hh).trans (by simp)
  have hlow := lower_at_one (A := A) (X := X) hd (fun x i => (hu f 1 (by simp) x i).1)
    (hi 1 (by norm_num)) (fun x hx => by
      obtain ⟨i,hi'⟩ := (hgood x hx).1.1
      exact ⟨i,(hgood x hx).1.2.1 hi',hi'⟩)
  have hh : d * C ≤ δ * (ε/2) := (le_div_iff₀ hC).mp (min_le_right _ _)
  change μ.real X < ε
  have hvol := hact f 1 (by norm_num)
  change total μ u f Z 1 ≤ C * total μ u f Z 0 at htot
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hlow,htot,hh,mul_le_mul_of_nonneg_left hstart hC.le,
    mul_lt_mul_of_pos_left hvol hd]

end
end SpatialMemory.Necessity

