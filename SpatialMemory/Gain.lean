module

public import SpatialMemory.Seeds

@[expose] public section
namespace SpatialMemory
open MeasureTheory Set
noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]

/-- Species required on one side of a reaction. -/
def inputs (α : E → S → ℕ) (e : E) : Set S := {j | 0 < α e j}

/-- Gross production by one reaction, before subtracting consumption. -/
def produced (α β : E → S → ℕ) (k : Ω → E → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (f : F) (t : ℝ) (x : Ω) (e : E) (i : S) : ℝ :=
  (β e i : ℝ) * k x e * ∏ j, u f t x j ^ α e j

omit [MeasurableSpace Ω] in
/-- For a fixed input floor d and a fixed rate floor r, all enabled
reactions with positive productivity have a common positive source floor. -/
theorem production_floor (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (u : F → ℝ → Ω → S → ℝ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∃ z : ℝ, 0 < z ∧ ∀ f t x e i, i ∈ inputs β e → r ≤ k x e →
      (∀ j ∈ inputs α e, d ≤ u f t x j) → z ≤ produced α β k u f t x e i := by
  let D := ∑ e, ∑ i, α e i
  let y := min d 1
  have hy : 0 < y := lt_min hd one_pos
  refine ⟨r * y^D,by positivity,?_⟩
  intro f t x e i hi hk hu
  have he : ∑ j, α e j ≤ D :=
    Finset.single_le_sum (f := fun e => ∑ j, α e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have hpow := pow_le_pow_of_le_one hy.le (min_le_right d 1) he
  have hprod : y ^ (∑ j, α e j) = ∏ j, y ^ α e j := by rw [Finset.prod_pow_eq_pow_sum]
  have hp : y^D ≤ ∏ j, u f t x j ^ α e j := by
    refine (hpow.trans_eq hprod).trans ?_
    apply Finset.prod_le_prod₀ (fun j _ => pow_nonneg hy.le _)
    intro j _
    by_cases hj : 0 < α e j
    · exact pow_le_pow_left₀ hy.le ((min_le_left d 1).trans (hu j hj)) _
    · simp [Nat.eq_zero_of_not_pos hj]
  have hβ : (1:ℝ) ≤ β e i := by
    change 0 < β e i at hi
    exact_mod_cast hi
  exact mul_le_mul (hk.trans (le_mul_of_one_le_left (hr.le.trans hk) hβ))
    hp (by positivity) (hr.le.trans (hk.trans (le_mul_of_one_le_left (hr.le.trans hk) hβ)))

/-- Minimum mass available from a positive set after a fixed heat delay.
A mobile species can receive this contribution at every site. -/
def spreadsTo (M : Set S) (X : Set Ω) (i : S) : Set Ω := {x | x ∈ X ∨ i ∈ M}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ}
    {A : F → Ω → Set S} {D : F → Ω → Set E} {u : F → ℝ → Ω → S → ℝ}
    {M : F → Set S} {k : Ω → E → ℝ}

/-- Lower comparisons for a single species with bounded loss, at fixed
positive delays. The second test can use any initial time up to a/2.
The third uses a lower source bound during the middle quarter. -/
structure DelayedComparison (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (u : F → ℝ → Ω → S → ℝ) (M : F → Set S) : Prop where
  comparison : ∀ a b η : ℝ, 0 < a → a < b → 0 < η → ∃ c : ℝ, 0 < c ∧
    ∀ f X i, η ≤ μ.real X → ∀ z : ℝ, 0 < z →
    ((∃ s ∈ Icc 0 (a/2), ∀ x ∈ X, z ≤ u f s x i) ∨
     (∃ e, ∀ s ∈ Icc (a/2) (3*a/4), ∀ x ∈ X, z ≤ produced α β k u f s x e i)) →
    Floor (u f) (spreadsTo (M f) X i) i a b (c*z)

/-- Fixed ambient rates can be uniformly cut off outside a small-volume set. -/
def RateTails (μ : Measure Ω) (k : Ω → E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ μ.real {x | ∃ e, 0 < k x e ∧ k x e < r} < ε

omit [IsProbabilityMeasure μ] in
theorem DelayedComparison.propagate (h : DelayedComparison μ α β k u M)
    (hr : RateTails μ k) (hk : ∀ f x, ∀ e ∈ D f x, 0 < k x e) :
    CanPropagate μ (inputs α) (inputs β) A D u M := by
  intro ε hε
  obtain ⟨r,hR,hsmall⟩ := hr ε hε
  let L := {x | ∃ e, 0 < k x e ∧ k x e < r}
  refine ⟨fun _ => L,fun _ => hsmall,?_⟩
  intro bad hbad d η hd he a b q ha hb hq
  obtain ⟨c,hc,hgain⟩ := h.comparison a b η ha hb he
  obtain ⟨z,hz,hprod⟩ := production_floor α β k u hq hR
  let w := min q (min (d / (Fintype.card S + 1 : ℝ)) z)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨c*w,mul_pos hc hw,?_⟩
  intro f C hC i hfeed
  let X := sites (tagAt A D u d f) (bad f) C
  apply hgain f X i hC w hw
  rcases hfeed with hold | hseed | ⟨e,hen,hi,hin⟩
  · refine Or.inl ⟨a/2,⟨(half_pos ha).le,le_rfl⟩,fun x hx => ?_⟩
    exact (min_le_left _ _).trans (hold _ ⟨le_rfl,by linarith⟩ x hx)
  · refine Or.inl ⟨0,⟨le_rfl,(half_pos ha).le⟩,fun x hx => ?_⟩
    have hseed' : i ∈ (tagAt A D u d f x).seeded := by rw [hx.1]; exact hseed
    exact (min_le_right _ _).trans ((min_le_left _ _).trans hseed')
  · refine Or.inr ⟨e,?_⟩
    intro s hs x hx
    have hen' : e ∈ (tagAt A D u d f x).enabled := by rw [hx.1]; exact hen
    have hk' : r ≤ k x e := le_of_not_gt fun hlt =>
      hx.2 (hbad f (show x ∈ L from ⟨e,hk f x e hen',hlt⟩))
    refine (min_le_right _ _).trans ((min_le_right _ _).trans (hprod f s x e i hi hk' ?_))
    exact fun j hj => hin j hj _ ⟨hs.1,by linarith [hs.2]⟩ x hx

open Filter Topology

/-- The rate-tail hypothesis follows from finiteness of the reaction list
and measurability. The same bad set works for every preparation. -/
theorem rateTails_of_measurable (hm : ∀ e, Measurable fun x => k x e) :
    RateTails μ k := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  let A := fun n => {x | ∃ e, 0 < k x e ∧ k x e < r n}
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hempty : (⋂ n, A n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have h : ∀ᶠ n in atTop, ∀ e, 0 < k x e → r n < k x e := by
      apply eventually_all.mpr
      intro e
      by_cases hp : 0 < k x e
      · exact (hr.eventually (gt_mem_nhds hp)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hp h)
    obtain ⟨n,hn⟩ := h.exists
    obtain ⟨e,hp,hlt⟩ := mem_iInter.mp hx n
    exact (hn e hp).not_ge hlt.le
  have meas (n : ℕ) : NullMeasurableSet (A n) μ := by
    unfold A
    rw [ofPred_exists]
    exact (MeasurableSet.iUnion fun e =>
      (measurableSet_lt measurable_const (hm e)).inter
        (measurableSet_lt (hm e) measurable_const)).nullMeasurableSet
  have mono : Antitone A := by
    intro n m h
    rintro x ⟨e,hp,hlt⟩
    refine ⟨e,hp,hlt.trans_le ?_⟩
    unfold r
    gcongr
  have ht := tendsto_measure_iInter_atTop meas mono ⟨0,measure_ne_top μ _⟩
  rw [hempty,measure_empty] at ht
  have hreal : Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  intro ε he
  obtain ⟨n,hn⟩ := (hreal.eventually (gt_mem_nhds he)).exists
  exact ⟨r n,by unfold r; positivity,hn⟩

/-- Activation for a spatial network from the two initial seeding tests
and delayed single-species lower comparisons. -/
theorem DelayedComparison.activation (h : DelayedComparison μ α β k u M)
    (hkm : ∀ e, Measurable fun x => k x e)
    (hk : ∀ f x, ∀ e ∈ D f x, 0 < k x e)
    (hm : ∀ f x, M f ⊆ A f x)
    (he : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x)
    (hu : ∀ f x i, 0 ≤ u f 0 x i)
    (hs : SM μ (inputs α) (inputs β) A D u M)
    (hi : SI μ (inputs α) (inputs β) A D u M) :
    Act μ A u :=
  activate hm he hu hs hi (h.propagate (rateTails_of_measurable hkm) hk)

end
end SpatialMemory
