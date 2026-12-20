module

public import SpatialMemory.Spread

@[expose] public section
namespace SpatialMemory
open MeasureTheory Set
noncomputable section
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Finite E]

/-- Total initial supply of a candidate siphon. -/
def stock (v : S → ℝ) (Z : Set S) : ℝ :=
  ∑ i, Z.indicator v i

/-- The local capped minimum, taken before spatial integration. -/
def sigma (src dst : E → Set S) (b : Bin S E) (M J : Set S) (v : S → ℝ) : ℝ :=
  sInf (insert (1:ℝ) {r | ∃ Z, Siphon src dst b Z ∧ Z ∩ M = J ∧ r = stock v Z})

variable {src dst : E → Set S} {b : Bin S E} {v : S → ℝ} {M J : Set S}

omit [Finite E] in
theorem sigma_le (hv : ∀ i, 0 ≤ v i) :
    sigma src dst b M J v ≤ 1 ∧
    ∀ Z, Siphon src dst b Z → Z ∩ M = J → sigma src dst b M J v ≤ stock v Z := by
  let A := insert (1:ℝ) {r | ∃ Z, Siphon src dst b Z ∧ Z ∩ M = J ∧ r = stock v Z}
  have h : BddBelow A := by
    refine ⟨0,?_⟩
    rintro r (rfl|⟨Z,_,_,rfl⟩)
    · exact zero_le_one
    · exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun i _ => hv i) _
  exact ⟨csInf_le h (mem_insert _ _), fun Z hZ hj =>
    csInf_le h (Or.inr ⟨Z,hZ,hj,rfl⟩)⟩

omit [Finite E] in
theorem sigma_hit {d : ℝ} (hd : 0 < d) (hv : ∀ i, 0 ≤ v i)
    (high : d < sigma src dst b M J v)
    (tag : ∀ i, d / (Fintype.card S + 1 : ℝ) ≤ v i → i ∈ b.seeded) :
    Hit src dst M J b := by
  intro Z hZ hj
  by_contra hn
  let r := d / (Fintype.card S + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : (Fintype.card S + 1 : ℝ)*r = d := mul_div_cancel₀ _ (by positivity)
  have hu (i : S) : Z.indicator v i ≤ r := by
    by_cases hi : i ∈ Z
    · rw [indicator_of_mem hi]
      exact (not_le.mp (fun h => hn ⟨i,hi,tag i h⟩ : ¬ r ≤ v i)).le
    · rw [indicator_of_notMem hi]; exact hr.le
  have hsum : stock v Z ≤ (Fintype.card S : ℝ)*r := by
    simpa [stock] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i)
  have hlo := high.trans_le ((sigma_le hv).2 Z hZ hj)
  linarith

/-- Data at one fixed seeding threshold. -/
def tagAt (A : F → Ω → Set S) (D : F → Ω → Set E) (u : F → ℝ → Ω → S → ℝ)
    (d : ℝ) (f : F) (x : Ω) : Bin S E :=
  ⟨A f x,D f x,{i | d / (Fintype.card S + 1 : ℝ) ≤ u f 0 x i}⟩

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : F → Ω → Set S} {D : F → Ω → Set E} {u : F → ℝ → Ω → S → ℝ}
    {mobile : F → Set S}

def supplyAt (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) (f : F) (J : Set S) (x : Ω) : ℝ :=
  sigma src dst (tagAt A D u 0 f x) (mobile f) J (u f 0 x)

/-- Quantitative mobile seeding, with a common margin for finitely many lists. -/
def SM (μ : Measure Ω) (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ f, ∀ J ⊆ mobile f, J.Nonempty →
    m ≤ ∫ x, supplyAt src dst A D u mobile f J x ∂μ

/-- Purely immobile seeding. -/
def SI (μ : Measure Ω) (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ f,
    μ.real {x | supplyAt src dst A D u mobile f ∅ x ≤ d} < ε

/-- Each edge can propagate lower bounds outside the rare low-rate set.
Only a single local production step is required at each positive time scale. -/
def CanPropagate (μ : Measure Ω) (src dst : E → Set S) (A : F → Ω → Set S)
    (D : F → Ω → Set E) (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ low : F → Set Ω, (∀ f, μ.real (low f) < ε) ∧
    ∀ bad : F → Set Ω, (∀ f, low f ⊆ bad f) → ∀ d η : ℝ, 0 < d → 0 < η →
    LocalStep μ src dst mobile u (tagAt A D u d) bad η

/-- The sufficiency direction of activation from local supply estimates.
This uses finite category compression, without passage to a weak limit. -/
theorem activate (hm : ∀ f x, mobile f ⊆ A f x)
    (he : ∀ f x, ∀ e ∈ D f x, src e ⊆ A f x)
    (hu : ∀ f x i, 0 ≤ u f 0 x i)
    (hs : SM μ src dst A D u mobile) (hi : SI μ src dst A D u mobile)
    (hc : CanPropagate μ src dst A D u mobile) :
    Act μ A u := by
  obtain ⟨m,hM,H⟩ := hs
  intro a b ha hb ε hε
  let r := min ε (m/2) / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d,hd,hD⟩ := hi r hr
  obtain ⟨L,hL,hstep⟩ := hc r hr
  let bad := fun f => L f ∪ {x | supplyAt src dst A D u mobile f ∅ x ≤ d}
  let η := r / (Nat.card (Bin S E) + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hcost (f : F) : μ.real (bad f) + Nat.card (Bin S E)*η < min ε (m/2) := by
    have hb' : μ.real (bad f) < r+r :=
      (measureReal_union_le _ _).trans_lt (add_lt_add (hL f) (hD f))
    have hn : (Nat.card (Bin S E) + 1 : ℝ)*η = r := by
      unfold η
      exact mul_div_cancel₀ _ (by positivity)
    have hr' : r*4 = min ε (m/2) := by unfold r; ring
    linarith
  let z := min d (m/2)
  have hz : 0 < z := lt_min hd (half_pos hM)
  have step := hstep bad (fun _ => subset_union_left) z η hz hη
  refine step.compress (ε := ε) hη (fun f => (lt_min_iff.mp (hcost f)).1) hm he ?_ ?_ a b ha hb
  · intro f J hj hn
    have hl := H f J hj hn
    have hInt : Integrable (supplyAt src dst A D u mobile f J) μ := by
      by_contra h
      rw [integral_undef h] at hl
      exact hM.not_ge hl
    have hw := witnesses (δ := m/2) hInt
      (fun x => (sigma_le (src := src) (dst := dst) (b := tagAt A D u 0 f x)
        (M := mobile f) (J := J) (hu f x)).1) (by linarith)
    refine ((lt_min_iff.mp (hcost f)).2.trans_le hw).trans_le (measureReal_mono ?_)
    intro x hx
    exact sigma_hit hz (hu f x) ((min_le_right d (m/2)).trans_lt hx) (fun _ h => h)
  · intro f x hx
    have h : d < supplyAt src dst A D u mobile f ∅ x :=
      lt_of_not_ge (fun h => hx (Or.inr h))
    exact sigma_hit hz (hu f x) ((min_le_left d (m/2)).trans_lt h) (fun _ h => h)

end
end SpatialMemory
