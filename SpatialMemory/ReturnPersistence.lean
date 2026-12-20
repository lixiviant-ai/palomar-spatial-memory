module

public import SpatialMemory.ReturnSiphon
public import SpatialMemory.BoundaryLaw

@[expose] public section
namespace SpatialMemory.Strength
open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {B I C K T Ω X : Type} [Fintype B] [Fintype I]
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace Ω]

/-- K is the compact space of admissible marked states. The fixed target
is a coordinate of the mark. Type labels are discrete. Target positivity
and identification of enabled edges are required only almost surely in
the fixed mark distribution, allowing rates to tend to zero. -/
structure SiphonData (B I C K T : Type) [Fintype I] [MetricSpace K]
    [MetricSpace T] [MeasurableSpace T] where
  M : Set I
  R : B → Submodule ℝ (I → ℝ)
  α : B → C → I → ℕ
  F : B → C → C → ℝ
  r : I → ℝ
  hr : ∀ i, 0 < r i
  state : I → C(K,ℝ)
  nn : ∀ z i, 0 ≤ state i z
  mark : C(K,T)
  ρ : ProbabilityMeasure T
  tag : T → B
  discrete : ∀ b : B → ℝ, Continuous (b ∘ tag)
  full : ∀ b, ∃ᵐ t ∂(ρ : Measure T), tag t = b
  q : I → C(T,ℝ)
  target : ∀ᵐ t ∂(ρ : Measure T), ∀ i, 0 < q i t
  inventory : ∀ z, ∀ k : I → ℝ, (∀ i ∈ M, k i = 0) →
    (∀ v ∈ R (tag (mark z)), ∑ i, k i*v i = 0) →
    ∑ i, k i*(state i z-q i (mark z)) = 0
  loss : C(K,ℝ)
  loss_nn : ∀ z, 0 ≤ loss z
  edges : ∀ᵐ t ∂(ρ : Measure T), ∀ z, mark z = t → loss z = 0 →
    ∀ c d, F (tag t) c d ≠ 0 →
      faceActivity (α (tag t)) r (fun i => state i z) c =
      faceActivity (α (tag t)) r (fun i => state i z) d

namespace SiphonData
variable (D : SiphonData B I C K T)

def pairing (b : B → I → ℝ) : C(K,ℝ) :=
  ⟨fun z => ∑ i, b (D.tag (D.mark z)) i*(D.state i z-D.q i (D.mark z)),by
    apply continuous_finsetSum
    intro i _
    exact ((D.discrete (fun d => b d i)).comp D.mark.continuous).mul
      ((D.state i).continuous.sub ((D.q i).continuous.comp D.mark.continuous))⟩

def compatible (p : ProbabilityMeasure K) : Prop :=
  (p : Measure K).map D.mark = (D.ρ : Measure T) ∧
    ∀ b : B → I → ℝ, (∀ d, ∀ v ∈ D.R d, ∑ i, b d i*v i = 0) →
      (∀ i ∈ D.M, ∀ d d', b d i = b d' i) → expect (D.pairing b) p = 0

omit [Fintype B] [CompactSpace K] [CompactSpace T] in
theorem compatibleLimit (law : X → ℝ → ProbabilityMeasure K)
    (h : ∀ f t, 0 < t → D.compatible (law f t))
    (p : ProbabilityMeasure K)
    (common : ∀ g : C(K,ℝ), ∀ c : ℝ, (∀ f t, 0 < t → expect g (law f t) = c) → expect g p = c) :
    D.compatible p := by
  refine ⟨?_,fun b hb hm => common _ _ (fun f t ht => (h f t ht).2 b hb hm)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map D.mark.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  apply common ⟨fun z => g (D.mark z),g.continuous.comp D.mark.continuous⟩
  intro f t ht
  rw [← (h f t ht).1,
    integral_map D.mark.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  rfl

omit [CompactSpace T] in
theorem positiveLaw {allowed : Set (Set I)}
    (test : passesPatterns D.M D.α D.F D.R allowed)
    (p : ProbabilityMeasure K) (hp : D.compatible p)
    (mobile : ∀ j ∈ D.M, ∀ᵐ z ∂(p : Measure K), D.state j z = expect (D.state j) p)
    (loss : ∀ᵐ z ∂(p : Measure K), D.loss z = 0)
    (ha : {i | expect (D.state i) p = 0} ∩ D.M ∈ allowed) :
    ∀ᵐ z ∂(p : Measure K), ∀ i, 0 < D.state i z := by
  have hmap : AEMeasurable D.mark (p : Measure K) := D.mark.continuous.measurable.aemeasurable
  refine patternLawPositive (p : Measure K) (D.tag ∘ D.mark) D.M D.R D.α D.F
    (fun z i => D.state i z) (fun z i => D.q i (D.mark z)) D.r
    (fun i => expect (D.state i) p) test ?_ D.hr ?_ ?_ (ae_of_all _ D.nn) ?_ ?_ ha
  · intro b h
    apply D.full b
    rw [← hp.1]
    have hm : MeasurableSet {t | ¬ D.tag t = b} := by
      let g : B → ℝ := fun d => if d = b then 0 else 1
      have hc := (isClosed_eq (D.discrete g) (continuous_const (y := (0:ℝ)))).measurableSet.compl
      apply MeasurableSet.compl (s := {t | D.tag t = b})
      simpa [g,Function.comp_def] using hc.compl
    exact (ae_map_iff hmap hm).mpr h
  · have h := D.target
    rw [← hp.1] at h
    exact ae_of_ae_map hmap h
  · refine ⟨ae_of_all _ D.inventory,?_⟩
    intro b hb hm
    exact ⟨(D.pairing b).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),hp.2 b hb hm⟩
  · rw [ae_all_iff]
    intro i
    by_cases h : i ∈ D.M
    · filter_upwards [mobile i h] with z hz _
      exact hz
    exact ae_of_all _ fun _ hi => (h hi).elim
  have he := D.edges
  rw [← hp.1] at he
  filter_upwards [ae_of_ae_map hmap he,loss] with z hz h0
  exact hz z rfl h0

omit [CompactSpace T] in
/-- Persistence under the test for nonempty mobile loss. The argument
uses the entropy budget and backward windows of boundary_law. No
persistence or positive lower bound is assumed for any limit profile. -/
theorem persistence (test : passesPatterns D.M D.α D.F D.R {J | J.Nonempty})
    {μ : Measure Ω} {u : X → ℝ → Ω → I → ℝ} {H E : X → ℝ → ℝ}
    (budget : Budget H E)
    (back : ∀ L > 0, ∃ c > 0, ∀ f i, i ∈ D.M → ∀ t > L,
      ∀ s ∈ Icc (t-L) t, (∫ x, u f s x i ∂μ) ≤ c*(∫ x, u f t x i ∂μ))
    (law : X → ℝ → ProbabilityMeasure K)
    (compat : ∀ f t, 0 < t → D.compatible (law f t))
    (cost : C(K,ℝ)) (Q : I → ℝ)
    (means : ∀ f t, 0 < t → ∀ i ∈ D.M, expect (D.state i) (law f t) = ∫ x, u f t x i ∂μ)
    (energy : ∀ f t, 0 < t → expect cost (law f t) = H f t)
    (reaction : ∀ f t, 0 < t → expect D.loss (law f t) ≤ E f t)
    (poincare : ∃ c > 0, ∀ f t, 0 < t → ∀ i ∈ D.M, variance (D.state i) (law f t) ≤ c*E f t)
    (lower : ∀ f t, 0 < t → ∀ i ∈ D.M, ∀ L : ℝ,
      Q i*(1 - Real.exp (-L)) - L*(∫ x, u f t x i ∂μ) ≤ H f t) :
    Pers μ (fun _ => D.M) u := by
  by_contra fail
  obtain ⟨i,hi,p,_,common,mobile,zero,loss,_⟩ := boundary_law fail budget back law
    D.state D.loss cost Q (fun i _ z => D.nn z i) D.loss_nn means energy reaction poincare lower
  obtain ⟨z,hz,hz'⟩ := ((mobile i hi).and zero).exists
  have pos := D.positiveLaw test p (D.compatibleLimit law compat p common)
    mobile loss ⟨i,hz.symm.trans hz',hi⟩
  obtain ⟨x,hx,hx'⟩ := (pos.and zero).exists
  exact (hx i).ne' hx'

end SiphonData

end
end SpatialMemory.Strength
