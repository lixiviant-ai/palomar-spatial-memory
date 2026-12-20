module

public import SpatialMemory.BoundaryLaw
public import SpatialMemory.EntropyLocal

@[expose] public section
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SpatialMemory.Boundary
open Selection

variable {S E B Ω F : Type*} [Fintype S] [Fintype E] [MetricSpace B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : S → ℝ}

abbrev Site (B : Type*) {S : Type*} (U : S → ℝ) := B × Icc (0 : S → ℝ) U

def value (z : Site B U) : S → ℝ := z.2.val

def joint (μ : Measure Ω) [IsProbabilityMeasure μ] (mark : Ω → B)
    (v : Ω → Icc (0 : S → ℝ) U) (hm : Measurable mark) (hv : Measurable v) :
    ProbabilityMeasure (Site B U) :=
  ⟨μ.map (fun x => (mark x, v x)),
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hv).aemeasurable).mpr inferInstance⟩

omit [CompactSpace B] in
theorem joint_expect (g : C(Site B U,ℝ)) {mark : Ω → B} {v : Ω → Icc (0 : S → ℝ) U}
    (hm : Measurable mark) (hv : Measurable v) :
    expect g (joint μ mark v hm hv) = ∫ x, g (mark x, v x) ∂μ :=
  integral_map (hm.prodMk hv).aemeasurable g.continuous.aestronglyMeasurable

theorem joint_integrable (g : C(Site B U,ℝ)) {mark : Ω → B}
    {v : Ω → Icc (0 : S → ℝ) U} (hm : Measurable mark) (hv : Measurable v) :
    Integrable (fun x => g (mark x, v x)) μ :=
  (g.continuous.integrable_of_hasCompactSupport
    (μ := (joint μ mark v hm hv : Measure (Site B U)))
    (HasCompactSupport.of_compactSpace _)).comp_measurable (hm.prodMk hv)

def coord (i : S) : C(Site B U,ℝ) :=
  ⟨fun z => value z i, (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)⟩

def cost {r : S → ℝ} (hr : ∀ i, 0 < r i) (A : ℝ) : C(Site B U,ℝ) :=
  ⟨fun z => entropy r (value z) - A,
    ((entropy_continuous hr).comp (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const⟩

def loss (α β : E → S → ℕ) (r : S → ℝ) (k : C(B,E → ℝ)) : C(Site B U,ℝ) :=
  ⟨fun z => ∑ e, edgeD α β r (k z.1) (value z) e, by
    have h (a : S → ℕ) : Continuous (fun z : Site B U => mono (value z / r) a) :=
      continuous_finsetProd _ fun i _ => ((coord (B := B) (U := U) i).continuous.div_const
        (r i)).pow _
    refine continuous_finsetSum _ fun e _ => ?_
    have hc : Continuous (fun z : Site B U => k z.1 e) :=
      (continuous_apply e).comp (k.continuous.comp continuous_fst)
    exact (hc.mul continuous_const).mul (((h (α e)).sqrt.sub (h (β e)).sqrt).pow 2)⟩

variable {α β : E → S → ℕ} {r : S → ℝ} {k : C(B,E → ℝ)}

omit [Fintype E] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem edge_nonneg (hr : ∀ i, 0 < r i) (hk : ∀ b e, 0 ≤ k b e) (z : Site B U) (e : E) :
    0 ≤ edgeD α β r (k z.1) (value z) e :=
  mul_nonneg (mul_nonneg (hk _ _) (mono_positive hr _).le) (sq_nonneg _)

omit [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem enabled_equal (hr : ∀ i, 0 < r i) (hk : ∀ b e, 0 ≤ k b e) (z : Site B U)
    (hz : loss α β r k z = 0) (e : E) (he : 0 < k z.1 e) :
    mono (value z / r) (α e) = mono (value z / r) (β e) := by
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun j _ => edge_nonneg (α := α) (β := β) hr hk z j)).mp hz e (Finset.mem_univ e)
  have h := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp eq).resolve_left (mul_pos he (mono_positive hr _)).ne'))
  have nn (a : S → ℕ) : 0 ≤ mono (value z / r) a :=
    Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (z.2.property.1 i) (hr i).le) _
  exact (Real.sqrt_inj (nn _) (nn _)).mp h

omit [IsProbabilityMeasure μ] in
/-- Continuous residuals encode local linear constraints, tested by their squares. -/
theorem common_constraints {mark : Ω → B} {v : F → ℝ → Ω → Icc (0 : S → ℝ) U}
    {p : ProbabilityMeasure (Site B U)}
    (common : ∀ g : C(Site B U,ℝ), ∀ c : ℝ, (∀ f t, 0 < t →
      (∫ x, g (mark x,v f t x) ∂μ) = c) → expect g p = c)
    (g : C(Site B U,ℝ)) (hg : ∀ f t, 0 < t → ∀ᵐ x ∂μ, g (mark x,v f t x) = 0) :
    ∀ᵐ z ∂(p : Measure (Site B U)), g z = 0 := by
  have z : expect (g*g) p = 0 := by
    apply common
    intro f t ht
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hg f t ht] with x hx
    exact mul_eq_zero_of_left hx _
  filter_upwards [vanishing (g*g) p (fun x => mul_self_nonneg (g x)) z.le] with x hx
  exact mul_self_eq_zero.mp hx

end SpatialMemory.Boundary
