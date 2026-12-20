module

public import SpatialMemory.Fenchel
public import SpatialMemory.Persistence
public import SpatialMemory.Attraction
public import SpatialMemory.BoundaryPersistence

@[expose] public section
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SpatialMemory

variable {S Ω F : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrated Fenchel lower bound from a single mobile component.
Sending L to infinity when its mean vanishes recovers the full cost q. -/
theorem mobile_fenchel {q u : Ω → S → ℝ} {i : S} {Q : ℝ}
    (hp : ∀ x j, 0 < q x j) (hn : ∀ x j, 0 ≤ u x j)
    (hc : ∀ x, q x i = Q) (hu : Integrable (fun x => u x i) μ)
    (he : Integrable (fun x => entropy (q x) (u x)) μ) (L : ℝ) :
    Q * (1-exp (-L)) - L * (∫ x, u x i ∂μ) ≤ ∫ x, entropy (q x) (u x) ∂μ := by
  have H (x : Ω) : Q * (1-exp (-L)) - L * u x i ≤ entropy (q x) (u x) := by
    have A := scalar_fenchel (hp x i) (hn x i) (-L)
    rw [hc] at A
    have B (j : S) (_ : j ∈ Finset.univ) :
        0 ≤ u x j * log (u x j / q x j) - u x j + q x j := by
      simpa using scalar_fenchel (hp x j) (hn x j) 0
    have C := Finset.single_le_sum B (Finset.mem_univ i)
    rw [hc] at C
    unfold entropy
    linarith
  have z := integral_mono ((integrable_const (Q*(1-exp (-L)))).sub (hu.const_mul L)) he H
  simp only [Pi.sub_apply] at z
  rw [integral_sub (integrable_const _) (hu.const_mul L), integral_const,
    probReal_univ, one_smul, integral_const_mul] at z
  exact z

/-- A strict uniform gap below the least equilibrium mobile mean
prevents any mobile mean from tending to zero. -/
theorem sublevel_mean {q : Ω → S → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {M : F → Set S} {Q : S → ℝ} {m : ℝ}
    (hp : ∀ x j, 0 < q x j) (_hm : 0 < m)
    (hc : ∀ f, ∀ i ∈ M f, m ≤ Q i ∧ ∀ x, q x i = Q i)
    (hn : ∀ f t, 0 < t → ∀ x j, 0 ≤ u f t x j)
    (hu : ∀ f t, 0 < t → ∀ i ∈ M f, Integrable (fun x => u f t x i) μ)
    (he : ∀ f t, 0 < t → Integrable (fun x => entropy (q x) (u f t x)) μ)
    {B T : ℝ} (hb : B < m)
    (h : ∀ f t, T ≤ t → (∫ x, entropy (q x) (u f t x) ∂μ) ≤ B) :
    Pers μ M u := by
  have H : Tendsto (fun L : ℝ => m * (1-exp (-L))) atTop (𝓝 m) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).const_mul m
  obtain ⟨L, hl, hL⟩ := ((H.eventually (lt_mem_nhds hb)).and
    (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨max T 1, (m * (1-exp (-L)) - B) / L, zero_lt_one.trans_le (le_max_right _ _),
    div_pos (sub_pos.mpr hl) hL, ?_⟩
  intro f t ht i hi
  have tp := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have F := mobile_fenchel hp (hn f t tp) (hc f i hi).2 (hu f t tp i hi) (he f t tp) L
  have A := mul_le_mul_of_nonneg_right (hc f i hi).1
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le)))
  rw [div_le_iff₀ hL]
  linarith [h f t ((le_max_left _ _).trans ht)]


/-- The finite-time test, stated using a common bound B strictly below
the least target rather than the equivalent strict supremum inequality. -/
theorem entropy_test {E : Type*} [Fintype E]
    {α β : E → S → ℕ} {U : ℝ}
    {M : F → Set S} {A : F → Ω → Set S} {D : F → Ω → Set E}
    {u : F → ℝ → Ω → S → ℝ} {k : Ω → E → ℝ}
    (h : RestartData μ α β k A D u M U)
    (fixed : ∀ L I, Restart.FixedStart (Restart.project α L I) (Restart.project β L I))
    (ha : Act μ A u)
    {q : Ω → S → ℝ} {Q : S → ℝ} {m : ℝ}
    (hp : ∀ x j, 0 < q x j) (hm : 0 < m)
    (hc : ∀ f, ∀ i ∈ M f, m ≤ Q i ∧ ∀ x, q x i = Q i)
    (he : ∀ f t, 0 < t → Integrable (fun x => entropy (q x) (u f t x)) μ)
    (budget : ∀ f, AntitoneOn (fun t => ∫ x, entropy (q x) (u f t x) ∂μ) (Ici 0))
    (attract : Tail μ A u → Attracted (fun f t => ∫ x, entropy (q x) (u f t x) ∂μ)) :
    Attracted (fun f t => ∫ x, entropy (q x) (u f t x) ∂μ) ↔
      ∃ T ≥ 0, ∃ B < m, ∀ f, (∫ x, entropy (q x) (u f T x) ∂μ) ≤ B := by
  constructor
  · intro t
    obtain ⟨T,hT,g⟩ := t (m/2) (half_pos hm)
    exact ⟨T,hT.le,m/2,half_lt_self hm,fun f => (g f T le_rfl).le⟩
  · rintro ⟨T,hT,B,hB,H⟩
    apply attract
    apply (persistence_iff h fixed ha).mp
    apply sublevel_mean hp hm hc h.nonneg h.integrable he hB (T := T)
    intro f t ht
    exact (budget f hT (hT.trans ht) ht).trans (H f)

end SpatialMemory

