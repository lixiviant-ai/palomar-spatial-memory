module

public import SpatialMemory.Catalyst

@[expose] public section

open MeasureTheory Filter Set Topology
namespace SpatialMemory.Catalyst

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Damped Duhamel kernel for a one-unit lookback. The time coordinate
is the lag. At lag one the atom is the unreacted initial contribution.
The reaction identity requires integrable lag weights on each tested rectangle. -/
structure HeatStep (μ : Measure Ω) (k m : ℝ) where
  heat : ℝ → Ω → Measure Ω
  prob : ∀ s > 0, ∀ x, IsProbabilityMeasure (heat s x)
  law : Ω → Measure (ℝ × Ω)
  normalized : ∀ x, IsProbabilityMeasure (law x)
  lags : ∀ x, ∀ᵐ z ∂law x, z.1 ∈ Ioc (0 : ℝ) 1
  initial : ∀ x S, MeasurableSet S →
    (law x).real ({1} ×ˢ S) = Real.exp (-k) * (heat 1 x).real S
  reaction : ∀ x I S, MeasurableSet I → I ⊆ Ioo (0:ℝ) 1 → MeasurableSet S →
    IntegrableOn (fun s => k * Real.exp (-k*s) * (heat s x).real S) I volume ∧
    (law x).real (I ×ˢ S) =
      ∫ s in I, k * Real.exp (-k*s) * (heat s x).real S
  minor : ∀ x S, MeasurableSet S →
    m * μ.real S ≤ (law x).real (Ioo (0:ℝ) 1 ×ˢ S)

/-- At a reaction event, the first deficit is multiplied by 1-c.
The second deficit is mixed with the first using weights 1-c and c. -/
def update (c a b : ℝ → Ω → ℝ) (t : ℝ) (z : ℝ × Ω) : ℝ :=
  let s := t - z.1
  if z.1 < 1 then (1 - c s z.2) * a s z.2 + c s z.2 * b s z.2 else a s z.2

/-- One Duhamel identity, with the integrability condition made explicit. -/
def Evolves {μ : Measure Ω} {k m : ℝ} (K : HeatStep μ k m)
    (c a b : ℝ → Ω → ℝ) : Prop :=
  ∀ t ≥ (1:ℝ), ∀ x, Integrable (update c a b t) (K.law x) ∧
    a t x = ∫ z, update c a b t z ∂K.law x

variable {μ : Measure Ω} {k m : ℝ} {G : Set Ω} {q : ℝ}

/-- One loss estimate, valid for either field. -/
theorem improve (K : HeatStep μ k m) (hG : MeasurableSet G)
    (hq : 0 ≤ q) {c a b : ℝ → Ω → ℝ} (ha : Evolves K c a b)
    (box : ∀ t ≥ 0, ∀ x, c t x ∈ Icc (0:ℝ) 1)
    (core : ∀ t ≥ 0, ∀ x ∈ G, q ≤ c t x)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : ∀ t ≥ T, ∀ x, a t x ≤ M ∧ b t x ≤ M / 2)
    (t : ℝ) (ht : T+1 ≤ t) (x : Ω) :
    a t x ≤ M * (1 - q * m * μ.real G / 2) := by
  let ν := K.law x
  let _ : IsProbabilityMeasure ν := K.normalized x
  let A := Ioo (0:ℝ) 1 ×ˢ G
  have hA : MeasurableSet A := measurableSet_Ioo.prod hG
  let f := A.indicator (fun _ => M*q/2)
  have hi : Integrable f ν := (integrable_const _).indicator hA
  obtain ⟨hu,he⟩ := ha t (by linarith) x
  have hs : update c a b t ≤ᵐ[ν] fun z => M - f z := by
    filter_upwards [K.lags x] with z hz
    have htime : T ≤ t-z.1 := by linarith [hz.2]
    have h0 := hT.trans htime
    obtain ⟨h1,h2⟩ := h _ htime z.2
    obtain ⟨hc,hc'⟩ := box _ h0 z.2
    have hbound := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc'))
      (mul_le_mul_of_nonneg_left h2 hc)
    simp only [update, f]
    by_cases hlag : z.1 < 1
    · rw [ite_eq_left hlag]
      by_cases hg : z.2 ∈ G
      · rw [indicator_of_mem (show z ∈ A from ⟨⟨hz.1,hlag⟩,hg⟩)]
        nlinarith [mul_le_mul_of_nonneg_left (core _ h0 _ hg) hM]
      · rw [indicator_of_notMem (show z ∉ A from fun hz' => hg hz'.2)]
        nlinarith
    · rw [ite_eq_right hlag, indicator_of_notMem (show z ∉ A from fun hz' => hlag hz'.1.2),sub_zero]
      exact h1
  have hint := integral_mono_ae hu ((integrable_const M).sub hi) hs
  change (∫ z, update c a b t z ∂ν) ≤ ∫ z, M - f z ∂ν at hint
  rw [integral_sub (integrable_const M) hi,integral_const,probReal_univ,one_smul] at hint
  have hf : (∫ z, f z ∂ν) = ν.real A * (M*q/2) := by
    rw [show f = A.indicator (fun _ => M*q/2) from rfl,integral_indicator hA,
      setIntegral_const,smul_eq_mul]
  rw [hf] at hint
  rw [he]
  have hw : m * μ.real G ≤ ν.real A := K.minor x G hG
  apply hint.trans
  linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ M*q/2 by positivity)]

/-- The weighted maximum of the two deficits contracts once per unit of time.
The tail induction avoids differentiating a supremum or interpolating norms. -/
theorem mobile_bound (K₁ K₂ : HeatStep μ k m) (hG : MeasurableSet G)
    (hq : 0 < q) (hm : 0 < m) (hg : 0 < μ.real G)
    {c a b : ℝ → Ω → ℝ} (ha : Evolves K₁ c a 0) (hb : Evolves K₂ c b a)
    (box : ∀ t ≥ 0, ∀ x, c t x ∈ Icc (0:ℝ) 1)
    (core : ∀ t ≥ 0, ∀ x ∈ G, q ≤ c t x)
    (start : ∀ t ≥ 0, ∀ x, a t x ≤ 1 ∧ b t x ≤ 1) :
    let ρ := q*m*μ.real G/2
    ∀ t ≥ 0, ∀ x, a t x ≤ Real.exp (-ρ*(t-1)) ∧
      b t x ≤ 2 * Real.exp (-ρ*(t-1)) := by
  let ρ := q*m*μ.real G/2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have step : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
  have hh (n : ℕ) (t : ℝ) (ht : n ≤ t) (x : Ω) :
      a t x ≤ Real.exp (-ρ*n) ∧ b t x ≤ 2 * Real.exp (-ρ*n) := by
    induction n generalizing t x with
    | zero =>
      rw [Nat.cast_zero] at ht
      obtain ⟨ha',hb'⟩ := start t ht x
      simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      exact ⟨ha',by linarith⟩
    | succ n ih =>
      rw [Nat.cast_succ] at ht ⊢
      let M := Real.exp (-ρ*n)
      have hp : 0 < M := Real.exp_pos _
      have h1 := improve K₁ hG hq.le ha box core (Nat.cast_nonneg n) hp.le
        (fun s hs y => ⟨(ih s hs y).1,by exact (half_pos hp).le⟩) t ht x
      have h2 := improve K₂ hG hq.le hb box core (Nat.cast_nonneg n)
        (show 0 ≤ 2 * M by positivity)
        (fun s hs y => ⟨(ih s hs y).2,by simpa [M] using (ih s hs y).1⟩) t ht x
      rw [mul_add,mul_one,Real.exp_add]
      exact ⟨h1.trans (mul_le_mul_of_nonneg_left step hp.le),
        h2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left step (by positivity))⟩
  dsimp only
  intro t ht x
  have hl := hh ⌊t⌋₊ t (Nat.floor_le ht) x
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (show t-1 ≤ (⌊t⌋₊:ℝ) by linarith [Nat.lt_floor_add_one t]) (neg_nonpos.mpr hρ.le))
  exact ⟨hl.1.trans he, hl.2.trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

variable {γ : ℝ}
/-- Two mobile concentrations driven by an immobile logistic catalyst.
The equations are the damped Duhamel identities for the deficits 1-a
and 1-b, with the same exchange rate k. -/
structure Cycle (Ka Kb : HeatStep μ k m) (γ : ℝ)
    (c₀ : Ω → ℝ) (a b : ℝ → Ω → ℝ) : Prop where
  initialBox : ∀ x, c₀ x ∈ Icc (0:ℝ) 1
  measurable : Measurable c₀
  measurableA : ∀ t ≥ 0, Measurable (a t)
  measurableB : ∀ t ≥ 0, Measurable (b t)
  box : ∀ t ≥ 0, ∀ x, a t x ∈ Icc (0:ℝ) 1 ∧ b t x ∈ Icc (0:ℝ) 1
  first : Evolves Ka (fun t x => logistic γ t (c₀ x)) (fun t x => 1-a t x) 0
  second : Evolves Kb (fun t x => logistic γ t (c₀ x)) (fun t x => 1-b t x)
    (fun t x => 1-a t x)

/-- Logistic growth never lowers the positive seed on the core. -/
theorem seed_le {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hγ : 0 < γ) (ht : 0 ≤ t) :
    x ≤ logistic γ t x := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hγ.le) ht)
  rw [logistic,le_div_iff₀ (denom_pos hx γ t)]
  exact mul_le_of_le_one_right hx.1 (by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hx.2) he])

theorem squared_bound [IsProbabilityMeasure μ] {u : Ω → ℝ}
    (hu : Measurable u) {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, |u x - 1| ≤ r) :
    (∫ x, (u x - 1)^2 ∂μ) ≤ r^2 := by
  have h (x : Ω) : (u x - 1)^2 ≤ r^2 := (sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact hb x))
  have hi : Integrable (fun x => (u x - 1)^2) μ := by
    refine (integrable_const (μ := μ) (r^2)).mono'
      ((hu.sub measurable_const).pow_const _).aestronglyMeasurable (ae_of_all μ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h x
  simpa using integral_mono hi (integrable_const (r^2)) h

/-- Exponential recovery of both mobile fields for every box-valued cycle.
The exponent depends only on the uniform heat minorization and the core.
The conclusions hold at each observation time, including nonintegral times. -/
theorem cycle_recovery [IsProbabilityMeasure μ] {Ka Kb : HeatStep μ k m}
    {c₀ : Ω → ℝ} {a b : ℝ → Ω → ℝ} (h : Cycle Ka Kb γ c₀ a b)
    (hγ : 0 < γ) (hm : 0 < m) {G : Set Ω} (hG : MeasurableSet G)
    {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (hvol : g ≤ μ.real G)
    (hcore : ∀ x ∈ G, q ≤ c₀ x) :
    ∀ t ≥ (1:ℝ),
      let r := Real.exp (-(q*m*g/2)*(t-1))
      (∀ x, |a t x - 1| ≤ r ∧ |b t x - 1| ≤ 2*r) ∧
      (∫ x, (a t x - 1)^2 ∂μ) ≤ r^2 ∧
      (∫ x, (b t x - 1)^2 ∂μ) ≤ (2*r)^2 := by
  have hb : ∀ t ≥ 0, ∀ x, 1-a t x ≤ 1 ∧ 1-b t x ≤ 1 := by
    intro t ht x
    obtain ⟨hx,hy⟩ := h.box t ht x
    exact ⟨by linarith [hx.1],by linarith [hy.1]⟩
  have hu := mobile_bound Ka Kb hG hq hm (hg.trans_le hvol) h.first h.second
    (fun t _ x => logistic_bounds (h.initialBox x) γ t)
    (fun _ ht x hx => (hcore x hx).trans (seed_le (h.initialBox x) hγ ht)) hb
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  let r := Real.exp (-(q*m*g/2)*(t-1))
  have he : Real.exp (-(q*m*μ.real G/2)*(t-1)) ≤ r :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol
        (by positivity : 0 ≤ q*m)) (by norm_num))) (by linarith))
  have hp (x : Ω) : |a t x - 1| ≤ r ∧ |b t x - 1| ≤ 2*r := by
    obtain ⟨hx,hy⟩ := h.box t ht0 x
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact ⟨(hu t ht0 x).1.trans he,(hu t ht0 x).2.trans
      (mul_le_mul_of_nonneg_left he (by norm_num))⟩
  exact ⟨hp, squared_bound (h.measurableA t ht0) (Real.exp_pos _).le (fun x => (hp x).1),
    squared_bound (h.measurableB t ht0) (by positivity) (fun x => (hp x).2)⟩

end
end SpatialMemory.Catalyst
