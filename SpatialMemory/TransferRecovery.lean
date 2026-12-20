module

public import SpatialMemory.TransferCut

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset MeasureTheory Set Filter Topology

noncomputable section

variable {V E Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]
  (G : Network V E) (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem bounded_err (s : Ω → V → ℝ) (hs : ∀ x i, s x i ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (fun x => s x i)) :
    Integrable (fun x => ∑ i, (1-s x i)^2) μ ∧ err μ s ≤ Fintype.card V := by
  have hz (x : Ω) (i : V) : (1-s x i)^2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (hs x i).2) (sub_le_self _ (hs x i).1)
  have hi : Integrable (fun x => ∑ i, (1-s x i)^2) μ := by
    refine integrable_finsetSum _ fun i _ => Integrable.of_bound
      ((measurable_const.sub (hm i)).pow_const 2).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hz x i
  refine ⟨hi, (integral_mono hi (integrable_const (Fintype.card V:ℝ)) (fun x => ?_)).trans ?_⟩
  · simpa using sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ => hz x i)
  · simp

private theorem mean_small (s : Ω → V → ℝ) (hs : ∀ x i, s x i ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (fun x => s x i)) {ε : ℝ} (he : 0 < ε)
    (herr : Real.sqrt (err μ s) < ε) (i : V) :
    1 - avg μ s i < ε := by
  have hi := (bounded_err μ s hs hm).1
  have hs' : Integrable (fun x => s x i) μ := by
    refine Integrable.of_bound (hm i).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hs x i).1]; exact (hs x i).2
  have hl : Integrable (fun x => 2 * ε * (1 - s x i)) μ :=
    ((integrable_const _).sub hs').const_mul _
  have hu : Integrable (fun x => ε^2 + ∑ j, (1-s x j)^2) μ := (integrable_const _).add hi
  have hp := integral_mono hl hu (fun x => by
    dsimp only
    have hz := Finset.single_le_sum (s := (Finset.univ : Finset V))
      (f := fun j => (1-s x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg (ε - (1 - s x i))])
  rw [integral_const_mul,integral_sub (integrable_const _) hs',
    integral_add (integrable_const _) hi] at hp
  simp only [integral_const,probReal_univ,one_smul] at hp
  have hsmall : err μ s < ε^2 := (Real.sqrt_lt' he).mp herr
  unfold err at hsmall
  unfold avg
  apply lt_of_mul_lt_mul_left _ he.le
  linarith

/-- Theorem 5.3 for solution families in the weak mass and energy formulation.
No common lower bound on any particular edge is required. -/
theorem recovery_iff_cuts [Nonempty E] (hnv : 1 < Fintype.card V)
    {p : E → ℕ} {w : F → ℝ → Ω → E → ℝ} {s : F → ℝ → Ω → V → ℝ}
    {D : F → ℝ → ℝ} {q : ℕ} {α W A : ℝ}
    (ha : 0 < α) (hw : 0 ≤ W)
    (hq : 0 < q) (hp : ∀ e, 0 < p e ∧ p e ≤ q)
    (hc : ∀ e, α ≤ (p e:ℝ) * ((p e:ℝ)+1) / ((q:ℝ)+1)^2)
    (flow : ∀ f, G.Flow μ p (w f) (s f) (D f) q A W)
    (law : ∀ f, G.MassLaw μ p (w f) (s f))
    (hempty : ∀ f, ∃ j, w j 0 = w f 0 ∧ ∀ i, i ≠ G.ground → ∀ x, s j 0 x i = 0)
    (growth : ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 < M ∧ ∀ f t, 0 < t → t < T →
      ∀ x e, w f t x e ≤ M * w f 0 x e)
    (hme : ∀ f t, 0 < t → ∀ e, Measurable (fun x => w f t x e)) :
    Recovery μ s ↔ ∃ χ : ℝ, 0 < χ ∧ ∀ f, G.Cuts (avg μ (w f 0)) χ := by
  constructor
  · exact G.necessary μ hq (fun e => (hp e).2) law hempty growth
      (fun f t ht x e => ((flow f).initial x e).trans ((flow f).growth t ht x e))
      (fun f t ht => (flow f).range t ht.le) (fun f => (flow f).weights)
      (fun f t ht => (flow f).measurable t ht.le) hme
  rintro ⟨χ,hχ,hcut⟩ ε he
  let N := (Fintype.card E : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)^2
  have hN : 0 < N := by
    have : 0 < Fintype.card V - 1 := by omega
    unfold N
    positivity
  let g := χ / N
  have hg : 0 < g := div_pos hχ hN
  let C := rateConst A W α g
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2/(α*g)) (le_max_right _ _)
  have ht : Tendsto (fun t : ℝ => Real.exp (-t / C) * Real.sqrt (Fintype.card V))
      atTop (𝓝 0) := by
    have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const hC)
    simpa [Function.comp_def,neg_div] using h₁.mul_const (Real.sqrt (Fintype.card V))
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((ht.eventually (gt_mem_nhds he)).and (eventually_gt_atTop 0))
  refine ⟨T,(hT T le_rfl).2, ?_⟩
  intro f t h i
  have h₀ := (hT t h).2.le
  have hG : ∀ z : V → ℝ, z G.ground = 0 → g * ∑ i, z i ^ 2 ≤ G.form (avg μ (w f 0)) z := by
    intro z hz
    unfold g
    rw [div_mul_eq_mul_div,div_le_iff₀ hN,mul_comm _ N]
    exact G.cut_gap (hcut f) hχ (fun e => integral_nonneg fun x => (flow f).initial x e) z hz
  apply mean_small μ _ ((flow f).range t h₀) ((flow f).measurable t h₀) he _ i
  have hi := (bounded_err μ _ ((flow f).range 0 le_rfl) ((flow f).measurable 0 le_rfl)).2
  exact lt_of_le_of_lt ((G.rms μ (flow f) ha hw hg hq hp hc hG h₀).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.exp_pos _).le)) (hT t h).1

end
end SpatialMemory.Transfer.Network

