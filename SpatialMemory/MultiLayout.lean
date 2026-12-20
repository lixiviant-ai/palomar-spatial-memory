module

public import SpatialMemory.MultiExpansion
public import SpatialMemory.ProjectionLayout

@[expose] public section
open Filter Topology Real Set MeasureTheory
noncomputable section
namespace SpatialMemory.Strength.Multi.Layouts

open SpatialMemory.Projection

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup Y]

/-- The time parameter is noncompact. The zero profile, which occurs
for vanishing impulse, still has a positive maximizing time. -/
theorem optimizer (H : ℝ → X → Y)
    (cont : Continuous (fun p : ℝ × X => H p.1 p.2))
    (zero : ∀ x, H 0 x = 0)
    (tail : ∀ ε > 0, ∀ᶠ s in atTop, ∀ x, ‖H s x‖ ≤ ε) :
    ∃ τ > 0, ∃ x₀, ∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖ := by
  by_cases h : ∃ s > 0, ∃ x, 0 < ‖H s x‖
  · obtain ⟨t,ht,y,hy⟩ := h
    obtain ⟨b,hb⟩ := eventually_atTop.mp (tail _ hy)
    let K := Icc (0:ℝ) (max b t) ×ˢ (univ : Set X)
    have mem : (t,y) ∈ K := ⟨⟨ht.le,le_max_right _ _⟩,mem_univ _⟩
    obtain ⟨⟨τ,x₀⟩,hτ,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (show K.Nonempty from ⟨_,mem⟩) cont.norm.continuousOn
    have mx : ‖H t y‖ ≤ ‖H τ x₀‖ := hm mem
    have pos : 0 < τ := by
      apply lt_of_le_of_ne hτ.1.1
      intro eq
      change 0 = τ at eq
      rw [← eq,zero,norm_zero] at mx
      exact hy.not_ge mx
    refine ⟨τ,pos,x₀,fun s hs x => ?_⟩
    by_cases Hs : s ≤ max b t
    · exact hm (show (s,x) ∈ K from ⟨⟨hs.le,Hs⟩,mem_univ _⟩)
    exact (hb s ((le_max_left b t).trans (le_of_not_ge Hs)) x).trans mx
  push Not at h
  exact ⟨1,one_pos,Classical.choice inferInstance,fun s hs x => (h s hs x).trans (norm_nonneg _)⟩


variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [CompactSpace X] [Nonempty X] in
/-- A family of genuine measurable balls gives exact rescaled
mass τ and essential localization for every continuous observable.
ν is the normalized patch measure. Only support is used here. -/
theorem path (ν : Layout μ → Measure X)
    (support : ∀ E, ∀ᵐ x ∂ν E, x ∈ E.val)
    (x₀ : X) (τ : ℝ) (ht : 0 < τ)
    (hc : Continuous (fun r : ℝ => μ.real (Metric.ball x₀ r)))
    (hp : ∀ r > 0, 0 < μ.real (Metric.ball x₀ r)) :
    ∃ P : ℝ → Layout μ, (∀ᶠ t in atTop, t*μ.real (P t).val = τ) ∧
      ∀ f : X → Y, ContinuousAt f x₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ᵐ x ∂ν (P t), ‖f x-f x₀‖ ≤ ε := by
  let V := fun r : ℝ => μ.real (Metric.ball x₀ r)
  have v0 : V 0 = 0 := by simp [V]
  have aux (t : ℝ) : ∃ r, 0 < V r ∧ (0 < t → τ/t ≤ V 1 → V r = τ/t) := by
    by_cases h : 0 < t ∧ τ/t ≤ V 1
    · have pos := div_pos ht h.1
      obtain ⟨r,_,hr⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show τ/t ∈ Icc (V 0) (V 1) from ⟨by rw [v0]; exact pos.le,h.2⟩)
      exact ⟨r,by change V r = τ/t at hr; rwa [hr],fun _ _ => hr⟩
    exact ⟨1,hp 1 one_pos,fun a b => False.elim (h ⟨a,b⟩)⟩
  choose r hr eq using aux
  let P := fun t => (⟨Metric.ball x₀ (r t),measurableSet_ball,hr t⟩ : Layout μ)
  have lim : Tendsto (fun t : ℝ => τ/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ev : ∀ᶠ t in atTop, V (r t) = τ/t := by
    filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (gt_mem_nhds (hp 1 one_pos))]
      with t ht' h using eq t ht' h.le
  refine ⟨P,?_,?_⟩
  · filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with t he ht'
    change t*V (r t) = τ
    rw [he]
    field_simp
  intro f hf ε he
  obtain ⟨δ,hd,hf'⟩ := Metric.continuousAt_iff.mp hf ε he
  filter_upwards [ev,lim.eventually (gt_mem_nhds (hp δ hd))] with t hv hδ
  have rd : r t < δ := by
    by_contra! bad
    rw [← hv] at hδ
    exact hδ.not_ge (measureReal_mono (Metric.ball_subset_ball bad))
  filter_upwards [support (P t)] with x hx
  rw [← dist_eq_norm]
  exact (hf' ((Metric.mem_ball.mp hx).trans rd)).le


/-- Common geometric input for the spectral and impulse limits. The
sequential condition at infinity only has to be checked for convergent
spatial points. -/
theorem realize (ν : Layout μ → Measure X)
    (support : ∀ E, ∀ᵐ x ∂ν E, x ∈ E.val)
    (hc : ∀ x, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x r, 0 < r → 0 < μ.real (Metric.ball x r))
    (H : ℝ → X → Y)
    (cont : Continuous (fun p : ℝ × X => H p.1 p.2))
    (zero : ∀ x, H 0 x = 0)
    (decay : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ x : ℕ → X, ∀ z : X,
      Tendsto x atTop (𝓝 z) → Tendsto (fun n => ‖H (s n) (x n)‖) atTop (𝓝 0)) :
    ∃ τ > 0, ∃ x₀, ∃ P : ℝ → Layout μ,
      (∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖) ∧
      (∀ᶠ t in atTop, t*μ.real (P t).val = τ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᵐ x ∂ν (P t), ‖H τ x-H τ x₀‖ ≤ ε) := by
  have tail : ∀ ε > 0, ∀ᶠ s in atTop, ∀ x, ‖H s x‖ ≤ ε := by
    intro ε he
    rw [eventually_atTop]
    by_contra! bad
    choose s hs x hx using fun n : ℕ => bad (n:ℝ)
    obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_univ.tendsto_subseq
      (show ∀ n, x n ∈ univ from fun _ => mem_univ _)
    have lim := decay (s ∘ φ)
      ((tendsto_atTop_mono hs tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
      (x ∘ φ) z hz
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
    exact (hx (φ n)).not_ge hn.le
  obtain ⟨τ,ht,x₀,best⟩ := optimizer H cont zero tail
  obtain ⟨P,mass,localize⟩ := path (Y := Y) ν support x₀ τ ht (hc _) (hp _)
  have hh : Continuous (H τ) := cont.comp (continuous_const.prodMk continuous_id)
  exact ⟨τ,ht,x₀,P,best,mass,localize _ hh.continuousAt⟩

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem linearDecay {ι : Type} [Fintype ι] (β : ι → ℝ) (j : ℕ) (ψ : X → ι → ℝ)
    (hb : ∀ i, 0 < β i) (hψ : ∀ i, Continuous (fun x => ψ x i))
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) (x : ℕ → X) (z : X)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => ‖profile β j ψ (s n) (x n)‖) atTop (𝓝 0) := by
  have L : Tendsto (fun n => len (fun k => peak (j+1) (s n*β k)*ψ (x n) k))
      atTop (𝓝 (len (fun _ : ι => 0))) := by
    apply lenLimit
    intro k
    simpa only [zero_mul] using!
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j+1)).comp
        (hs.atTop_mul_const (hb k))).mul ((hψ k).continuousAt.tendsto.comp hx)
  simpa [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,profile,len,mul_pow] using L


omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem impulseDecay [NormedSpace ℝ Y] (P : ℝ → Y →L[ℝ] Y) (J : X → Y)
    (hJ : Continuous J) (d C : ℝ) (hd : 0 < d)
    (bound : ∀ s ≥ 0, ‖P s‖ ≤ C*Real.exp (-(s*d)))
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) (x : ℕ → X) (z : X)
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => ‖Response.profile P J (s n) (x n)‖) atTop (𝓝 0) := by
  have L := (Response.vanish _ hs hd C).mul (hJ.continuousAt.tendsto.comp hx).norm
  rw [zero_mul] at L
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ L
  filter_upwards [hs.eventually (eventually_ge_atTop (0:ℝ))] with n hn
  rw [Response.profile,norm_smul,Real.norm_of_nonneg hn,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  exact ((P _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (bound _ hn) (norm_nonneg _))


/-- Optimizer and realizing patches for every finite collection of
positive reaction rates, including repeated eigenvalues. -/
theorem linearGeometry {ι : Type} [Fintype ι] (β : ι → ℝ) (j : ℕ) (ψ : X → ι → ℝ)
    (hb : ∀ i, 0 < β i) (hψ : ∀ i, Continuous (fun x => ψ x i))
    (ν : Layout μ → Measure X) (support : ∀ E, ∀ᵐ x ∂ν E, x ∈ E.val)
    (hc : ∀ x, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x r, 0 < r → 0 < μ.real (Metric.ball x r)) :
    let H := profile β j ψ
    ∃ τ > 0, ∃ x₀, ∃ P : ℝ → Layout μ,
      (∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖) ∧
      (∀ᶠ t in atTop, t*μ.real (P t).val = τ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᵐ x ∂ν (P t), ‖H τ x-H τ x₀‖ ≤ ε) := by
  refine realize ν support hc hp (profile β j ψ) ?_ ?_ (linearDecay β j ψ hb hψ)
  · unfold profile
    apply (show Continuous (fun a : ι → ℝ => WithLp.toLp 2 a) by fun_prop).comp
    apply continuous_pi
    intro i
    exact (show Continuous (fun p : ℝ × X => peak (j+1) (p.1*β i)) by
      unfold peak; fun_prop).mul ((hψ i).comp continuous_snd)
  intro x
  ext i
  simp [profile,peak]

/-- Optimizer and realizing patches for the nonlinear response,
including the identically zero impulse. -/
theorem impulseGeometry [NormedSpace ℝ Y] (S : ℝ → Y →L[ℝ] Y) (J : X → Y)
    (hS : Continuous S) (hJ : Continuous J) (d C : ℝ) (hd : 0 < d)
    (bound : ∀ s ≥ 0, ‖S s‖ ≤ C*Real.exp (-(s*d)))
    (ν : Layout μ → Measure X) (support : ∀ E, ∀ᵐ x ∂ν E, x ∈ E.val)
    (hc : ∀ x, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x r, 0 < r → 0 < μ.real (Metric.ball x r)) :
    let H := Response.profile S J
    ∃ τ > 0, ∃ x₀, ∃ P : ℝ → Layout μ,
      (∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖) ∧
      (∀ᶠ t in atTop, t*μ.real (P t).val = τ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᵐ x ∂ν (P t), ‖H τ x-H τ x₀‖ ≤ ε) := by
  refine realize ν support hc hp (Response.profile S J) ?_ ?_
    (impulseDecay S J hJ d C hd bound)
  · unfold Response.profile
    fun_prop
  intro x
  simp [Response.profile]

end SpatialMemory.Strength.Multi.Layouts
end
