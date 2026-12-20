module

public import R4.CosPoly
public import R4.Compare

@[expose] public section
namespace SpatialMemory.R4
open Real Set MeasureTheory
noncomputable section

open Filter Topology

private theorem continuous_slice {T t : ℝ} {f : Field} (hf : Cont T f) (ht : t ∈ Icc 0 T) :
    ContinuousOn (f t) (Icc 0 1) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)

private theorem slice_integral_bound {T t δ : ℝ} {f g : Field} (hf : Cont T f) (hg : Cont T g)
    (ht : t ∈ Icc 0 T) (h : ∀ x ∈ Icc (0:ℝ) 1, |f t x - g t x| ≤ δ) :
    |(∫ x in (0:ℝ)..1, f t x) - (∫ x in (0:ℝ)..1, g t x)| ≤ δ := by
  have hi {v : Field} (hv : Cont T v) : IntervalIntegrable (v t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuous_slice hv ht
  rw [← intervalIntegral.integral_sub (hi hf) (hi hg),← Real.norm_eq_abs]
  have h1 : ∀ x ∈ uIoc (0:ℝ) 1, ‖f t x - g t x‖ ≤ δ := by
    rw [uIoc_of_le zero_le_one]
    intro x hx
    rw [Real.norm_eq_abs]
    exact h x (Ioc_subset_Icc_self hx)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h1

private theorem moment_of_limit {T : ℝ} {v g : ℕ → Field} {u f : Field}
    (hu : TendstoUniformlyOn (fun n => Function.uncurry (v n)) (Function.uncurry u) atTop (slab T))
    (hv : ∀ n, Cont T (v n)) (hf : Cont T f)
    (hg : ∀ n, CosForce (g n)) (hm : ∀ n, Moment T (v n) (g n))
    (h : ∀ n, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |g n t x - f t x| ≤ 1/((n:ℝ)+1)) :
    Moment T u f := by
  intro t ht
  have h1 : TendstoUniformlyOn (fun n => v n t) (u t) atTop (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn x hx
    exact hn (t,x) ⟨ht,hx⟩
  have h2 : TendstoUniformlyOn (fun n r => ∫ x in (0:ℝ)..1, g n r x)
      (fun r => ∫ x in (0:ℝ)..1, f r x) atTop (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn r hr
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (slice_integral_bound (hg n).continuous.continuousOn hf
      ⟨hr.1,hr.2.trans ht.2⟩ (h n r ⟨hr.1,hr.2.trans ht.2⟩)) hn
  have l1 := h1.tendsto_intervalIntegral_of_continuousOn (μ := volume) (Eventually.of_forall
    (fun n => by rw [uIcc_of_le zero_le_one]; exact continuous_slice (hv n) ht))
  have l2 := h2.tendsto_intervalIntegral_of_continuousOn (μ := volume) (Eventually.of_forall
    (fun n => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hg n).continuous 0 1).continuousOn))
  exact tendsto_nhds_unique (l1.congr' (Eventually.of_forall fun n => hm n t ht)) l2

theorem mild_exists {T : ℝ} (hT : 0 < T) {f : Field} (hf : Cont T f) :
    ∃ v, Mild T v f ∧ Moment T v f := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have he : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  choose g hg h using fun n => cos_dense hf (hd n)
  choose v hv hm using fun n => (hg n).solve T
  have hc : UniformCauchySeqOn (fun n => Function.uncurry (v n)) atTop (slab T) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually
      (gt_mem_nhds (show 0 < ε/(2*T) by positivity)))
    refine ⟨N,?_⟩
    intro m hm n hn p hp
    have hmn (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
        |g m t x - g n t x| ≤ d m + d n := by
      refine (abs_sub_le _ (f t x) _).trans (add_le_add (h m _ ht _ hx) ?_)
      exact (abs_sub_comm _ _).trans_le (h n _ ht _ hx)
    rw [Real.dist_eq]
    have h0 := add_nonneg (hd m).le (hd n).le
    apply lt_of_le_of_lt ((hv m).stability (hv n) h0 hmn p.1 hp.1 p.2 hp.2)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp.1.2 h0)
    have hm' := (lt_div_iff₀ (by positivity : 0 < 2*T)).mp (hN _ hm)
    have hn' := (lt_div_iff₀ (by positivity : 0 < 2*T)).mp (hN _ hn)
    linarith
  let u := fun t x => limUnder atTop (fun n => v n t x)
  have hu : TendstoUniformlyOn (fun n => Function.uncurry (v n))
      (Function.uncurry u) atTop (slab T) := by
    apply hc.tendstoUniformlyOn_of_tendsto
    intro p hp
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hp))
  have hcont : Cont T u := hu.continuousOn
    (Eventually.of_forall fun n => (hv n).cont).frequently
  refine ⟨u,⟨hcont,hf,?_⟩,moment_of_limit hu (fun n => (hv n).cont) hf hg hm h⟩
  intro δ hδ
  obtain ⟨n,h1,h2⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu δ hδ).and
    (he.eventually (gt_mem_nhds hδ))).exists
  refine ⟨v n,g n,hv n,?_⟩
  intro t ht x hx
  have h3 := h1 (t,x) ⟨ht,hx⟩
  rw [dist_comm,Real.dist_eq] at h3
  exact ⟨h3.le,(h n t ht x hx).trans h2.le⟩

end
end SpatialMemory.R4
