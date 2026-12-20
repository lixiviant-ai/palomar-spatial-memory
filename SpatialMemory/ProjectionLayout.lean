module

public import SpatialMemory.ProjectionModel

@[expose] public section
open Filter Topology MeasureTheory
noncomputable section
namespace SpatialMemory.Projection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Positive-volume measurable static catalyst layouts. -/
abbrev Layout (μ : Measure X) := {s : Set X // MeasurableSet s ∧ 0 < μ.real s}

theorem patches (x : X) (hc : Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {j : ℕ} {β : ℝ} (J : 0 < j) (B : 0 < β) (f : C(X,ℝ)) :
    ∃ P : ℝ → Layout μ,
      Tendsto (fun t => t * (β * μ.real (P t).val)) atTop (𝓝 (j : ℝ)) ∧
      Tendsto (fun t => μ.real (P t).val) atTop (𝓝 0) ∧
      Tendsto (fun t => (∫ y in (P t).val, f y ∂μ) / μ.real (P t).val) atTop (𝓝 (f x)) := by
  let H := fun t : ℝ => (j : ℝ) / β / t
  have limH : Tendsto H atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  let V := fun r : ℝ => μ.real (Metric.ball x r)
  have V0 : V 0 = 0 := by simp [V]
  have aux (t : ℝ) : ∃ r : ℝ, 0 < V r ∧ (0 < t → H t ≤ V 1 → V r = H t) := by
    by_cases h : 0 < t ∧ H t ≤ V 1
    · have h0 : 0 < H t := by have ht := h.1; unfold H; positivity
      obtain ⟨r, _, hr⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show H t ∈ Set.Icc (V 0) (V 1) from ⟨by rw [V0]; exact h0.le, h.2⟩)
      exact ⟨r, by change V r = H t at hr; rwa [hr], fun _ _ => hr⟩
    · exact ⟨1, hp 1 one_pos, fun ht hv => False.elim (h ⟨ht,hv⟩)⟩
  choose r hr eq using aux
  let P := fun t => (⟨Metric.ball x (r t), measurableSet_ball, hr t⟩ : Layout μ)
  have EV : (fun t => μ.real (P t).val) =ᶠ[atTop] H := by
    filter_upwards [eventually_gt_atTop (0:ℝ), limH.eventually (gt_mem_nhds (hp 1 one_pos))]
      with t ht hv using eq t ht hv.le
  have L := limH.congr' EV.symm
  refine ⟨P, ?_, L, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [EV, eventually_gt_atTop (0:ℝ)] with t h ht
    rw [h]
    unfold H
    field_simp
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) (ε/2)
    (half_pos he)
  filter_upwards [L.eventually (gt_mem_nhds (hp δ hd))] with t ht
  have rd : r t < δ := by
    by_contra! bad
    exact ht.not_ge (measureReal_mono (Metric.ball_subset_ball bad))
  have Hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have est := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := (P t).val)
    (f := fun y => f y - f x) (C := ε/2) (measure_lt_top _ _) (by
      intro y hy
      rw [← dist_eq_norm]
      exact (hδ ((Metric.mem_ball.mp hy).trans rd)).le)
  rw [integral_sub Hf.integrableOn (integrable_const _), setIntegral_const,
    smul_eq_mul] at est
  rw [Real.dist_eq, div_sub' (P t).property.2.ne', abs_div,
    abs_of_pos (P t).property.2, div_lt_iff₀ (P t).property.2]
  rw [Real.norm_eq_abs] at est
  exact est.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (P t).property.2)


variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The exchange envelope over *all* positive-volume measurable patches.
The cut operator is restriction of the projected field along the reactive
direction. Its products on the Poisson tower are identified with actual
patch integrals. The form, Poisson solvability and evolution hypotheses
are the classical Neumann input. -/
theorem layout_limit [Nonempty X]
    (hc : ∀ x : X, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x : X, ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {D : Form H Y (Layout μ)} {β : ℝ} (E : Evolution D β)
    (g : ℕ → H) (ψ : ℕ → C(X,ℝ)) {j : ℕ} (J : 0 < j)
    (zero : ∀ k, inner ℝ D.w (g k) = 0)
    (poisson : ∀ k x, D.a (g (k+1)) x = inner ℝ (g k) x)
    (volume : ∀ i, ‖D.R i D.w‖ ^ 2 = μ.real i.val)
    (average : ∀ i k, 0 < k →
      inner ℝ (D.R i (g k)) (D.R i D.w) = ∫ x in i.val, ψ k x ∂μ)
    (square : ∀ i k, 0 < k →
      ‖D.R i (g k)‖ ^ 2 = ∫ x in i.val, (ψ k x)^2 ∂μ)
    (early : ∀ k, 0 < k → k < j → ψ k = 0) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i : Layout μ, ‖E.flow t i (g 0)‖) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * ‖ψ j‖)) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (ψ j).continuous.norm.continuousOn
  have hmax : |ψ j x| = ‖ψ j‖ := by
    rw [← Real.norm_eq_abs, ContinuousMap.norm_eq_iSup_norm]
    apply le_antisymm
    · rw [← ContinuousMap.norm_eq_iSup_norm]
      exact (ψ j).norm_coe_le_norm x
    · exact ciSup_le fun y => hx (Set.mem_univ y)
  obtain ⟨P, h1, h2, h3⟩ := patches x (hc x) (hp x) J E.pos (ψ j)
  have : Nonempty (Layout μ) := ⟨P 0⟩
  let T : Tower D j ‖ψ j‖ := {
    g := g
    zero := zero
    poisson := fun k x _ => poisson k x
    early := by
      intro i k hk kl
      have h := square i k hk
      simp [early k hk kl] at h
      exact h
    bound := by
      intro i
      have h : ‖D.R i (g j)‖ ^ 2 ≤ (‖ψ j‖ * ‖D.R i D.w‖) ^ 2 := by
        rw [square i j J, mul_pow, volume]
        have z := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := i.val)
          (f := fun x => (ψ j x)^2) (C := ‖ψ j‖ ^ 2) (measure_lt_top _ _) (by
            intro y _
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) ((ψ j).norm_coe_le_norm y) 2)
        exact (le_abs_self _).trans z
      exact le_of_sq_le_sq h (by positivity)
    nonneg := norm_nonneg _
    degree := J }
  apply E.exact_limit T (poisson 0) P
  · simpa only [volume] using h1
  · simpa only [volume] using h2
  · have W := h3.abs
    rw [hmax] at W
    simpa only [T, volume, average _ j J] using W

end SpatialMemory.Projection

