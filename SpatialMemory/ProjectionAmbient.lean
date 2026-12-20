module

public import SpatialMemory.ProjectionLayout

@[expose] public section
open Filter Topology MeasureTheory
noncomputable section
namespace SpatialMemory.Projection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The exchange envelope over *all* positive-volume measurable patches.
The cut operator is restriction of the projected field along the reactive
direction. Its products on the Poisson tower are identified with actual
patch integrals. The form, Poisson solvability and evolution hypotheses
are the classical Neumann input. -/
theorem ambient_limit [Nonempty X]
    (hc : ∀ x : X, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x : X, ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {D : Form H Y (Layout μ)} {β : ℝ} (E : Evolution D β)
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (inc : H →ₗᵢ[ℝ] A) (f : A) (flow : ℝ → Layout μ → A)
    (spectral : ∀ t ≥ 0, ∀ i, ∀ d : ℝ,
      (∀ y, inner ℝ (E.phi i) y = 0 → d * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2) →
      let v := Real.exp (-(t * E.rate i)) * inner ℝ f (inc (E.phi i))
      inner ℝ (inc (E.phi i)) (flow t i) = v ∧
        ‖flow t i - v • inc (E.phi i)‖ ≤ ‖f‖ * Real.exp (-(t * d)))
    (g : ℕ → H) (ψ : ℕ → C(X,ℝ)) {j : ℕ} (J : 0 < j)
    (zero : ∀ k, inner ℝ D.w (g k) = 0)
    (start : ∀ x, D.a (g 1) x = inner ℝ f (inc x))
    (poisson : ∀ k x, 0 < k → D.a (g (k+1)) x = inner ℝ (g k) x)
    (volume : ∀ i, ‖D.R i D.w‖ ^ 2 = μ.real i.val)
    (average : ∀ i k, 0 < k →
      inner ℝ (D.R i (g k)) (D.R i D.w) = ∫ x in i.val, ψ k x ∂μ)
    (square : ∀ i k, 0 < k →
      ‖D.R i (g k)‖ ^ 2 = ∫ x in i.val, (ψ k x)^2 ∂μ)
    (early : ∀ k, 0 < k → k < j → ψ k = 0) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i : Layout μ, ‖flow t i‖) atTop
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
    poisson := poisson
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
  refine (E.traces T).envelope E.pos J (fun t i => ‖flow t i‖)
    ‖f‖ D.ν ?_ D.gap ?_ ?_ P ?_ ?_ ?_
  · intro i
    simpa [Evolution.traces, T, E.unit, start] using abs_real_inner_le_norm f (inc (E.phi i))
  · intro t ht i
    have l := (spectral t ht i D.ν (E.next_gap i)).1
    have a := abs_real_inner_le_norm (inc (E.phi i)) (flow t i)
    rw [l, abs_mul, abs_of_pos (Real.exp_pos _), inc.norm_map, E.unit, one_mul, mul_comm] at a
    simpa [Evolution.traces, T, start] using a
  · intro t ht i
    have l := (spectral t ht i D.ν (E.next_gap i)).2
    have z := norm_le_norm_sub_add (flow t i)
      ((Real.exp (-(t * E.rate i)) * inner ℝ f (inc (E.phi i))) • inc (E.phi i))
    apply z.trans
    rw [add_comm, norm_smul, inc.norm_map, E.unit, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm]
    simp only [Evolution.traces, T, ↓reduceIte, start]
    exact add_le_add le_rfl l
  · simpa only [Evolution.traces, volume] using h1
  · simpa only [Evolution.traces, volume] using h2
  · have W := h3.abs
    rw [hmax] at W
    simpa only [Evolution.traces, T, volume, average _ j J] using W

end SpatialMemory.Projection

