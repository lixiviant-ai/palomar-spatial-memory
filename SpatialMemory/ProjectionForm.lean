module

public import SpatialMemory.ProjectionTraces

@[expose] public section
open Filter Topology
noncomputable section
namespace SpatialMemory.Projection

/-- A Neumann form domain, with the conserved mode removed. The inner
product is the ambient L² product (the domain need not be complete).
The restriction R is the component along the reactive direction, cut off
to the chosen measurable patch. -/
structure Form (H Y I : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  w : H
  unit : ‖w‖ = 1
  a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  kernel : ∀ x, a w x = 0
  symm : ∀ x y, a x y = a y x
  ν : ℝ
  gap : 0 < ν
  poincare : ∀ x, inner ℝ w x = 0 → ν * ‖x‖ ^ 2 ≤ a x x
  compact : TotallyBounded {x : H | inner ℝ w x = 0 ∧ a x x ≤ 1}
  R : I → H →ₗ[ℝ] Y
  contract : ∀ i x, ‖R i x‖ ≤ ‖x‖
  vol : ∀ i, 0 < ‖R i w‖ ^ 2
  abscont : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ i, ‖R i w‖ ^ 2 < δ → ‖R i x‖ ≤ ε

variable {H Y I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Standard lowest-eigenpair data and the spectral theorem on its
orthogonal complement. No volume asymptotic or projection estimate
is assumed. -/
structure Evolution (D : Form H Y I) (β : ℝ) where
  pos : 0 < β
  phi : I → H
  unit : ∀ i, ‖phi i‖ = 1
  sign : ∀ i, 0 ≤ inner ℝ D.w (phi i)
  rate : I → ℝ
  eig : ∀ i x, D.a x (phi i) + β * inner ℝ (D.R i x) (D.R i (phi i)) =
    rate i * inner ℝ x (phi i)
  rayleigh : ∀ i x, rate i * ‖x‖ ^ 2 ≤ D.a x x + β * ‖D.R i x‖ ^ 2
  flow : ℝ → I → H → H
  spectral : ∀ t ≥ 0, ∀ i x, ∀ d : ℝ,
    (∀ y, inner ℝ (phi i) y = 0 → d * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2) →
    let v := Real.exp (-(t * rate i)) * inner ℝ x (phi i)
    inner ℝ (phi i) (flow t i x) = v ∧
      ‖flow t i x - v • phi i‖ ≤ ‖x‖ * Real.exp (-(t * d))

variable {D : Form H Y I} {β : ℝ}

namespace Form
theorem uniform (D : Form H Y I) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ i, ‖D.R i D.w‖ ^ 2 < δ →
      ∀ x, inner ℝ D.w x = 0 → D.a x x ≤ 1 → ‖D.R i x‖ ≤ ε := by
  obtain ⟨s, hs, hc⟩ := Metric.totallyBounded_iff.mp D.compact (ε/2) (half_pos he)
  choose δ hd Hδ using fun x => D.abscont x (ε/2) (half_pos he)
  have hfin : ∃ d > 0, ∀ x ∈ s, d ≤ δ x := by
    clear hc
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨d, hp, h⟩ := ih
      refine ⟨min d (δ a), lt_min hp (hd a), fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h x hx)
  obtain ⟨d, hp, h⟩ := hfin
  refine ⟨d, hp, fun i hi x hx ha => ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hc (show x ∈ {z | inner ℝ D.w z = 0 ∧ D.a z z ≤ 1}
    from ⟨hx, ha⟩))
  obtain ⟨ys, hb⟩ := Set.mem_iUnion.mp hy
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have A := (D.contract i (x-y)).trans hb.le
  rw [map_sub] at A
  linarith [norm_le_norm_sub_add (D.R i x) (D.R i y), Hδ y i (hi.trans_le (h y ys))]

end Form
namespace Evolution
variable (E : Evolution D β)

def c (i : I) := inner ℝ D.w (E.phi i)
def v (i : I) := E.phi i - E.c i • D.w

theorem orth (i : I) : inner ℝ D.w (E.v i) = 0 := by
  rw [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, D.unit, c]
  ring

theorem energy (i : I) : D.a (E.v i) (E.v i) + β * ‖D.R i (E.phi i)‖ ^ 2 = E.rate i := by
  have h := E.eig i (E.phi i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, E.unit, one_pow, mul_one] at h
  rw [v, map_sub D.a, map_smul D.a, LinearMap.sub_apply, LinearMap.smul_apply, D.kernel,
    map_sub, map_smul, D.symm (E.phi i) D.w, D.kernel]
  simpa using h

theorem c_sq (i : I) : ‖E.v i‖ ^ 2 = 1 - E.c i ^ 2 := by
  rw [v, norm_sub_sq_real, E.unit, norm_smul, Real.norm_eq_abs, D.unit, mul_one,
    sq_abs, real_inner_smul_right, real_inner_comm, c]
  ring

theorem trial (i : I) : E.rate i ≤ β * ‖D.R i D.w‖ ^ 2 := by
  simpa [D.unit, D.kernel] using E.rayleigh i D.w

theorem deviations (i : I) :
    ‖E.v i‖ ^ 2 ≤ D.ν⁻¹ * E.rate i ∧
    |1-E.c i| ≤ D.ν⁻¹ * E.rate i ∧
    ‖D.R i D.w‖ ^ 2 ≤ (2*β⁻¹ + 4*D.ν⁻¹) * E.rate i := by
  have A := D.poincare _ (E.orth i)
  have B := E.pos
  have N := D.gap
  have Z := E.energy i
  have V : ‖E.v i‖ ^ 2 ≤ D.ν⁻¹ * E.rate i := by
    rw [← div_eq_inv_mul, le_div_iff₀ N]
    nlinarith [mul_nonneg B.le (sq_nonneg ‖D.R i (E.phi i)‖)]
  have W : ‖D.R i (E.phi i)‖ ^ 2 ≤ β⁻¹ * E.rate i := by
    rw [← div_eq_inv_mul, le_div_iff₀ B]
    nlinarith [mul_nonneg N.le (sq_nonneg ‖E.v i‖)]
  have C : 0 ≤ E.c i := E.sign i
  have F := E.c_sq i
  have U : E.c i ≤ 1 := by nlinarith [sq_nonneg ‖E.v i‖]
  have Q : 1 - E.c i ≤ D.ν⁻¹ * E.rate i := by nlinarith
  refine ⟨V, by rwa [abs_of_nonneg (sub_nonneg.mpr U)], ?_⟩
  have R := D.contract i (D.w - E.phi i)
  rw [map_sub] at R
  have G : ‖D.w - E.phi i‖ ^ 2 = 2 * (1 - E.c i) := by
    rw [norm_sub_sq_real, D.unit, E.unit, c]
    ring
  have T := (norm_le_norm_sub_add (D.R i D.w) (D.R i (E.phi i))).trans
    (add_le_add_left R _)
  have S := pow_le_pow_left₀ (norm_nonneg _) T 2
  nlinarith [sq_nonneg (‖D.w - E.phi i‖ - ‖D.R i (E.phi i)‖)]

theorem positive (i : I) : 0 < E.rate i := by
  have B := E.pos
  have N := D.gap
  exact pos_of_mul_pos_right ((D.vol i).trans_le (E.deviations i).2.2) (by positivity)


theorem next_gap (i : I) (y : H) (hy : inner ℝ (E.phi i) y = 0) :
    D.ν * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2 := by
  by_cases hr : D.ν ≤ E.rate i
  · exact (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans (E.rayleigh i y)
  have hc : E.c i ≠ 0 := by
    intro h
    have P := (E.deviations i).2.1
    rw [h, sub_zero, abs_one, ← div_eq_inv_mul, le_div_iff₀ D.gap, one_mul] at P
    contradiction
  let d := inner ℝ D.w y / E.c i
  have Z : inner ℝ D.w (y - d • E.phi i) = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    change inner ℝ D.w y - d * E.c i = 0
    unfold d
    rw [div_mul_cancel₀ _ hc, sub_self]
  have A := D.poincare _ Z
  have h := E.eig i y
  rw [real_inner_comm (E.phi i) y, hy, mul_zero] at h
  have e := E.eig i (E.phi i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, E.unit, one_pow, mul_one] at e
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, E.unit, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm (E.phi i) y, hy, map_sub D.a, map_smul D.a, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul, map_sub, map_smul, D.symm (E.phi i) y,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at A
  have B := mul_nonneg E.pos.le (sq_nonneg ‖D.R i (y - d • E.phi i)‖)
  rw [map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right] at B
  have Y := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hr)) (sq_nonneg d)
  have h1 := congrArg (fun x => 2*d*x) h
  have h2 := congrArg (fun x => d^2*x) e
  linarith only [A, B, Y, h1, h2]

end Evolution
end SpatialMemory.Projection

