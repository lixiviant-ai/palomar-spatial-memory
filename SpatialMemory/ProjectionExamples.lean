module
public import SpatialMemory.ProjectionLayout

@[expose] public section
open Filter Topology MeasureTheory Real
noncomputable section
namespace SpatialMemory.Projection

abbrev Interval := Set.Icc (0 : ℝ) 1

/-- Unnormalized first cosine. The normalized cosine in the input
cancels the factor 1/√2 in the reactive direction. -/
def firstCos : C(Interval,ℝ) := ⟨fun x => Real.cos (π * x.val), by fun_prop⟩

theorem firstCos_norm : ‖firstCos‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  · have h := firstCos.norm_coe_le_norm ⟨0, le_rfl, zero_le_one⟩
    simpa [firstCos] using h

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {μ : Measure Interval} [IsProbabilityMeasure μ]
    {D : Form H Y (Layout μ)}

/-- Neumann first-harmonic data for diffusivities 1 and 2.
A and B are the normalized first cosine in the separate components. -/
structure Harmonic (D : Form H Y (Layout μ)) where
  A : H
  B : H
  meanA : inner ℝ D.w A = 0
  meanB : inner ℝ D.w B = 0
  eigA : ∀ y, D.a A y = π^2 * inner ℝ A y
  eigB : ∀ y, D.a B y = 2 * π^2 * inner ℝ B y
  cut : ∀ i, D.R i B = -D.R i A
  volume : ∀ i, ‖D.R i D.w‖ ^ 2 = μ.real i.val
  first : ∀ i, inner ℝ (D.R i A) (D.R i D.w) = ∫ x in i.val, firstCos x ∂μ
  second : ∀ i, ‖D.R i A‖ ^ 2 = ∫ x in i.val, (firstCos x)^2 ∂μ
  balls : ∀ x : Interval, Continuous (fun r : ℝ => μ.real (Metric.ball x r))
  support : ∀ x : Interval, ∀ r > 0, 0 < μ.real (Metric.ball x r)

namespace Harmonic
variable (K : Harmonic D) (E : Evolution D 2)

def coefficient (a b : ℝ) (j : ℕ) : ℝ := a / (π^2)^j - b / (2*π^2)^j

theorem harmonic_limit (a b : ℝ) {j : ℕ} (J : 0 < j)
    (cancel : ∀ k : ℕ, 0 < k → k < j → coefficient a b k = 0) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i, ‖E.flow t i (a • K.A + b • K.B)‖)
      atTop (𝓝 (((j : ℝ) / Real.exp 1)^j * |coefficient a b j|)) := by
  let g := fun k : ℕ => (a / (π^2)^k) • K.A + (b / (2*π^2)^k) • K.B
  let ψ := fun k : ℕ => coefficient a b k • firstCos
  have h0 : g 0 = a • K.A + b • K.B := by simp [g]
  have h1 : ‖ψ j‖ = |coefficient a b j| := by
    simp only [ψ, norm_smul, Real.norm_eq_abs, firstCos_norm, mul_one]
  have proj (i : Layout μ) (k : ℕ) : D.R i (g k) = coefficient a b k • D.R i K.A := by
    simp [g, coefficient, map_add, map_smul, K.cut, add_smul, sub_eq_add_neg]
  rw [← h0, ← h1]
  refine layout_limit K.balls K.support E g ψ J ?_ ?_ K.volume ?_ ?_ ?_
  · intro k
    simp [g, inner_add_right, real_inner_smul_right, K.meanA, K.meanB]
  · intro k y
    simp only [g, map_add D.a, map_smul D.a, LinearMap.add_apply, LinearMap.smul_apply,
      K.eigA, K.eigB, smul_eq_mul, inner_add_left, real_inner_smul_left, pow_succ]
    have h := Real.pi_pos
    field_simp
  · intro i k _
    rw [proj, real_inner_smul_left, K.first]
    simp only [ψ, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  · intro i k _
    rw [proj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, K.second]
    simp only [ψ, ContinuousMap.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  · intro k hk kl
    simp [ψ, cancel k hk kl]

theorem first_limit (a b : ℝ) :
    Tendsto (fun t : ℝ => t * ⨆ i, ‖E.flow t i (a • K.A + b • K.B)‖)
      atTop (𝓝 (|a-b/2| / (Real.exp 1 * π^2))) := by
  have h := K.harmonic_limit E a b (j := 1) one_pos (by intro k hk hl; omega)
  have W : coefficient a b 1 = (a-b/2) / π^2 := by
    unfold coefficient
    rw [pow_one, pow_one]
    ring
  simpa [W, abs_div, abs_of_pos Real.pi_pos, div_eq_mul_inv, mul_comm, mul_left_comm,
    mul_assoc] using h

theorem second_limit :
    Tendsto (fun t : ℝ => t ^ 2 * ⨆ i, ‖E.flow t i (K.A + (2 : ℝ) • K.B)‖)
      atTop (𝓝 (2 / (Real.exp 1 ^ 2 * π^4))) := by
  have h := K.harmonic_limit E 1 2 (j := 2) (by decide) (by
    intro k hk hl
    have : k = 1 := by omega
    rw [this, coefficient, pow_one, pow_one]
    field_simp
    ring)
  have W : coefficient 1 2 2 = 1/(2*π^4) := by
    unfold coefficient
    field_simp
    ring
  rw [W, abs_of_pos (by positivity), one_smul] at h
  convert h using 2
  norm_num
  field_simp
  ring_nf
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]

end Harmonic
/-- Reflection-symmetric evolution retains the odd sector. Here L is
the full generator, including the nonnegative patch potential. -/
theorem reflection_decay (R L : H →ₗ[ℝ] H) (commute : ∀ x, L (R x) = R (L x))
    (positive : ∀ x, 0 ≤ inner ℝ x (L x))
    (odd_gap : ∀ x, R x = -x → π^2 * ‖x‖^2 ≤ inner ℝ x (L x))
    (u : ℝ → H) (cu : ContinuousOn u (Set.Ici 0))
    (cR : Continuous R) (initial : R (u 0) = -u 0)
    (du : ∀ t > 0, HasDerivAt u (-L (u t)) t) :
    ∀ t ≥ 0, R (u t) = -u t ∧ ‖u t‖ ≤ Real.exp (-π^2 * t) * ‖u 0‖ := by
  let B : H →L[ℝ] H := ⟨R,cR⟩
  let F := fun t => ‖R (u t) + u t‖^2
  have h (t : ℝ) (ht : t ∈ interior (Set.Ici (0:ℝ))) :
      ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    rw [interior_Ici, Set.mem_Ioi] at ht
    have a := (B.hasFDerivAt.comp_hasDerivAt t (du t ht)).add (du t ht)
    refine ⟨_, a.norm_sq, ?_⟩
    change 2 * inner ℝ (R (u t) + u t) (R (-L (u t)) + -L (u t)) ≤ 0
    rw [map_neg, ← neg_add, ← commute, ← map_add, inner_neg_right]
    linarith [positive (R (u t) + u t)]
  have Hf : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((cR.comp_continuousOn cu).add cu).norm.pow 2
    · exact fun t ht => (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, le⟩ := h t ht
      rwa [hd.deriv]
  have odd (t : ℝ) (ht : 0 ≤ t) : R (u t) = -u t := by
    have H0 : F 0 = 0 := by simp [F, initial]
    have t1 := (Hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans H0.le
    unfold F at t1
    have : ‖R (u t) + u t‖ = 0 := by nlinarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp this)
  let G := fun t => Real.exp (2*π^2*t) * ‖u t‖^2
  have hg (t : ℝ) (ht : t ∈ interior (Set.Ici (0:ℝ))) :
      ∃ d : ℝ, HasDerivAt G d t ∧ d ≤ 0 := by
    rw [interior_Ici, Set.mem_Ioi] at ht
    have h1 := ((hasDerivAt_id' t).const_mul (2*π^2)).exp
    refine ⟨_, h1.mul (du t ht).norm_sq, ?_⟩
    simp only [inner_neg_right]
    linarith only [mul_le_mul_of_nonneg_left (odd_gap _ (odd t ht.le))
      (Real.exp_pos (2*π^2*t)).le]
  have Hg : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (show ContinuousOn (fun t : ℝ => Real.exp (2*π^2*t)) _ by fun_prop).mul (cu.norm.pow 2)
    · exact fun t ht => (hg t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, le⟩ := hg t ht
      rwa [hd.deriv]
  intro t ht
  refine ⟨odd t ht, le_of_sq_le_sq ?_ (by positivity)⟩
  have a := Hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [G, mul_zero, Real.exp_zero, one_mul] at a
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -π^2 * t + -π^2 * t = -(2*π^2*t) by ring, Real.exp_neg, ← div_eq_inv_mul,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact a

end SpatialMemory.Projection

