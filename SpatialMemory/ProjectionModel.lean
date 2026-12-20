module

public import SpatialMemory.ProjectionForm

@[expose] public section
open Filter Topology
noncomputable section
namespace SpatialMemory.Projection

variable {H Y I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {D : Form H Y I} {β : ℝ} {j : ℕ} {M : ℝ}

/-- Poisson solutions, mean zero, and the pointwise amplitude bound
expressed as a bound after restriction to each set. -/
structure Tower (D : Form H Y I) (j : ℕ) (M : ℝ) where
  g : ℕ → H
  zero : ∀ k, inner ℝ D.w (g k) = 0
  poisson : ∀ k x, 0 < k → D.a (g (k+1)) x = inner ℝ (g k) x
  early : ∀ i k, 0 < k → k < j → D.R i (g k) = 0
  bound : ∀ i, ‖D.R i (g j)‖ ≤ M * ‖D.R i D.w‖
  nonneg : 0 ≤ M
  degree : 0 < j

namespace Evolution

variable (E : Evolution D β) (T : Tower D j M)

theorem local_bound (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ i, ‖D.R i D.w‖ ^ 2 < δ →
      ‖D.R i (E.v i)‖ / ‖D.R i D.w‖ ≤ ε := by
  have B := E.pos
  obtain ⟨d, hd, hd'⟩ := D.uniform (ε / Real.sqrt β) (by positivity)
  refine ⟨d, hd, fun i h => ?_⟩
  have L := E.positive i
  have U : 0 < ‖D.R i D.w‖ := pos_of_mul_pos_left
    (by simpa only [sq] using D.vol i) (norm_nonneg (D.R i D.w))
  have Z := hd' i h ((Real.sqrt (E.rate i))⁻¹ • E.v i)
    (by rw [real_inner_smul_right, E.orth, mul_zero]) (by
      rw [map_smul D.a, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt L.le, ← div_eq_inv_mul,
        div_le_iff₀ L, one_mul]
      linarith [E.energy i, mul_nonneg B.le (sq_nonneg ‖D.R i (E.phi i)‖)])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at Z
  rw [div_le_iff₀ U]
  have R := Real.sqrt_le_sqrt (E.trial i)
  rw [Real.sqrt_mul B.le, Real.sqrt_sq U.le] at R
  refine Z.trans ((mul_le_mul_of_nonneg_left R (by positivity : 0 ≤ ε / Real.sqrt β)).trans ?_)
  exact le_of_eq (by field_simp)

def traces : Traces I j β M where
  rate := E.rate
  h i := ‖D.R i D.w‖ ^ 2
  c := E.c
  P i k := if k = 0 then D.a (T.g 1) (E.phi i) else inner ℝ (T.g k) (E.phi i)
  Q i k := inner ℝ (D.R i (if k = 0 then D.w else T.g k)) (D.R i (E.phi i))
  mean i := inner ℝ (D.R i (T.g j)) (D.R i D.w) / ‖D.R i D.w‖ ^ 2
  rest i := ‖D.R i (E.v i)‖ / ‖D.R i D.w‖
  K := max (2*β⁻¹ + 4*D.ν⁻¹) (max D.ν⁻¹ (‖T.g j‖ ^ 2 * D.ν⁻¹))
  pos := E.positive
  vol := D.vol
  trial := E.trial
  bound i := by
    rw [abs_div, abs_of_pos (D.vol i), div_le_iff₀ (D.vol i), sq, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (T.bound i) (norm_nonneg _))
  constant i := by
    simpa [D.kernel, c] using (E.eig i D.w).symm
  weak i k := by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h := E.eig i (T.g (k+1))
    by_cases hk : k = 0
    · subst k
      simp only [↓reduceIte]
      exact eq_sub_of_add_eq h
    · simp only [hk, ↓reduceIte]
      rw [← T.poisson k _ (Nat.pos_of_ne_zero hk)]
      exact eq_sub_of_add_eq h
  cancel i k hk hl := by
    simp [hk.ne', T.early i k hk hl]
  fluctuation i := (E.deviations i).2.1.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (E.positive i).le)
  terminal i := by
    simp only [T.degree.ne', ↓reduceIte]
    have h := abs_real_inner_le_norm (T.g j) (E.v i)
    rw [v, inner_sub_right, real_inner_smul_right, real_inner_comm D.w _, T.zero,
      mul_zero, sub_zero] at h
    have q := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow] at q
    apply q.trans
    apply le_trans (mul_le_mul_of_nonneg_left (E.deviations i).1 (sq_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (E.positive i).le
  floor i := (E.deviations i).2.2.trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (E.positive i).le)
  local0 i := by
    have U : 0 < ‖D.R i D.w‖ := pos_of_mul_pos_left
      (by simpa only [sq] using D.vol i) (norm_nonneg (D.R i D.w))
    simp only [↓reduceIte]
    have h := abs_real_inner_le_norm (D.R i D.w) (D.R i (E.v i))
    rw [v, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
    rw [div_sub' (D.vol i).ne', mul_comm _ (E.c i), abs_div, abs_of_pos (D.vol i), div_le_iff₀ (D.vol i)]
    rw [v, map_sub, map_smul]
    convert h using 1
    field_simp
  localj i := by
    have U : 0 < ‖D.R i D.w‖ := pos_of_mul_pos_left
      (by simpa only [sq] using D.vol i) (norm_nonneg (D.R i D.w))
    simp only [T.degree.ne', ↓reduceIte]
    have h := (abs_real_inner_le_norm (D.R i (T.g j)) (D.R i (E.v i))).trans
      (mul_le_mul_of_nonneg_right (T.bound i) (norm_nonneg _))
    rw [v, map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (D.vol i), div_le_iff₀ (D.vol i)]
    rw [v, map_sub, map_smul]
    convert h using 1
    field_simp
  rellich := E.local_bound

theorem exact_limit [Nonempty I] (start : ∀ x, D.a (T.g 1) x = inner ℝ (T.g 0) x) (path : ℝ → I)
    (hs : Tendsto (fun t => t * (β * ‖D.R (path t) D.w‖ ^ 2)) atTop (𝓝 (j : ℝ)))
    (hv : Tendsto (fun t => ‖D.R (path t) D.w‖ ^ 2) atTop (𝓝 0))
    (hp : Tendsto (fun t => |inner ℝ (D.R (path t) (T.g j)) (D.R (path t) D.w) /
      ‖D.R (path t) D.w‖ ^ 2|) atTop (𝓝 M)) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i, ‖E.flow t i (T.g 0)‖) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * M)) := by
  refine (E.traces T).envelope E.pos T.degree (fun t i => ‖E.flow t i (T.g 0)‖)
    ‖T.g 0‖ D.ν ?_ D.gap ?_ ?_ path hs hv hp
  · intro i
    simpa [traces, E.unit, start] using abs_real_inner_le_norm (T.g 0) (E.phi i)
  · intro t ht i
    have l := (E.spectral t ht i (T.g 0) D.ν (E.next_gap i)).1
    have a := abs_real_inner_le_norm (E.phi i) (E.flow t i (T.g 0))
    rw [l, abs_mul, abs_of_pos (Real.exp_pos _), E.unit, one_mul, mul_comm] at a
    simpa [traces, start] using a
  · intro t ht i
    have l := (E.spectral t ht i (T.g 0) D.ν (E.next_gap i)).2
    have z := norm_le_norm_sub_add (E.flow t i (T.g 0))
      ((Real.exp (-(t * E.rate i)) * inner ℝ (T.g 0) (E.phi i)) • E.phi i)
    apply z.trans
    rw [add_comm, norm_smul, E.unit, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm]
    simp only [traces, ↓reduceIte, start]
    exact add_le_add le_rfl l

end Evolution
end SpatialMemory.Projection

