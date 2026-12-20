module

public import SpatialMemory.ProjectionEnvelope

@[expose] public section
open Filter Topology
noncomputable section
namespace SpatialMemory.Projection

/-- Iterating the weak operator equation against the Poisson tower. -/
theorem iterate_pairing {j : ℕ} (hj : 0 < j) (L B : ℝ) (P Q : ℕ → ℝ)
    (eqn : ∀ k, P k = L * P (k+1) - B * Q (k+1))
    (hz : ∀ k, 0 < k → k < j → Q k = 0) :
    P 0 = L ^ j * P j - B * L ^ (j-1) * Q j := by
  have H (k : ℕ) (hk : k < j) : P 0 = L ^ k * P k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega), eqn k, hz (k+1) (by omega) hk, pow_succ]
      ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [H n (by omega), eqn n, pow_succ, Nat.succ_sub_one]
  ring

/-- Scalar traces of a normalized eigenvector against the iterated
Poisson solutions and the local exchange operator. -/
structure Traces (I : Type*) (j : ℕ) (β M : ℝ) where
  rate : I → ℝ
  h : I → ℝ
  c : I → ℝ
  P : I → ℕ → ℝ
  Q : I → ℕ → ℝ
  mean : I → ℝ
  rest : I → ℝ
  K : ℝ
  pos : ∀ i, 0 < rate i
  vol : ∀ i, 0 < h i
  trial : ∀ i, rate i ≤ β * h i
  bound : ∀ i, |mean i| ≤ M
  constant : ∀ i, rate i * c i = β * Q i 0
  weak : ∀ i k, P i k = rate i * P i (k+1) - β * Q i (k+1)
  cancel : ∀ i k, 0 < k → k < j → Q i k = 0
  fluctuation : ∀ i, |1 - c i| ≤ K * rate i
  terminal : ∀ i, |P i j| ^ 2 ≤ K * rate i
  floor : ∀ i, h i ≤ K * rate i
  local0 : ∀ i, |Q i 0 / h i - c i| ≤ rest i
  localj : ∀ i, |Q i j / h i - c i * mean i| ≤ M * rest i
  rellich : ∀ ε > 0, ∃ δ > 0, ∀ i, h i < δ → rest i ≤ ε

variable {I : Type*} {j : ℕ} {β M : ℝ}

namespace Traces
variable (S : Traces I j β M)


theorem limits (B : 0 < β) (J : 0 < j) {F : Filter I} (h : Tendsto S.h F (𝓝 0)) :
    Tendsto (fun i => S.rate i / (β * S.h i)) F (𝓝 1) ∧
    Tendsto (fun i => S.P i 0 / S.rate i ^ j + S.mean i) F (𝓝 0) := by
  have L : Tendsto S.rate F (𝓝 0) := squeeze_zero (fun i => (S.pos i).le)
    S.trial (by simpa using h.const_mul β)
  have C : Tendsto S.c F (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, abs_sub_comm _ (1 : ℝ)]
    exact squeeze_zero (fun _ => abs_nonneg _) S.fluctuation (by simpa using L.const_mul S.K)
  have H : Tendsto S.rest F (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun _ hb => .of_forall fun i =>
      hb.trans_le ((abs_nonneg _).trans (S.local0 i)), ?_⟩
    intro b hb
    obtain ⟨d, hd, hd'⟩ := S.rellich (b/2) (half_pos hb)
    exact (h.eventually (gt_mem_nhds hd)).mono fun i hi =>
      (hd' i hi).trans_lt (half_lt_self hb)
  have R : Tendsto (fun i => S.Q i 0 / S.h i) F (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun i => S.c i - S.rest i) F (𝓝 1) by simpa using C.sub H)
      (show Tendsto (fun i => S.c i + S.rest i) F (𝓝 1) by simpa using C.add H)
    · exact .of_forall fun i => by linarith [(abs_le.mp (S.local0 i)).1]
    · exact .of_forall fun i => by linarith [(abs_le.mp (S.local0 i)).2]
  have T := R.div C one_ne_zero
  rw [div_one] at T
  have A : Tendsto (fun i => S.rate i / (β * S.h i)) F (𝓝 1) := by
    refine T.congr' ?_
    filter_upwards [C.eventually (lt_mem_nhds zero_lt_one)] with i hi
    have hi' := S.vol i
    have e := S.constant i
    change S.Q i 0 / S.h i / S.c i = S.rate i / (β * S.h i)
    field_simp
    linarith
  refine ⟨A, ?_⟩
  have W : Tendsto (fun i => S.P i j) F (𝓝 0) := by
    refine squeeze_zero_norm (show ∀ i, ‖_‖ ≤ Real.sqrt (S.K * S.rate i) from ?_) ?_
    · intro i
      rw [Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (S.terminal i)
    · simpa using (L.const_mul S.K).sqrt
  have V : Tendsto (fun i => S.Q i j / S.h i - S.c i * S.mean i) F (𝓝 0) := by
    refine squeeze_zero_norm (show ∀ i, ‖_‖ ≤ M * S.rest i from ?_) ?_
    · exact fun i => by rw [Real.norm_eq_abs]; exact S.localj i
    · simpa using H.const_mul M
  have U : Tendsto (fun i => (S.rate i / (β * S.h i) - S.c i) * S.mean i) F (𝓝 0) := by
    refine squeeze_zero_norm (show ∀ i, ‖_‖ ≤ |S.rate i / (β * S.h i) - S.c i| * M from ?_) ?_
    · intro i
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (S.bound i) (abs_nonneg _)
    · simpa using ((A.sub C).abs.mul_const M)
  have X := W.add ((U.sub V).div A one_ne_zero)
  rw [sub_zero, zero_div, add_zero] at X
  refine X.congr (fun i => ?_)
  have E := iterate_pairing J (S.rate i) β (S.P i) (S.Q i) (S.weak i) (S.cancel i)
  have hi := S.vol i
  have hr := S.pos i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero J.ne'
  rw [Pi.div_apply, E, Nat.succ_sub_one, pow_succ]
  field_simp
  ring


/-- The low-frequency expansion determines the full supremum for every
shrinking family for which the last mean approaches an extreme. -/
theorem envelope [Nonempty I] (B : 0 < β) (J : 0 < j)
    (err : ℝ → I → ℝ) (C ν : ℝ)
    (ha : ∀ i, |S.P i 0| ≤ C) (hn : 0 < ν)
    (hl : ∀ t ≥ 0, ∀ i, |S.P i 0| * Real.exp (-(t * S.rate i)) ≤ err t i)
    (hu : ∀ t ≥ 0, ∀ i, err t i ≤
      |S.P i 0| * Real.exp (-(t * S.rate i)) + C * Real.exp (-(t * ν)))
    (path : ℝ → I)
    (hs : Tendsto (fun t => t * (β * S.h (path t))) atTop (𝓝 (j : ℝ)))
    (hv : Tendsto (fun t => S.h (path t)) atTop (𝓝 0))
    (hp : Tendsto (fun t => |S.mean (path t)|) atTop (𝓝 M)) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i, err t i) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * M)) := by
  obtain ⟨A, V⟩ := S.limits B J (F := map path atTop) (tendsto_map'_iff.mpr hv)
  rw [tendsto_map'_iff] at A V
  apply family_limit J S.rate (fun i => S.P i 0) err M C ν S.pos ha hn _ hl hu path
  · have T := hs.mul A
    rw [mul_one] at T
    refine T.congr (fun t => ?_)
    have h := S.vol (path t)
    dsimp only [Function.comp_apply]
    field_simp
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun t => |S.mean (path t)| -
          |S.P (path t) 0 / S.rate (path t) ^ j + S.mean (path t)|)
          atTop (𝓝 M) by simpa using hp.sub V.abs)
      (show Tendsto (fun t => |S.mean (path t)| +
          |S.P (path t) 0 / S.rate (path t) ^ j + S.mean (path t)|)
          atTop (𝓝 M) by simpa using hp.add V.abs)
    · intro t
      exact sub_le_iff_le_add.mpr (by
        simpa [add_comm, add_left_comm, add_assoc] using abs_add_le
          (-(S.P (path t) 0 / S.rate (path t) ^ j))
          (S.P (path t) 0 / S.rate (path t) ^ j + S.mean (path t)))
    · intro t
      simpa [add_comm, add_left_comm, add_assoc] using abs_add_le
        (-(S.mean (path t))) (S.P (path t) 0 / S.rate (path t) ^ j + S.mean (path t))
  · intro b hb
    have R : Tendsto S.rate (comap S.rate (𝓝 0)) (𝓝 0) := tendsto_comap
    have H := S.limits B J (F := comap S.rate (𝓝 0))
      (squeeze_zero (fun i => (S.vol i).le) S.floor (by simpa using R.const_mul S.K))
    have T := H.2.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < b - M by
      rw [abs_zero]; linarith))
    obtain ⟨s, hs', hsub⟩ := T
    obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp hs'
    refine ⟨d, hd, fun i hi => ?_⟩
    have h := hsub (show i ∈ S.rate ⁻¹' s from hd' (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (S.pos i)]
      exact hi))
    change |S.P i 0 / S.rate i ^ j + S.mean i| < b - M at h
    have tri := abs_add_le (S.P i 0 / S.rate i ^ j + S.mean i) (-S.mean i)
    rw [add_neg_cancel_right, abs_neg] at tri
    linarith [S.bound i]

end Traces
end SpatialMemory.Projection

namespace SpatialMemory.Projection

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The two components use the same inverse Neumann Laplacian with
different diffusion times. These are the projected Poisson iterates. -/
noncomputable def imbalance (G : H →ₗ[ℝ] H) (p q D E : ℝ) (a b : H) (n : ℕ) : H :=
  (p / D ^ n) • ((G ^ n) a) - (q / E ^ n) • ((G ^ n) b)

theorem imbalance_zero (G : H →ₗ[ℝ] H) (hg : Function.Injective G)
    (p q D E : ℝ) (a b : H) (n : ℕ) :
    imbalance G p q D E a b n = 0 ↔ (p / D ^ n) • a = (q / E ^ n) • b := by
  have h : Function.Injective (G ^ n) := by
    simpa only [Module.End.coe_pow] using hg.iterate n
  rw [imbalance, sub_eq_zero, ← map_smul, ← map_smul, h.eq_iff]

theorem two_orders (G : H →ₗ[ℝ] H) (hg : Function.Injective G)
    {p q D E : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hne : D ≠ E) {a b : H} (hn : a ≠ 0 ∨ b ≠ 0) :
    imbalance G p q D E a b 1 ≠ 0 ∨ imbalance G p q D E a b 2 ≠ 0 := by
  by_contra! h
  rw [imbalance_zero G hg, pow_one, pow_one, imbalance_zero G hg] at h
  have A := congrArg (fun z : H => D⁻¹ • z) h.1
  simp only [smul_smul, show D⁻¹ * (p / D) = p / D^2 by field_simp, h.2] at A
  have eq : (q / E ^ 2 - D⁻¹ * (q / E)) • b = 0 := by rw [sub_smul, A, sub_self]
  have nz : q / E ^ 2 - D⁻¹ * (q / E) ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    field_simp at he
    exact hne (by linarith)
  have hb := (smul_eq_zero.mp eq).resolve_left nz
  have T := h.1
  rw [hb, smul_zero] at T
  exact hn.elim (fun ha => ha ((smul_eq_zero.mp T).resolve_left (by positivity))) (fun h' => h' hb)

end SpatialMemory.Projection

