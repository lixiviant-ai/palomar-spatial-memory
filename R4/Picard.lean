module
public import R4.PicardPath

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology Real
noncomputable section

/-- The same Picard sequence converges uniformly on each compact slab.
Its limit is a fixed point throughout the half-strip. -/
theorem picard {L : ℝ} (hL : 0 < L) (F : X → X)
    (hp : ∀ f, Paths f → Paths (F f)) (hcon : PicardStep L F) :
    ∃ u, Paths u ∧ ∀ i t, 0 ≤ t → ∀ x ∈ Icc (0:ℝ) 1, F u i t x = u i t x := by
  let f : ℕ → X := fun n => F^[n] 0
  have step (n : ℕ) : f (n+1) = F (f n) := Function.iterate_succ_apply' F n 0
  have cf (n : ℕ) : Paths (f n) := by
    induction n with
    | zero => exact fun _ => continuousOn_const
    | succ n ih => rw [step]; exact hp _ ih
  let u : X := fun i t x => limUnder atTop (fun n => f n i t x)
  let q : ℝ := 1/2
  have hq : 0 < q := by norm_num [q]
  have hr : q < 1 := by norm_num [q]
  have lim : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hr
  have error (T : ℝ) (hT : 0 < T) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ n : ℕ, ∀ i t, t ∈ Icc 0 T → ∀ x ∈ Icc (0:ℝ) 1,
      |f n i t x - u i t x| ≤ D * q^n * exp (L*t) := by
    obtain ⟨C,hC,h⟩ := (cf 1).slab_bound T
    have gap (n : ℕ) : ∀ i t, t ∈ Icc 0 T → ∀ x ∈ Icc (0:ℝ) 1,
        |f n i t x - f (n+1) i t x| ≤ C * q^n * exp (L*t) := by
      induction n with
      | zero =>
        intro i t ht x hx
        change |0 - f 1 i t x| ≤ _
        rw [zero_sub,abs_neg,pow_zero,mul_one]
        exact (h i t ht x hx).trans (le_mul_of_one_le_right hC
          (one_le_exp_iff.mpr (mul_nonneg hL.le ht.1)))
      | succ n ih =>
        intro i t ht x hx
        have st := hcon _ _ (cf n) (cf (n+1)) T (C*q^n) hT (by positivity) ih i t ht x hx
        rw [step (n+1),step n]
        rw [step n] at st
        refine st.trans_eq ?_
        rw [pow_succ]
        unfold q
        ring
    refine ⟨2*C,by positivity,?_⟩
    intro n i t ht x hx
    let a := fun j => f j i t x
    have hd (j : ℕ) : dist (a j) (a (j+1)) ≤ C * exp (L*t) * q^j := by
      rw [Real.dist_eq,mul_right_comm C]
      exact gap j i t ht x hx
    have ca := cauchySeq_of_le_geometric _ _ hr hd
    have b := dist_le_of_le_geometric_of_tendsto _ _ hr hd ca.tendsto_limUnder n
    rw [Real.dist_eq] at b
    refine b.trans_eq ?_
    unfold q
    ring
  have hu : Paths u := by
    apply Paths.of_slabs
    intro T hT i
    obtain ⟨D,hD,hd⟩ := error T hT
    have tu : TendstoUniformlyOn (fun n => Function.uncurry (f n i))
        (Function.uncurry (u i)) atTop (slab T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε he
      have hl : Tendsto (fun n : ℕ => D*q^n*exp (L*T)) atTop (𝓝 0) := by
        simpa using (lim.const_mul D).mul_const (exp (L*T))
      filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      rw [dist_comm,Real.dist_eq]
      apply (hd n i t ht x hx).trans_lt
      apply lt_of_le_of_lt _ hn
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL.le)) (by positivity)
    exact tu.continuousOn (Eventually.frequently (.of_forall fun n => (cf n).cont T i))
  refine ⟨u,hu,?_⟩
  intro i t ht x hx
  have hT : 0 < t+1 := by linarith
  have ht' : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  obtain ⟨D,hD,hd⟩ := error (t+1) hT
  have hl : Tendsto (fun n : ℕ => D*q^n*exp (L*t)) atTop (𝓝 0) := by
    simpa using (lim.const_mul D).mul_const (exp (L*t))
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine ge_of_tendsto hl (.of_forall ?_)
  intro n
  have g := hcon _ _ (cf n) hu _ (D*q^n) hT (by positivity) (hd n) i t ht' x hx
  have b := hd (n+1) i t ht' x hx
  rw [step,pow_succ] at b
  apply (abs_sub_le _ (F (f n) i t x) _).trans
  rw [abs_sub_comm (F u i t x)]
  refine (add_le_add g b).trans_eq ?_
  unfold q
  ring

end
end SpatialMemory.R4
