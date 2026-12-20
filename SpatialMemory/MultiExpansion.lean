module

public import SpatialMemory.Strengthened
public import SpatialMemory.ProjectionEnvelope

@[expose] public section

open Filter Topology Real Set MeasureTheory
noncomputable section
namespace SpatialMemory.Strength.Multi

open SpatialMemory.Projection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A square matrix of limiting mean coordinates has orthonormal columns
as soon as it has orthonormal rows. The conclusion is independent of basis. -/
theorem frames (c : ι → ι → ℝ)
    (row : ∀ i j, ∑ k, c i k * c j k = if i = j then 1 else 0) (y : ι → ℝ) :
    ∑ i, (∑ k, c i k * y k)^2 = ∑ k, (y k)^2 := by
  let A : Matrix ι ι ℝ := Matrix.of c
  have H : A * A.transpose = 1 := by
    ext i j
    simpa [Matrix.mul_apply, A, Matrix.one_apply] using row i j
  have H' : A.transpose * A = 1 := mul_eq_one_comm.mp H
  have h := congrArg (fun B : Matrix ι ι ℝ => dotProduct y (B.mulVec y)) H'
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose] at h
  simpa [dotProduct, A, Matrix.mulVec, sq] using h

/-- Form of the limiting eigensystem after dividing by patch volume.
Different modes can approach the same positive eigenvalue. -/
theorem positiveRates (c : ι → ι → ℝ) (r β : ι → ℝ)
    (row : ∀ i j, ∑ k, c i k * c j k = if i = j then 1 else 0)
    (eig : ∀ i k, r i * c i k = β k * c i k)
    (pos : ∀ k, 0 < β k) (i) : 0 < r i := by
  obtain ⟨k,hk⟩ : ∃ k, c i k ≠ 0 := by
    by_contra! hn
    simpa [hn] using row i i
  rw [mul_right_cancel₀ hk (eig i k)]
  exact pos k

/-- Squaring after combining the modes gives the same answer in all
limiting eigenbases, without fixing an ordering of simple eigenvalues. -/
theorem changeFrame (c : ι → ι → ℝ) (r β p : ι → ℝ) (u : ℝ → ℝ)
    (row : ∀ i j, ∑ k, c i k * c j k = if i = j then 1 else 0)
    (eig : ∀ i k, r i * c i k = β k * c i k) :
    ∑ i, (u (r i) * (-(∑ k, c i k * p k)))^2 =
      ∑ k, (u (β k) * p k)^2 := by
  refine Eq.trans ?_ (frames c row (fun k => u (β k) * p k))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_neg,neg_sq,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : c i k = 0
  · simp [h]
  rw [mul_right_cancel₀ h (eig i k)]
  ring

/-- Taking the leading projection from the one-step identities. Here
r is the eigenvalue divided by volume, w the patch term divided by volume. -/
theorem amplitude {h r : ℝ} {j : ℕ} {a q : ℕ → ℝ}
    (hp : 0 < h) (hr : 0 < r)
    (step : ∀ k < j+1, a k = (h*r)*a (k+1) - q k)
    (cancel : ∀ k < j, q k = 0) :
    a 0 / (h*r)^(j+1) = a (j+1) - (q j/h)/r := by
  rw [projectionStep step cancel, pow_succ]
  field_simp

/-- On every observation sequence one can pass to a common time profile
for all rates simultaneously, including escape to infinity. -/
theorem commonProfile (j : ℕ) (x : ℕ → ℝ) (nn : ∀ n, 0 ≤ x n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℝ,
      ∀ y : ℕ → ℝ, ∀ b : ℝ, 0 < b → Tendsto y atTop (𝓝 b) →
        Tendsto (fun n => peak j (x (φ n)*y n)) atTop (𝓝 (u b)) := by
  by_cases h : Tendsto x atTop atTop
  · refine ⟨id,strictMono_id,fun _ => 0,fun y b hb hy => ?_⟩
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (h.atTop_mul_pos hb hy)
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  have hmem : ∃ᶠ n in atTop, x n ∈ Icc 0 B := by
    exact hB.mono (fun n hn => ⟨nn n,hn.le⟩)
  obtain ⟨s,_,φ,hφ,hs⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 B) hmem
  refine ⟨φ,hφ, fun b => peak j (s*b), fun y b _ hy => ?_⟩
  exact (show Continuous (peak j) by unfold peak; fun_prop).continuousAt.tendsto.comp (hs.mul hy)

/-- Euclidean length of a vector in the reaction eigencoordinates. -/
def len (y : ι → ℝ) : ℝ := √(∑ i, (y i)^2)

omit [DecidableEq ι] in
theorem lenLimit {y : ℕ → ι → ℝ} {z : ι → ℝ}
    (h : ∀ k, Tendsto (fun n => y n k) atTop (𝓝 (z k))) :
    Tendsto (fun n => len (y n)) atTop (𝓝 (len z)) := by
  exact (tendsto_finsetSum Finset.univ fun i _ => (h i).pow 2).sqrt

/-- Spectral identities for the m slow modes in a fixed orthonormal
eigenbasis of the positive range of the reaction matrix. r is λ/h,
c are means, p is the patch average of Ψ, a and q the two pairings in
the Poisson recursion. The four small-patch limits are the Gram defect,
the integrated eigen-equation tested against constants, and the errors
from replacing φ by its mean in the two terminal pairings. -/
structure Slow (I : Type) (h : I → ℝ) (β : ι → ℝ) (j : ℕ) where
  r : I → ι → ℝ
  c : I → ι → ι → ℝ
  p : I → ι → ℝ
  a : I → ι → ℕ → ℝ
  q : I → ι → ℕ → ℝ
  pos : ∀ e i, 0 < r e i
  step : ∀ e i k, k < j+1 → a e i k = (h e*r e i)*a e i (k+1) - q e i k
  cancel : ∀ e i k, k < j → q e i k = 0
  gram : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
    ∀ i l, Tendsto (fun n => ∑ k, c (e n) i k*c (e n) l k)
      atTop (𝓝 (if i = l then 1 else 0))
  constantTest : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
    ∀ i k, Tendsto (fun n => r (e n) i*c (e n) i k-β k*c (e n) i k) atTop (𝓝 0)
  poiss : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
    ∀ i, Tendsto (fun n => a (e n) i (j+1)) atTop (𝓝 0)
  patch : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
    ∀ i, Tendsto (fun n => q (e n) i j / h (e n) -
      ∑ k, β k*c (e n) i k*p (e n) k) atTop (𝓝 0)

variable {I : Type} {h : I → ℝ} {β : ι → ℝ} {j : ℕ}

namespace Slow

def scaled (D : Slow I h β j) (e : I) (i : ι) : ℝ :=
  D.a e i 0 / (h e * D.r e i)^(j+1)

theorem limitSystem (D : Slow I h β j) (hp : ∀ e, 0 < h e) (hb : ∀ k, 0 < β k)
    (e : ℕ → I) (hs : Tendsto (fun n => h (e n)) atTop (𝓝 0))
    (r : ι → ℝ) (c : ι → ι → ℝ) (p : ι → ℝ)
    (hr : ∀ i, Tendsto (fun n => D.r (e n) i) atTop (𝓝 (r i)))
    (hc : ∀ i k, Tendsto (fun n => D.c (e n) i k) atTop (𝓝 (c i k)))
    (hm : ∀ k, Tendsto (fun n => D.p (e n) k) atTop (𝓝 (p k))) :
    (∀ i l, ∑ k, c i k*c l k = if i = l then 1 else 0) ∧
    (∀ i k, r i*c i k = β k*c i k) ∧
    (∀ i, 0 < r i) ∧
    (∀ i, Tendsto (fun n => D.scaled (e n) i) atTop (𝓝 (-(∑ k, c i k*p k)))) := by
  have row : ∀ i l, ∑ k, c i k*c l k = if i = l then 1 else 0 :=
    fun i l => tendsto_nhds_unique
      (tendsto_finsetSum Finset.univ fun k _ => (hc i k).mul (hc l k)) (D.gram e hs i l)
  have eig : ∀ i k, r i*c i k = β k*c i k := fun i k =>
    sub_eq_zero.mp (tendsto_nhds_unique
      (((hr i).mul (hc i k)).sub ((hc i k).const_mul (β k))) (D.constantTest e hs i k))
  have pos := positiveRates c r β row eig hb
  refine ⟨row,eig,pos,fun i => ?_⟩
  have hq : Tendsto (fun n => D.q (e n) i j / h (e n)) atTop
      (𝓝 (r i * ∑ k, c i k*p k)) := by
    have base := (D.patch e hs i).add (tendsto_finsetSum Finset.univ
      fun k _ => ((hc i k).const_mul (β k)).mul (hm k))
    rw [Finset.mul_sum]
    simpa only [sub_add_cancel,zero_add,← eig, mul_assoc] using base
  simp only [scaled,amplitude (hp _) (D.pos _ _) (D.step _ _) (D.cancel _ _)]
  simpa only [Pi.div_apply,zero_sub,mul_div_cancel_left₀ _ (pos i).ne'] using
    (D.poiss e hs i).sub (hq.div (hr i) (pos i).ne')


/-- Extract convergence of the spectral coordinates from their elementary bounds. -/
theorem select (D : Slow I h β j) (e : ℕ → I) (K : ℝ)
    (hb : ∀ E, |h E| ≤ K ∧ ‖D.r E‖ ≤ K ∧ ‖D.c E‖ ≤ K ∧ ‖D.p E‖ ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℝ) (r : ι → ℝ) (c : ι → ι → ℝ) (p : ι → ℝ),
    Tendsto (fun n => h (e (φ n))) atTop (𝓝 s) ∧
    (∀ i, Tendsto (fun n => D.r (e (φ n)) i) atTop (𝓝 (r i))) ∧
    (∀ i k, Tendsto (fun n => D.c (e (φ n)) i k) atTop (𝓝 (c i k))) ∧
    (∀ k, Tendsto (fun n => D.p (e (φ n)) k) atTop (𝓝 (p k))) := by
  let U := fun n => (h (e n), D.r (e n), D.c (e n), D.p (e n))
  have bd : ∀ n, U n ∈ Metric.closedBall 0 K := by
    intro n
    simpa [U,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using hb (e n)
  obtain ⟨⟨s,r,c,p⟩,_,φ,hφ,H⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  refine ⟨φ,hφ,s,r,c,p,H.fst_nhds,?_,?_,?_⟩
  · exact tendsto_pi_nhds.mp H.snd_nhds.fst_nhds
  · exact fun i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp H.snd_nhds.snd_nhds.fst_nhds i)
  · exact tendsto_pi_nhds.mp H.snd_nhds.snd_nhds.snd_nhds

/-- Leading term of the scaled error, represented by the patch mean. -/
def model (D : Slow I h β j) (t : ℝ) (E : I) : ℝ :=
  len (fun k => peak (j+1) (t*h E*β k)*D.p E k)

/-- Slow spectral contribution, written using the exact time factors. -/
def modes (D : Slow I h β j) (t : ℝ) (E : I) : ℝ :=
  len (fun i => peak (j+1) (t*h E*D.r E i)*D.scaled E i)

/-- On any vanishing patch sequence, the scaled error in the spectral
approximation goes to zero. The same observation time is used in every mode. -/
theorem shrinking (D : Slow I h β j) (hp : ∀ e, 0 < h e) (hb : ∀ k, 0 < β k)
    (K : ℝ) (bd : ∀ E, |h E| ≤ K ∧ ‖D.r E‖ ≤ K ∧ ‖D.c E‖ ≤ K ∧ ‖D.p E‖ ≤ K)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (e : ℕ → I)
    (hs : Tendsto (fun n => h (e n)) atTop (𝓝 0)) :
    Tendsto (fun n => D.modes (t n) (e n) - D.model (t n) (e n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,hφ,_,r,c,p,_,hr,hc,hm⟩ := D.select (e ∘ ns) K bd
  let σ := ns ∘ φ
  have hσ := hns.comp hφ.tendsto_atTop
  obtain ⟨row,eig,pos,ha⟩ := D.limitSystem hp hb (e ∘ σ) (hs.comp hσ) r c p hr hc hm
  obtain ⟨θ,hθ,u,hu⟩ := commonProfile (j+1) (fun n => t (σ n)*h (e (σ n)))
    (fun n => mul_nonneg (ht _) (hp _).le)
  let z := σ ∘ θ
  have H : Tendsto (fun n => D.modes (t (z n)) (e (z n))) atTop
      (𝓝 (len (fun i => u (r i) * (-(∑ k, c i k * p k))))) := by
    apply lenLimit
    intro i
    exact (hu _ (r i) (pos i) ((hr i).comp hθ.tendsto_atTop)).mul ((ha i).comp hθ.tendsto_atTop)
  have J : Tendsto (fun n => D.model (t (z n)) (e (z n))) atTop
      (𝓝 (len (fun k => u (β k) * p k))) := by
    apply lenLimit
    intro k
    exact (hu (fun _ => β k) (β k) (hb k) tendsto_const_nhds).mul
      ((hm k).comp hθ.tendsto_atTop)
  have eq : len (fun i => u (r i) * (-(∑ k, c i k * p k))) =
      len (fun k => u (β k) * p k) := congrArg Real.sqrt (changeFrame c r β p u row eig)
  rw [eq] at H
  refine ⟨φ ∘ θ,?_⟩
  have hh := H.sub J
  rw [sub_self] at hh
  exact hh

end Slow


namespace Slow

/-- Slow-mode formula uniform over all positive volumes. The two
semigroup inputs are the spectral tail gap and the uniform positive
floor away from volume zero. -/
theorem uniform (D : Slow I h β j) (hp : ∀ e, 0 < h e) (hb : ∀ k, 0 < β k)
    (K : ℝ) (bd : ∀ E, |h E| ≤ K ∧ ‖D.r E‖ ≤ K ∧ ‖D.c E‖ ≤ K ∧ ‖D.p E‖ ≤ K)
    (err : ℝ → I → ℝ) (ν : ℝ) (hn : 0 < ν)
    (gap : ∀ t ≥ 0, ∀ E, |t^(j+1)*err t E-D.modes t E| ≤
        t^(j+1)*(K*Real.exp (-(t*ν))))
    (floor : ∀ b > 0, ∃ d > 0, ∀ t ≥ 0, ∀ E, b ≤ h E →
      |err t E| ≤ K*Real.exp (-(t*d))) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ E, |t^(j+1)*err t E-D.model t E| ≤ ε := by
  intro ε he
  rw [eventually_atTop]
  by_contra! H
  choose t ht E bad using fun n : ℕ => H (n:ℝ)
  obtain ⟨φ,hφ,s,_,_,p,hs,_,_,hm⟩ := D.select E K bd
  let T := t ∘ φ
  let e := E ∘ φ
  have T0 (n) : 0 ≤ T n := (Nat.cast_nonneg _).trans (ht (φ n))
  have Tt : Tendsto T atTop atTop :=
    (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have Hlim : Tendsto (fun n => T n^(j+1)*err (T n) (e n) - D.model (T n) (e n))
      atTop (𝓝 0) := by
    by_cases hz : s = 0
    · subst s
      have L := D.shrinking hp hb K bd T T0 e hs
      have R : Tendsto (fun n => T n^(j+1)*err (T n) (e n)-D.modes (T n) (e n))
          atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [Real.norm_eq_abs]
        exact squeeze_zero (fun _ => abs_nonneg _) (fun n => gap _ (T0 n) (e n))
          ((scaled_decay (j+1) hn K).comp Tt)
      simpa only [sub_add_sub_cancel,zero_add] using R.add L
    have sp : 0 < s :=
      (ge_of_tendsto hs (Eventually.of_forall fun n => (hp _).le)).lt_of_ne (Ne.symm hz)
    obtain ⟨d,hd,Hd⟩ := floor (s/2) (half_pos sp)
    have R : Tendsto (fun n => T n^(j+1)*err (T n) (e n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
        ((scaled_decay (j+1) hd K).comp Tt)
      filter_upwards [hs.eventually (le_mem_nhds (half_lt_self sp))] with n hE
      rw [abs_mul,abs_of_nonneg (pow_nonneg (T0 n) _)]
      exact mul_le_mul_of_nonneg_left (Hd _ (T0 n) (e n) hE) (pow_nonneg (T0 n) _)
    have L : Tendsto (fun n => D.model (T n) (e n)) atTop (𝓝 (len (fun _ : ι => 0))) := by
      apply lenLimit
      intro i
      have V : Tendsto (fun n => T n*h (e n)*β i) atTop atTop :=
        (Tt.atTop_mul_pos sp hs).atTop_mul_const (hb i)
      simpa only [zero_mul] using!
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j+1)).comp V).mul (hm i)
    simpa [len] using R.sub L
  have H0 := Hlim.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))
  obtain ⟨n,hn'⟩ := H0.exists
  exact (bad (φ n)).not_ge (le_of_lt hn')

end Slow


/-- Time profile in the fixed eigenbasis of L. -/
def profile {X : Type} (β : ι → ℝ) (j : ℕ) (ψ : X → ι → ℝ)
    (s : ℝ) (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun k => peak (j+1) (s*β k)*ψ x k)

/-- Exact worst-layout limit in the simultaneous-mode case. The patch
measures are normalized restrictions. The spectral identity and small
residual inputs use only static eigenfunctions; the time-dependent
hypotheses are exponential estimates on the orthogonal remainder and
on patches of volume bounded away from zero. -/
theorem spectralLimit {X : Type} [MeasurableSpace X] [Nonempty I]
    (D : Slow I h β j) (hp : ∀ e, 0 < h e) (hb : ∀ k, 0 < β k)
    (K : ℝ) (bd : ∀ E, |h E| ≤ K ∧ ‖D.r E‖ ≤ K ∧ ‖D.c E‖ ≤ K ∧ ‖D.p E‖ ≤ K)
    (err : ℝ → I → ℝ) (ν : ℝ) (hn : 0 < ν)
    (gap : ∀ t ≥ 0, ∀ E, |t^(j+1)*err t E-D.modes t E| ≤
        t^(j+1)*(K*Real.exp (-(t*ν))))
    (floor : ∀ b > 0, ∃ d > 0, ∀ t ≥ 0, ∀ E, b ≤ h E →
      |err t E| ≤ K*Real.exp (-(t*d)))
    (μ : I → Measure X) [∀ E, IsProbabilityMeasure (μ E)] (ψ : X → ι → ℝ)
    (mean : ∀ E k, D.p E k = ∫ x, ψ x k ∂μ E)
    (meas : ∀ s > 0, ∀ E, Integrable (profile β j ψ s) (μ E))
    (τ : ℝ) (x₀ : X) (path : ℝ → I) (ht : 0 < τ)
    (best : ∀ s > 0, ∀ x, ‖profile β j ψ s x‖ ≤ ‖profile β j ψ τ x₀‖)
    (mass : ∀ᶠ t in atTop, t*h (path t) = τ)
    (localize : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ᵐ x ∂μ (path t), ‖profile β j ψ τ x-profile β j ψ τ x₀‖ ≤ ε) :
    Tendsto (fun t => t^(j+1) * ⨆ E, err t E) atTop (𝓝 ‖profile β j ψ τ x₀‖) := by
  refine layoutLimit μ h (j+1) (profile β j ψ) err τ x₀ path hp ht best mass localize meas ?_
  intro ε he
  filter_upwards [D.uniform hp hb K bd err ν hn gap floor ε he,
    eventually_gt_atTop (0:ℝ)] with t hu tp
  intro E
  have H (k : ι) : (∫ x, profile β j ψ (t*h E) x ∂μ E) k =
      peak (j+1) (t*h E*β k)*D.p E k := by
    change (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ) (∫ x, profile β j ψ (t*h E) x ∂μ E) = _
    rw [← (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm
      (meas _ (mul_pos tp (hp E)) E),mean]
    exact integral_const_mul _ _
  simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,H,Slow.model,len] using hu E

/-- Relative compactness of normalized fluctuations promotes the absolute
continuity of the restricted norm at each fixed function to a uniform
small-set bound on the moving modes. -/
theorem restriction {Z : Type} [NormedAddCommGroup Z] (v : I → Z)
    (R : I → Z → ℝ) (contract : ∀ e a b, |R e a - R e b| ≤ ‖a-b‖)
    (compact : IsCompact (closure (range v))) (e : ℕ → I)
    (ac : ∀ a, Tendsto (fun n => R (e n) a) atTop (𝓝 0)) :
    Tendsto (fun n => R (e n) (v (e n))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨a,_,φ,hφ,ha⟩ := compact.tendsto_subseq
    (show ∀ n, v (e (ns n)) ∈ closure (range v) from
      fun n => subset_closure (mem_range_self _))
  let f := e ∘ ns ∘ φ
  have err : Tendsto (fun n => R (f n) (v (f n)) - R (f n) a) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => contract _ _ _)
      (tendsto_iff_norm_sub_tendsto_zero.mp ha)
  have hr : Tendsto (fun n => R (f n) a) atTop (𝓝 0) :=
    (ac a).comp (hns.comp hφ.tendsto_atTop)
  refine ⟨φ,?_⟩
  simpa only [f,Function.comp_apply,sub_add_cancel,zero_add] using err.add hr

theorem residual {x y : ℕ → ℝ} {b K : ℝ} (bound : ∀ n, |x n-b| ≤ K*y n)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto x atTop (𝓝 b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) bound (by simpa using hy.const_mul K)

/-- Build the static spectral hypotheses from elementary Cauchy--Schwarz
bounds and Rellich compactness for v/√h. R is the restricted L² norm. -/
def fromEnergy {Z : Type} [NormedAddCommGroup Z]
    (r : I → ι → ℝ) (c : I → ι → ι → ℝ) (p : I → ι → ℝ)
    (a q : I → ι → ℕ → ℝ)
    (pos : ∀ e i, 0 < r e i)
    (step : ∀ e i k, k < j+1 → a e i k = (h e*r e i)*a e i (k+1) - q e i k)
    (cancel : ∀ e i k, k < j → q e i k = 0)
    (v : I → ι → Z) (R : I → Z → ℝ) (K : ℝ)
    (contract : ∀ e x y, |R e x - R e y| ≤ ‖x-y‖)
    (compact : ∀ i, IsCompact (closure (range (fun e => v e i))))
    (ac : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
      ∀ z, Tendsto (fun n => R (e n) z) atTop (𝓝 0))
    (orth : ∀ e i l, |(∑ k, c e i k*c e l k)-(if i = l then 1 else 0)| ≤ K*h e)
    (test : ∀ e i k, |r e i*c e i k-β k*c e i k| ≤ K*R e (v e i))
    (pair : ∀ e i, |a e i (j+1)| ≤ K*√(h e))
    (last : ∀ e i, |q e i j / h e - ∑ k, β k*c e i k*p e k| ≤ K*R e (v e i)) :
    Slow I h β j where
  r := r
  c := c
  p := p
  a := a
  q := q
  pos := pos
  step := step
  cancel := cancel
  gram e hs i l := residual (K := K) (fun n => orth (e n) i l) hs
  constantTest e hs i k := residual (K := K) (fun n => by simpa only [sub_zero] using test (e n) i k)
    (restriction (fun E => v E i) R contract (compact i) e (ac e hs))
  poiss e hs i := residual (K := K) (fun n => by simpa only [sub_zero] using pair (e n) i)
    (by simpa using hs.sqrt : Tendsto (fun n => √(h (e n))) atTop (𝓝 0))
  patch e hs i := residual (K := K) (fun n => by simpa only [sub_zero] using last (e n) i)
    (restriction (fun E => v E i) R contract (compact i) e (ac e hs))

variable {I X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] {h : I → ℝ} {μ : I → Measure X} {P : ℝ → Y →L[ℝ] Y} {J : X → Y}

/-- Heat response averaged over each patch. K is the truncated mean
propagator; P is the untruncated propagator at the observation time.
The relation integral_eq is Fubini for the free heat response. -/
structure Response (h : I → ℝ) (μ : I → Measure X) (P : ℝ → Y →L[ℝ] Y) (J : X → Y) where
  m : ℝ → I → Y
  f : I → ℝ → Y
  K : ℝ → I → ℝ → Y →L[ℝ] Y
  ρ : Measure ℝ
  g : ℝ → ℝ
  C : ℝ
  c : ℝ
  pos : 0 < c
  a : I → ℝ
  small : ∀ e : ℕ → I, Tendsto (fun n => h (e n)) atTop (𝓝 0) →
    Tendsto (fun n => a (e n)) atTop (𝓝 0)
  decay : Integrable g ρ
  major : ∀ E, ∀ᵐ s ∂ρ, ‖f E s‖ ≤ g s
  int : ∀ E, Integrable (f E) ρ
  jint : ∀ E, Integrable J (μ E)
  integral_eq : ∀ E, (∫ s, f E s ∂ρ) = ∫ x, J x ∂μ E
  conv : ∀ t ≥ 0, ∀ E, Integrable (fun s => K t E s (f E s)) ρ
  bound : ∀ t ≥ 0, ∀ E s, ‖K t E s-P (t*h E)‖ ≤ C
  lip : ∀ t ≥ 0, ∀ E s, s ≤ t → ‖K t E s-P (t*h E)‖ ≤ C*h E*|s|
  forcing : ∀ t ≥ 0, ∀ E,
    ‖m t E - h E • ∫ s, K t E s (f E s) ∂ρ‖ ≤ h E * a E
  mean : ∀ t ≥ 0, ∀ E, ‖m t E‖ ≤ h E * (C * exp (-(t*h E*c)))
  linear : ∀ s ≥ 0, ∀ E, ‖P s (∫ x, J x ∂μ E)‖ ≤ C * exp (-(s*c))

namespace Response

def profile (P : ℝ → Y →L[ℝ] Y) (J : X → Y) (s : ℝ) (x : X) := s • P s (J x)

theorem frozen (D : Response h μ P J)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (time : Tendsto t atTop atTop)
    (e : ℕ → I) (hs : Tendsto (fun n => h (e n)) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ s, D.K (t n) (e n) s (D.f (e n) s) ∂D.ρ) -
      P (t n*h (e n)) (∫ x, J x ∂μ (e n))) atTop (𝓝 0) := by
  simp_rw [← D.integral_eq]
  exact freezeImpulse D.ρ (fun n => D.K (t n) (e n)) (fun n => P (t n*h (e n)))
    (D.f ∘ e) (h ∘ e) t D.C D.g hs time D.decay (fun n => D.major (e n))
    (fun n => D.int (e n)) (fun n => D.conv _ (ht n) (e n))
    (fun n => D.bound _ (ht n) (e n)) (fun n => D.lip _ (ht n) (e n))


theorem splitTime {A : Type} [TopologicalSpace A] {y : ℕ → A} {a : A}
    (u : ℕ → ℝ) (h : ∀ n, 0 ≤ u n)
    (infty : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → Tendsto (u ∘ ns) atTop atTop →
      Tendsto (y ∘ ns) atTop (𝓝 a))
    (finite : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ b, Tendsto (u ∘ ns) atTop (𝓝 b) →
      Tendsto (y ∘ ns) atTop (𝓝 a)) : Tendsto y atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  by_cases H : Tendsto (u ∘ ns) atTop atTop
  · exact ⟨id,infty ns hns H⟩
  rw [tendsto_atTop] at H
  push Not at H
  obtain ⟨B,hB⟩ := H
  have hmem : ∃ᶠ n in atTop, (u ∘ ns) n ∈ Icc 0 B :=
    hB.mono (fun n hn => ⟨h _,hn.le⟩)
  obtain ⟨s,_,φ,hφ,hs⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 B) hmem
  exact ⟨φ,finite (ns ∘ φ) (hns.comp hφ.tendsto_atTop) s hs⟩



theorem average (D : Response h μ P J) (s : ℝ) (E : I) :
    (∫ x, profile P J s x ∂μ E) = s • P s (∫ x, J x ∂μ E) := by
  unfold profile
  rw [integral_smul, (P s).integral_comp_comm (D.jint E)]

theorem vanish (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n => x n * (C * exp (-(x n*c)))) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,pow_one] using! (scaled_decay 1 hc C).comp hx

/-- Uniform approximation of the mean, even along observations whose
rescaled times become unbounded. -/
theorem meanLimit (D : Response h μ P J) (hp : ∀ E, 0 < h E)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (time : Tendsto t atTop atTop)
    (e : ℕ → I) :
    Tendsto (fun n => t n • D.m (t n) (e n) -
      ∫ x, profile P J (t n*h (e n)) x ∂μ (e n)) atTop (𝓝 0) := by
  simp_rw [D.average]
  let u := fun n => t n*h (e n)
  have up (n) : 0 < u n := mul_pos (ht n) (hp _)
  apply splitTime u (fun n => (up n).le)
  · intro ns hns H
    let t := t ∘ ns
    let e := e ∘ ns
    let u := u ∘ ns
    have ht (n) : 0 < t n := ht (ns n)
    have up (n) : 0 < u n := up (ns n)
    have M : Tendsto (fun n => t n • D.m (t n) (e n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ (vanish u H D.pos D.C)
      intro n
      rw [norm_smul,Real.norm_of_nonneg (ht n).le]
      exact (mul_le_mul_of_nonneg_left (D.mean _ (ht n).le (e n)) (ht n).le).trans_eq
        (mul_assoc _ _ _).symm
    have L : Tendsto (fun n => u n • P (u n) (∫ x, J x ∂μ (e n))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ (vanish u H D.pos D.C)
      intro n
      rw [norm_smul,Real.norm_of_nonneg (up n).le]
      exact mul_le_mul_of_nonneg_left (D.linear _ (up n).le (e n)) (up n).le
    simpa only [Function.comp_apply,sub_zero] using! M.sub L
  · intro ns hns b H
    let T := t ∘ ns
    let E := e ∘ ns
    let U := u ∘ ns
    have tt := time.comp hns
    have tn (n) : 0 ≤ T n := (ht (ns n)).le
    have hs : Tendsto (fun n => h (E n)) atTop (𝓝 0) := by
      have HH : Tendsto (fun n => T n*h (E n)) atTop (𝓝 b) := H
      have Ht : Tendsto T atTop atTop := tt
      have hn (n) : T n ≠ 0 := (ht (ns n)).ne'
      simpa only [Pi.div_apply,mul_div_cancel_left₀ _ (hn _)] using HH.div_atTop Ht
    let A := fun n => ∫ s, D.K (T n) (E n) s (D.f (E n) s) ∂D.ρ
    have F : Tendsto (fun n => T n • D.m (T n) (E n) - U n • A n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h0 : Tendsto (fun n => U n * D.a (E n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using H.mul (D.small E hs)
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ h0
      intro n
      change ‖T n • _ - (T n*h (E n)) • A n‖ ≤ T n*h (E n)*_
      rw [mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (tn n),mul_assoc]
      exact mul_le_mul_of_nonneg_left (D.forcing _ (tn n) (E n)) (tn n)
    have G : Tendsto (fun n => A n - P (U n) (∫ x, J x ∂μ (E n))) atTop (𝓝 0) :=
      D.frozen T tn tt E hs
    have Ulim : Tendsto U atTop (𝓝 b) := H
    simpa only [smul_sub,sub_add_sub_cancel,smul_zero,zero_add,Function.comp_apply] using!
      F.add (Ulim.smul G)


omit [CompleteSpace Y] in
theorem fastLimit (D : Response h μ P J) (hp : ∀ E, 0 < h E)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (time : Tendsto t atTop atTop)
    (e : ℕ → I) (aBound : ∀ E, D.a E ≤ D.C) (err : ℝ → I → ℝ)
    (fluct : ∀ t ≥ 0, ∀ E, |err t E - ‖D.m t E‖| ≤
      D.C * exp (-(t*D.c)) + h E * (D.a E * exp (-(t*h E*D.c)))) :
    Tendsto (fun n => t n * (err (t n) (e n)-‖D.m (t n) (e n)‖)) atTop (𝓝 0) := by
  let u := fun n => t n*h (e n)
  have up (n) : 0 < u n := mul_pos (ht n) (hp _)
  have small : Tendsto (fun n => u n * (D.a (e n) * exp (-(u n*D.c)))) atTop (𝓝 0) := by
    apply splitTime u (fun n => (up n).le)
    · intro ns _ H
      have ann (n) : 0 ≤ D.a (e (ns n)) := by
        have h0 := (norm_nonneg _).trans (D.forcing 0 le_rfl (e (ns n)))
        exact nonneg_of_mul_nonneg_right h0 (hp _)
      refine squeeze_zero ?_ ?_ (vanish _ H D.pos D.C)
      · intro n
        exact mul_nonneg (up _).le (mul_nonneg (ann n) (exp_pos _).le)
      · intro n
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (aBound _) (exp_pos _).le) (up _).le
    · intro ns hns b H
      have hs : Tendsto (fun n => h (e (ns n))) atTop (𝓝 0) := by
        have hh : Tendsto (fun n => t (ns n)*h (e (ns n))) atTop (𝓝 b) := H
        have tt : Tendsto (fun n => t (ns n)) atTop atTop := time.comp hns
        simpa only [Pi.div_apply,mul_div_cancel_left₀ _ (ht _).ne'] using hh.div_atTop tt
      simpa only [Function.comp_apply,zero_mul,mul_zero] using!
        H.mul ((D.small (e ∘ ns) hs).mul (H.mul_const D.c).neg.rexp)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have HH := (vanish _ time D.pos D.C).add small
  rw [zero_add] at HH
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ HH
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (ht n)]
  simpa only [u,mul_add,mul_assoc] using
    mul_le_mul_of_nonneg_left (fluct _ (ht n).le (e n)) (ht n).le


/-- Nonlinear impulse law in norm. Bounds are global envelopes obtained
by increasing C on macroscopic patches, where the semigroup has a
positive floor. -/
theorem impulseLimit [Nonempty I] [∀ E, IsProbabilityMeasure (μ E)]
    (D : Response h μ P J) (hp : ∀ E, 0 < h E)
    (aBound : ∀ E, D.a E ≤ D.C) (err : ℝ → I → ℝ)
    (fluct : ∀ t ≥ 0, ∀ E, |err t E - ‖D.m t E‖| ≤
      D.C * exp (-(t*D.c)) + h E * (D.a E * exp (-(t*h E*D.c))))
    (τ : ℝ) (x₀ : X) (path : ℝ → I) (ht : 0 < τ)
    (best : ∀ s > 0, ∀ x, ‖profile P J s x‖ ≤ ‖profile P J τ x₀‖)
    (mass : ∀ᶠ t in atTop, t*h (path t) = τ)
    (localize : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ᵐ x ∂μ (path t), ‖profile P J τ x-profile P J τ x₀‖ ≤ ε) :
    Tendsto (fun t => t * ⨆ E, err t E) atTop (𝓝 ‖profile P J τ x₀‖) := by
  suffices H : ∀ ε > 0, ∀ᶠ t in atTop, ∀ E,
      |t * err t E - ‖∫ x, profile P J (t*h E) x ∂μ E‖| ≤ ε by
    simpa only [pow_one] using layoutLimit μ h 1 (profile P J) err τ x₀ path hp ht
      best mass localize (fun s _ E => ((P s).integrable_comp (D.jint E)).smul s)
      (by simpa only [pow_one] using H)
  intro ε he
  rw [eventually_atTop]
  by_contra! fail
  choose t ht' e bad using fun n : ℕ => fail ((n:ℝ)+1)
  have tp (n) : 0 < t n := lt_of_lt_of_le (by positivity) (ht' n)
  have time : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (ht' n)) tendsto_natCast_atTop_atTop
  have fast := D.fastLimit hp t tp time e aBound err fluct
  have slow := (D.meanLimit hp t tp time e).norm
  rw [norm_zero] at slow
  obtain ⟨n,hf,hs⟩ := ((fast.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < ε/2 by simpa using half_pos he))).and
      (slow.eventually (gt_mem_nhds (half_pos he)))).exists
  have L := (abs_norm_sub_norm_le _ _).trans_lt hs
  rw [norm_smul,Real.norm_of_nonneg (tp n).le] at L
  rw [mul_sub] at hf
  have H := (abs_add_le _ _).trans_lt (add_lt_add hf L)
  rw [sub_add_sub_cancel,add_halves] at H
  exact (bad n).not_ge H.le

end Response


/-- For a rank-one loss whose reaction direction meets each group,
choose data on a common nonconstant heat eigenfunction realizing any
prescribed vector of the first n moments. Weighting the amplitudes
by the nonzero reaction coefficients is invertible. -/
theorem prescribe {n : ℕ} (d w b : Fin n → ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < d i) (hw : ∀ i, w i ≠ 0) :
    ∃ a : Fin n → ℝ, ∀ k : Fin n, ∑ i, (w i*a i)/d i^(k.val+1) = b k := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun := fun a k => ∑ i, (w i*a i)/d i^(k.val+1)
    map_add' := by
      intro a c
      ext k
      simp only [Pi.add_apply,mul_add,add_div,Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      ext k
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring }
  have inj : Function.Injective L := by
    intro a a' h
    have ha : L (a-a') = 0 := by rw [map_sub,h,sub_self]
    have hc := groupedCancellation d hd hp (fun i (_ : Unit) => w i*((a-a') i))
      (fun k _ => congrFun ha k)
    exact sub_eq_zero.mp (funext fun i => (mul_eq_zero.mp (hc i ())).resolve_left (hw i))
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj b
  exact ⟨a,fun k => congrFun ha k⟩

theorem attainable {n : ℕ} (d w : Fin n → ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < d i) (hw : ∀ i, w i ≠ 0)
    (j : Fin n) :
    ∃ a : Fin n → ℝ, (∀ k : Fin n, k < j → ∑ i, (w i*a i)/d i^(k.val+1) = 0) ∧
      ∑ i, (w i*a i)/d i^(j.val+1) = 1 := by
  obtain ⟨a,ha⟩ := prescribe d w (fun k => if k = j then 1 else 0) hd hp hw
  exact ⟨a,fun k hk => (ha k).trans (ite_eq_right hk.ne), (ha j).trans (ite_eq_left rfl)⟩


omit [CompleteSpace Y] in
/-- Integrating a pointwise Duhamel defect. The two nonnegative kernels
are the free transient and the slow exponential multiplied by patch
volume. Their masses stay bounded on the whole half-line. Thus the
outer h from the mean equation gains an extra factor ε+h. -/
theorem Response.forcingEstimate {ρ : Measure ℝ} {p q : ℝ → ℝ} {f g : ℝ → Y}
    {h ε C : ℝ} (hp : Integrable p ρ) (hq : Integrable q ρ)
    (mp : (∫ s, p s ∂ρ) ≤ C) (mq : (∫ s, q s ∂ρ) ≤ C)
    (hh : 0 ≤ h) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    (dom : ∀ᵐ s ∂ρ, ‖f s-g s‖ ≤ C*(ε+h)*(p s+q s)) :
    ‖h • (∫ s, f s ∂ρ) - h • (∫ s, g s ∂ρ)‖ ≤ h * (C*(ε+h)*(C+C)) := by
  rw [← smul_sub,← integral_sub hf hg,norm_smul,Real.norm_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  have H : (∫ s, ‖f s-g s‖ ∂ρ) ≤ ∫ s, C*(ε+h)*(p s+q s) ∂ρ :=
    integral_mono_ae (hf.sub hg).norm ((hp.add hq).const_mul _) dom
  rw [integral_const_mul,integral_add hp hq] at H
  exact (norm_integral_le_integral_norm _).trans
    (H.trans (mul_le_mul_of_nonneg_left (add_le_add mp mq) (by positivity)))

/-- The slow-weighted feedback calculation yields the mean and fluctuation
bounds on any time interval for which the local estimates hold. -/
theorem Response.envelopes {W M h δ D ε η p q m w : ℝ}
    (hn : 0 ≤ M) (hd : 0 ≤ D) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (small : 2*D*ε + η ≤ 1/2)
    (fast : W ≤ ε*(W+M)) (slow : M ≤ h*δ+D*W+η*M)
    (hq : 0 ≤ q) (hu : m ≤ M*q) (hv : w ≤ δ*p+W*q) :
    m ≤ h*(2*δ*q) ∧ w ≤ δ*p+h*(4*ε*δ*q) := by
  obtain ⟨hm,hw⟩ := meanFeedback hn hd he hs small fast slow
  constructor
  · exact hu.trans ((mul_le_mul_of_nonneg_right hm hq).trans_eq (by ring))
  · have H := mul_le_mul_of_nonneg_right hw hq
    exact hv.trans ((add_le_add le_rfl H).trans_eq (by ring))

end SpatialMemory.Strength.Multi
end
