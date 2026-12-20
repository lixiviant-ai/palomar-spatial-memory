module
public import SpatialMemory.Strengthened
@[expose] public section
namespace SpatialMemory.Strength.Resident
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {Ω X Y Z : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Construct the Moore–Penrose inverse by lifting the range projection,
    then removing the component in the kernel. -/
theorem inverse_exists (N : Y →ₗ[ℝ] Z) :
    ∃ A : Z →ₗ[ℝ] Y, (∀ z, N (A z) = (LinearMap.range N).starProjection z) ∧
      (∀ y, A (N y) = (LinearMap.ker N)ᗮ.starProjection y) ∧
      (∀ z, A z ∈ (LinearMap.ker N)ᗮ) := by
  obtain ⟨g,hg⟩ := N.rangeRestrict.exists_rightInverse_of_surjective N.range_rangeRestrict
  let K := LinearMap.ker N
  let R := LinearMap.range N
  let L := g.comp R.orthogonalProjectionOnto.toLinearMap
  have hL (z : Z) : N (L z) = R.starProjection z :=
    congrArg Subtype.val (LinearMap.congr_fun hg (R.orthogonalProjectionOnto z))
  refine ⟨Kᗮ.starProjection.toLinearMap.comp L,?_,?_,fun z => Kᗮ.starProjection_apply_mem (L z)⟩
  · intro z
    change N (Kᗮ.starProjection (L z)) = _
    rw [Submodule.starProjection_orthogonal_val,map_sub]
    have h0 : N (K.starProjection (L z)) = 0 := K.starProjection_apply_mem _
    exact (congrArg (N (L z) - ·) h0).trans ((sub_zero _).trans (hL z))
  intro y
  change Kᗮ.starProjection (L (N y)) = Kᗮ.starProjection y
  have h : L (N y)-y ∈ K := by
    change N _ = 0
    rw [map_sub,hL,R.starProjection_eq_self_iff.mpr ⟨y,rfl⟩,sub_self]
  have h' : Kᗮ.starProjection (L (N y)-y) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,K.starProjection_eq_self_iff.mpr h,sub_self]
  rw [map_sub] at h'
  exact sub_eq_zero.mp h'

def pinv (N : Y →ₗ[ℝ] Z) := (inverse_exists N).choose

theorem N_pinv (N : Y →ₗ[ℝ] Z) (z : Z) :
    N (pinv N z) = (LinearMap.range N).starProjection z :=
  (inverse_exists N).choose_spec.1 z

theorem pinv_N (N : Y →ₗ[ℝ] Z) (y : Y) :
    pinv N (N y) = (LinearMap.ker N)ᗮ.starProjection y :=
  (inverse_exists N).choose_spec.2.1 y

/-- Orthogonal residual after least squares adjustment of the residents. -/
def residual (N : Y →ₗ[ℝ] Z) : Z →ₗ[ℝ] Z :=
  LinearMap.id - N.comp (pinv N)

theorem residual_apply (N : Y →ₗ[ℝ] Z) (z : Z) :
    residual N z = z-N (pinv N z) := rfl

theorem residual_N (N : Y →ₗ[ℝ] Z) (y : Y) : residual N (N y) = 0 := by
  rw [residual_apply,N_pinv,(LinearMap.range N).starProjection_eq_self_iff.mpr ⟨y,rfl⟩,sub_self]

theorem residual_orth (N : Y →ₗ[ℝ] Z) (z : Z) :
    residual N z = (LinearMap.range N)ᗮ.starProjection z := by
  rw [residual_apply,N_pinv,Submodule.starProjection_orthogonal_val]

theorem residual_le (N : Y →ₗ[ℝ] Z) (z : Z) : ‖residual N z‖ ≤ ‖z‖ := by
  rw [residual_orth]
  exact Submodule.norm_starProjection_apply_le _ _

theorem least_squares (N : Y →ₗ[ℝ] Z) (z : Z) (y : Y) :
    ‖residual N z‖ ≤ ‖z+N y‖ := by
  have h := residual_le N (z+N y)
  rwa [map_add,residual_N,add_zero] at h

/-- Constant mobile vectors admitting pointwise resident lifts a.e. -/
def compatible (μ : Measure Ω) (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z) :
    Submodule ℝ X where
  carrier := {b | ∀ᵐ x ∂μ, residual (N x) (F x b) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    simp only [mem_ofPred_eq] at hb hc ⊢
    filter_upwards [hb,hc] with x h k
    rw [map_add,map_add,h,k,add_zero]
  smul_mem' := by
    intro r b hb
    simp only [mem_ofPred_eq] at hb ⊢
    filter_upwards [hb] with x h
    rw [map_smul,map_smul,h,smul_zero]

theorem compatible_iff {μ : Measure Ω} {F : Ω → X →ₗ[ℝ] Z} {N : Ω → Y →ₗ[ℝ] Z} {b : X} :
    b ∈ compatible μ F N ↔ ∀ᵐ x ∂μ, F x b ∈ LinearMap.range (N x) := by
  change (∀ᵐ x ∂μ, residual (N x) (F x b) = 0) ↔ _
  exact eventually_congr (Eventually.of_forall fun x => by
    rw [residual_apply,sub_eq_zero,eq_comm,N_pinv,Submodule.starProjection_eq_self_iff])

variable [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]

/-- Classical data. No bound on the Moore–Penrose inverse is imposed. -/
structure Regular (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  mF : ∀ b, Measurable (fun x => F x b)
  mN : ∀ y : Ω → Y, Measurable y → Measurable (fun x => N x (y x))
  bF : ∀ x b, ‖F x b‖ ≤ B*‖b‖
  bN : ∀ x y, ‖N x y‖ ≤ B*‖y‖

/-- s is a uniform upper bound on the inverse squared local singular value. -/
def Local (μ : Measure Ω) (N : Ω → Y →ₗ[ℝ] Z) (s : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∀ y ∈ (LinearMap.ker (N x))ᗮ, ‖y‖^2 ≤ s*‖N x y‖^2

/-- g bounds the inverse reduced mobile Rayleigh quotient. -/
def Reduced (μ : Measure Ω) (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z) (g : ℝ) : Prop :=
  ∀ b ∈ (compatible μ F N)ᗮ, ‖b‖^2 ≤ g*∫ x, ‖residual (N x) (F x b)‖^2 ∂μ

/-- Approximation by the exact joint kernel on bounded perturbations. -/
def Joint (μ : Measure Ω) (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z) (C : ℝ) : Prop :=
  ∀ (b : X) (y : Ω → Y), Measurable y → (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) →
    ∃ (d : X) (w : Ω → Y), Measurable w ∧ (∀ᵐ x ∂μ, F x d+N x (w x) = 0) ∧
      Integrable (fun x => ‖y x-w x‖^2) μ ∧
      ‖b-d‖^2 + (∫ x, ‖y x-w x‖^2 ∂μ) ≤ C*∫ x, ‖F x b+N x (y x)‖^2 ∂μ

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
variable
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → X →ₗ[ℝ] Z} {N : Ω → Y →ₗ[ℝ] Z} {B s g C : ℝ}

omit [MeasurableSpace Z] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace Z] [FiniteDimensional ℝ Z] in
theorem pinv_mem (N : Y →ₗ[ℝ] Z) (z : Z) : pinv N z ∈ (LinearMap.ker N)ᗮ :=
  (inverse_exists N).choose_spec.2.2 z

omit [MeasurableSpace Z] [MeasurableSpace Y] [BorelSpace Y] [BorelSpace Z] in
/-- A near minimizer of the Tikhonov functional approximates the
    minimum-norm least-squares lift. The constant is pointwise in N. -/
theorem approximation (N : Y →ₗ[ℝ] Z) (z : Z) (y : Y)
    {a : ℝ} (ha : 0 < a) (h : a*‖z-N y‖^2+‖y‖^2 ≤
      a*‖z-N (pinv N z)‖^2+‖pinv N z‖^2+1/a) :
    ‖y-pinv N z‖^2 ≤ 1/a*(1+(‖(pinv N).toContinuousLinearMap‖*‖pinv N z‖)^2) := by
  let u := pinv N z
  let A := (pinv N).toContinuousLinearMap
  have orth : inner ℝ (z-N u) (N (y-u)) = 0 := by
    unfold u
    rw [N_pinv N z]
    exact (LinearMap.range N).starProjection_inner_eq_zero _ _ ⟨_,rfl⟩
  have sq : ‖z-N y‖^2 = ‖z-N u‖^2 + ‖N (y-u)‖^2 := by
    rw [show z-N y = (z-N u)-N (y-u) by rw [map_sub]; abel,norm_sub_sq_real,orth]
    ring
  have hs : a*‖N (y-u)‖^2 + ‖y‖^2 ≤ ‖u‖^2+1/a := by
    rw [sq] at h
    change a*(_+_)+‖y‖^2 ≤ a*‖z-N u‖^2+‖u‖^2+1/a at h
    linarith only [h]
  have inner_le : inner ℝ (u-y) u ≤ ‖N (y-u)‖*(‖A‖*‖u‖) := by
    have hh := (LinearMap.ker N)ᗮ.starProjection_inner_eq_zero (u-y) u (pinv_mem N z)
    rw [inner_sub_left,sub_eq_zero,← pinv_N] at hh
    rw [hh]
    apply (real_inner_le_norm _ _).trans
    have le := mul_le_mul_of_nonneg_right (A.le_opNorm (N (u-y))) (norm_nonneg u)
    rw [show ‖N (u-y)‖ = ‖N (y-u)‖ by rw [map_sub,map_sub,norm_sub_rev]] at le
    rw [show ‖N (y-u)‖*(‖A‖*‖u‖) = ‖A‖*‖N (y-u)‖*‖u‖ by ring]
    exact le
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at inner_le
  have young : 2*‖N (y-u)‖*(‖A‖*‖u‖) ≤ a*‖N (y-u)‖^2 + 1/a*(‖A‖*‖u‖)^2 := by
    have b := sq_nonneg (a*‖N (y-u)‖-‖A‖*‖u‖)
    field_simp
    linarith only [b]
  change ‖y-u‖^2 ≤ 1/a*(1+(‖A‖*‖u‖)^2)
  rw [norm_sub_sq_real]
  linarith only [inner_le,young,hs]

/-- Measurable finite-dimensional operator fields have measurable
    least-squares lifts even at rank changes. Pick near minimizers from
    a fixed countable dense set, then take the pointwise limit. -/
theorem pinv_measurable {N : Ω → Y →ₗ[ℝ] Z}
    (mN : ∀ y : Ω → Y, Measurable y → Measurable (fun x => N x (y x)))
    (z : Ω → Z) (mz : Measurable z) :
    Measurable (fun x => pinv (N x) (z x)) := by
  classical
  let D := TopologicalSpace.denseSeq Y
  let f := fun (n : ℕ) x y => ((n:ℝ)+1)*‖z x-N x y‖^2+‖y‖^2
  let p := fun n x j => ∀ i, f n x (D j) ≤ f n x (D i) + 1/((n:ℝ)+1)
  have ex (n : ℕ) (x : Ω) : ∃ j, p n x j := by
    have bd : BddBelow (range (fun i => f n x (D i))) := by
      refine ⟨0,?_⟩
      rintro _ ⟨i,rfl⟩
      unfold f
      positivity
    obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt
      (show (⨅ i, f n x (D i)) < (⨅ i, f n x (D i)) + 1/((n:ℝ)+1) by
        exact lt_add_of_pos_right _ (by positivity))
    exact ⟨j,fun i => hj.le.trans (add_le_add_left (ciInf_le bd i) _)⟩
  let y := fun n x => D (Nat.find (ex n x))
  have my (n : ℕ) : Measurable (y n) := by
    have mf (i) : Measurable (fun x => f n x (D i)) :=
      (measurable_const.mul ((mz.sub (mN (fun _ => D i) measurable_const)).norm.pow_const 2)).add
        measurable_const
    have mp (j) : MeasurableSet {x | p n x j} := by
      simp only [p,ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (mf j) ((mf i).add measurable_const)
    exact (measurable_of_countable D).comp (measurable_find (ex n) mp)
  apply measurable_of_tendsto_metrizable my
  rw [tendsto_pi_nhds]
  intro x
  let u := pinv (N x) (z x)
  have h (n : ℕ) : f n x (y n x) ≤ f n x u + 1/((n:ℝ)+1) := by
    refine (TopologicalSpace.denseRange_denseSeq Y).induction_on
      (p := fun v => f n x (y n x) ≤ f n x v + 1/((n:ℝ)+1)) u ?_ (Nat.find_spec (ex n x))
    have hN := (N x).continuous_of_finiteDimensional
    unfold f
    exact isClosed_le continuous_const
      (((continuous_const.mul ((continuous_const.sub hN).norm.pow 2)).add
        (continuous_norm.pow 2)).add continuous_const)
  let K := 1+(‖(pinv (N x)).toContinuousLinearMap‖*‖u‖)^2
  have conv : Tendsto (fun n => ‖y n x-u‖^2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)*K) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => sq_nonneg _) (fun n => approximation (N x) (z x) (y n x)
        (a := (n:ℝ)+1) (by positivity) (h n))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using conv.sqrt

omit [FiniteDimensional ℝ X] in
theorem Regular.mA (R : Regular F N B) :
    ∀ z : Ω → Z, Measurable z → Measurable (fun x => pinv (N x) (z x)) :=
  pinv_measurable R.mN

omit [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem sq_triangle (a b : Z) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
  linarith [sq_nonneg (‖a‖-‖b‖)]

/-- The two tests provide a joint kernel correction. First correct the
    mobile mean by the reduced test, then solve exactly for the resident
    correction and use the local test to bound its cost. -/
theorem sufficient (R : Regular F N B) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (L : Local μ N s) (G : Reduced μ F N g) :
    Joint μ F N (g+2*s*(1+B^2*g)) := by
  intro b y hy hyb
  obtain ⟨M,hM⟩ := hyb
  let K := compatible μ F N
  let d := K.starProjection b
  let z := fun x => F x b + N x (y x)
  let w := fun x => y x-pinv (N x) (F x d+N x (y x))
  have mw : Measurable w := hy.sub (R.mA _ ((R.mF d).add (R.mN y hy)))
  have hd : ∀ᵐ x ∂μ, residual (N x) (F x d) = 0 := K.starProjection_apply_mem b
  have ex : ∀ᵐ x ∂μ, F x d+N x (w x) = 0 := by
    filter_upwards [hd] with x hx
    have h : residual (N x) (F x d+N x (y x)) = 0 := by
      rw [map_add,hx,residual_N,add_zero]
    unfold w
    rw [map_sub,← add_sub_assoc]
    exact h
  refine ⟨d,w,mw,ex,?_⟩
  have Iz : Integrable (fun x => ‖z x‖^2) μ := by
    apply (integrable_const ((B*‖b‖+B*M)^2)).mono_nonneg
    · exact (((R.mF b).add (R.mN y hy)).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => sq_nonneg _
    exact Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add (R.bF x b)
        ((R.bN x (y x)).trans (mul_le_mul_of_nonneg_left (hM x) R.nonneg)))) 2
  let r := fun x => residual (N x) (F x (b-d))
  have lr : ∀ᵐ x ∂μ, ‖r x‖^2 ≤ ‖z x‖^2 := by
    filter_upwards [hd] with x hx
    unfold r
    rw [map_sub,map_sub,hx,sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (least_squares _ _ _) 2
  have Ir : Integrable (fun x => ‖r x‖^2) μ := by
    apply Iz.mono_nonneg _ (Eventually.of_forall fun _ => sq_nonneg _) lr
    exact (((R.mF (b-d)).sub (R.mN _ (R.mA _ (R.mF (b-d))))).norm.pow_const 2).aestronglyMeasurable
  have db : ‖b-d‖^2 ≤ g*∫ x, ‖z x‖^2 ∂μ :=
    (G _ (K.sub_starProjection_mem_orthogonal b)).trans
      (mul_le_mul_of_nonneg_left (integral_mono_ae Ir Iz lr) hg)
  have cost : ∀ᵐ x ∂μ, ‖y x-w x‖^2 ≤ 2*s*(‖z x‖^2+B^2*‖b-d‖^2) := by
    filter_upwards [L,ex] with x lx hx
    have hz : N x (y x-w x) = z x-F x (b-d) := by
      unfold z
      rw [map_sub,map_sub (F x),eq_neg_of_add_eq_zero_right hx]
      abel
    have orth : y x-w x ∈ (LinearMap.ker (N x))ᗮ := by
      have h : N x (y x-w x) = F x d+N x (y x) := by
        rw [map_sub,eq_neg_of_add_eq_zero_right hx]
        abel
      have h' := pinv_N (N x) (y x-w x)
      rw [h] at h'
      rw [show y x-w x = pinv (N x) (F x d+N x (y x)) by unfold w; abel,h']
      exact Submodule.starProjection_apply_mem _ _
    apply (lx _ orth).trans
    rw [hz]
    have h := pow_le_pow_left₀ (norm_nonneg _) (R.bF x (b-d)) 2
    rw [mul_pow] at h
    have h' : ‖z x-F x (b-d)‖^2 ≤ 2*(‖z x‖^2+B^2*‖b-d‖^2) := by
      linarith only [h,sq_triangle (z x) (F x (b-d))]
    exact (mul_le_mul_of_nonneg_left h' hs).trans_eq (by ring)
  have I := (Iz.add (integrable_const (B^2*‖b-d‖^2))).const_mul (2*s)
  have Iw : Integrable (fun x => ‖y x-w x‖^2) μ :=
    I.mono_nonneg ((hy.sub mw).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) cost
  refine ⟨Iw,?_⟩
  have h := integral_mono_ae Iw I cost
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add Iz (integrable_const _),integral_const,
    probReal_univ,one_smul] at h
  change ‖b-d‖^2 + (∫ x, ‖y x-w x‖^2 ∂μ) ≤ (g+2*s*(1+B^2*g))*∫ x, ‖z x‖^2 ∂μ
  linarith only [h,db,mul_le_mul_of_nonneg_left db (show 0 ≤ 2*s*B^2 by positivity)]

/-- Bounded perturbations suffice even when the least-squares lift may be
    unbounded. Set the lift to zero above level n, then pass to the limit. -/
theorem necessary_reduced (R : Regular F N B) (H : Joint μ F N C) :
    Reduced μ F N C := by
  classical
  intro b hb
  let u := fun x => pinv (N x) (F x b)
  let E := fun n : ℕ => {x | ‖u x‖ ≤ n}
  let y := fun n : ℕ => (E n).indicator (fun x => -u x)
  let z := fun (n : ℕ) x => ‖F x b+N x (y n x)‖^2
  have mu : Measurable u := R.mA _ (R.mF b)
  have my (n : ℕ) : Measurable (y n) :=
    mu.neg.indicator (measurableSet_le mu.norm measurable_const)
  have bd (n : ℕ) : ∀ x, ‖y n x‖ ≤ (n:ℝ) := by
    intro x
    by_cases hx : x ∈ E n
    · rw [show y n x = -u x from indicator_of_mem hx _,norm_neg]
      exact hx
    rw [show y n x = 0 from indicator_of_notMem hx _,norm_zero]
    positivity
  have low (n : ℕ) : ‖b‖^2 ≤ C*∫ x, z n x ∂μ := by
    obtain ⟨d,w,_,hd,_,cost⟩ := H b (y n) (my n) ⟨n,bd n⟩
    have h : d ∈ compatible μ F N := by
      apply compatible_iff.mpr
      filter_upwards [hd] with x hx
      exact ⟨-w x, by rw [map_neg,eq_neg_of_add_eq_zero_right hx,neg_neg]⟩
    have hd' : ‖b‖ ≤ ‖b-d‖ := by
      have h' := (compatible μ F N)ᗮ.norm_starProjection_apply_le (b-d)
      rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hb,
        Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr h,
        sub_self,sub_zero] at h'
      exact h'
    exact (pow_le_pow_left₀ (norm_nonneg _) hd' 2).trans
      ((le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans cost)
  have eq (n : ℕ) (x) (hx : x ∈ E n) : z n x = ‖residual (N x) (F x b)‖^2 := by
    unfold z
    rw [show y n x = -u x from indicator_of_mem hx _,map_neg,← sub_eq_add_neg]
    rfl
  have lim : Tendsto (fun n => ∫ x, z n x ∂μ) atTop
      (𝓝 (∫ x, ‖residual (N x) (F x b)‖^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (B*‖b‖)^2)
    · exact fun n => (((R.mF b).add (R.mN _ (my n))).norm.pow_const 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro x
      change ‖z n x‖ ≤ _
      rw [Real.norm_of_nonneg (show 0 ≤ z n x from sq_nonneg _)]
      by_cases hx : x ∈ E n
      · rw [eq n x hx]
        exact pow_le_pow_left₀ (norm_nonneg _) ((residual_le _ _).trans (R.bF x b)) 2
      unfold z
      rw [show y n x = 0 from indicator_of_notMem hx _,map_zero,add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (R.bF x b) 2
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖u x‖)] with n hn
    exact (eq n x hn).symm
  exact ge_of_tendsto (lim.const_mul C) (Eventually.of_forall low)

/-- Arbitrarily small positive subsets, as on a nonatomic spatial domain. -/
def SmallSets (μ : Measure Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → 0 < μ E → ∀ M : ℝ,
    ∃ S : Set Ω, MeasurableSet S ∧ S ⊆ E ∧ 0 < μ S ∧ μ.real S * M^2 ≤ 1

omit [FiniteDimensional ℝ X] in
/-- A localized resident test cannot hide in the space of exact lifts.
    On its support S, let M bound the local minimum-norm lift operator.
    Choosing μ(S)M² ≤ 1 pays for the lift using the constant mobile cost. -/
theorem small_test (R : Regular F N B) (H : Joint μ F N C) (y : Y)
    (S : Set Ω) (hS : MeasurableSet S) (pos : 0 < μ S)
    (M : ℝ) (small : μ.real S * M^2 ≤ 1)
    (lift : ∀ x ∈ S, ∀ b, ‖pinv (N x) (F x b)‖ ≤ M*‖b‖)
    (bad : ∀ x ∈ S, 2*C*‖N x y‖^2 < ‖pinv (N x) (N x y)‖^2) : False := by
  classical
  let v := S.indicator (fun _ => y)
  have mv : Measurable v := measurable_const.indicator hS
  have bv : ∀ x, ‖v x‖ ≤ ‖y‖ := by
    intro x
    by_cases hx : x ∈ S
    · rw [show v x = y from indicator_of_mem hx _]
    rw [show v x = 0 from indicator_of_notMem hx _,norm_zero]
    exact norm_nonneg _
  obtain ⟨d,w,_,hw,Iw,cost⟩ := H 0 v mv ⟨‖y‖,bv⟩
  simp only [zero_sub,norm_neg,map_zero,zero_add] at cost
  let z := fun x => N x (v x)
  have mz : Measurable z := R.mN _ mv
  have Iz : Integrable (fun x => ‖z x‖^2) μ := by
    apply (integrable_const ((B*‖y‖)^2)).mono_nonneg (mz.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
      ((R.bN x _).trans (mul_le_mul_of_nonneg_left (bv x) R.nonneg)) 2
  let P := fun x => ‖pinv (N x) (z x)‖^2
  let L := S.indicator (fun _ => (M*‖d‖)^2)
  have IL : Integrable L μ := (integrable_const _).indicator hS
  have cap : (∫ x, L x ∂μ) ≤ ‖d‖^2 := by
    unfold L
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_pow,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) small
  have pc : ∀ᵐ x ∂μ, P x ≤ 2*(‖v x-w x‖^2+L x) := by
    filter_upwards [hw] with x hx
    by_cases hs : x ∈ S
    · have eq : pinv (N x) (z x) =
          (LinearMap.ker (N x))ᗮ.starProjection (v x-w x) - pinv (N x) (F x d) := by
        rw [← pinv_N,map_sub,eq_neg_of_add_eq_zero_right hx,sub_neg_eq_add,map_add,add_sub_cancel_right]
      unfold P L
      rw [eq,indicator_of_mem hs]
      apply (sq_triangle _ _).trans
      exact mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (lift x hs d) 2)) (by norm_num)
    unfold P L z
    rw [show v x = 0 from indicator_of_notMem hs _,map_zero,map_zero,norm_zero,
      indicator_of_notMem hs]
    nlinarith [sq_nonneg ‖(0:Y)-w x‖]
  have IP : Integrable P μ := by
    apply ((Iw.add IL).const_mul 2).mono_nonneg
      ((R.mA _ mz).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) pc
  have upper := integral_mono_ae IP ((Iw.add IL).const_mul 2) pc
  simp only [Pi.add_apply] at upper
  rw [integral_const_mul,integral_add Iw IL] at upper
  let D := fun x => P x-2*C*‖z x‖^2
  have pd (x) (hx : x ∈ S) : 0 < D x := by
    unfold D P z
    rw [show v x = y from indicator_of_mem hx _]
    exact sub_pos.mpr (bad x hx)
  have nd : 0 ≤ D := by
    intro x
    by_cases hx : x ∈ S
    · exact (pd x hx).le
    change (0:ℝ) ≤ D x
    unfold D P z
    rw [show v x = 0 from indicator_of_notMem hx _,map_zero,map_zero,norm_zero]
    norm_num
  have ns : 0 < μ (Function.support D) :=
    pos.trans_le (measure_mono fun x hx => (pd x hx).ne')
  have strict := (integral_pos_iff_support_of_nonneg nd (IP.sub (Iz.const_mul (2*C)))).mpr ns
  unfold D at strict
  rw [integral_sub IP (Iz.const_mul (2*C)),integral_const_mul] at strict
  change ‖d‖^2 + (∫ x, ‖v x-w x‖^2 ∂μ) ≤ C*∫ x, ‖z x‖^2 ∂μ at cost
  linarith only [strict,upper,cap,cost]

/-- Countably many fixed directions detect every bad singular value.
    A second countable exhaustion localizes where the lift norm is finite,
    without any uniform estimate on that norm. -/
theorem necessary_local (R : Regular F N B) (H : Joint μ F N C) (small : SmallSets μ) :
    Local μ N (2*C) := by
  let U := TopologicalSpace.denseSeq X
  let V := TopologicalSpace.denseSeq Y
  let cover := fun n : ℕ => ⋂ i : ℕ, {x | ‖pinv (N x) (F x (U i))‖ ≤ (n:ℝ)*‖U i‖}
  have mc (n : ℕ) : MeasurableSet (cover n) :=
    MeasurableSet.iInter fun i =>
      measurableSet_le (R.mA _ (R.mF (U i))).norm measurable_const
  have bd (n : ℕ) (x) (hx : x ∈ cover n) (b : X) :
      ‖pinv (N x) (F x b)‖ ≤ (n:ℝ)*‖b‖ := by
    refine (TopologicalSpace.denseRange_denseSeq X).induction_on
      (p := fun d => ‖pinv (N x) (F x d)‖ ≤ (n:ℝ)*‖d‖) b ?_ (fun i => mem_iInter.mp hx i)
    exact isClosed_le (((pinv (N x)).continuous_of_finiteDimensional.comp
      (F x).continuous_of_finiteDimensional).norm) (continuous_const.mul continuous_norm)
  have covers (x) : ∃ n, x ∈ cover n := by
    let A := ((pinv (N x)).comp (F x)).toContinuousLinearMap
    obtain ⟨n,hn⟩ := exists_nat_ge ‖A‖
    exact ⟨n,mem_iInter.mpr fun i => (A.le_opNorm (U i)).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))⟩
  have fix (y : Y) (n : ℕ) : ∀ᵐ x ∂μ, x ∈ cover n →
      ‖pinv (N x) (N x y)‖^2 ≤ 2*C*‖N x y‖^2 := by
    let E := cover n ∩ {x | 2*C*‖N x y‖^2 < ‖pinv (N x) (N x y)‖^2}
    have m := R.mN (fun _ => y) measurable_const
    have me : MeasurableSet E := (mc n).inter (measurableSet_lt
      (measurable_const.mul (m.norm.pow_const 2)) ((R.mA _ m).norm.pow_const 2))
    have z : μ E = 0 := by
      by_contra hz
      obtain ⟨S,hS,sub,pos,cap⟩ := small E me (pos_of_ne_zero hz) n
      exact small_test R H y S hS pos n cap (fun x hx => bd n x (sub hx).1)
        (fun _ hx => (sub hx).2)
    filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ E} = 0 by simpa using z)] with x hx h
    exact le_of_not_gt fun hgt => hx ⟨h,hgt⟩
  have all := ae_all_iff.mpr fun i => ae_all_iff.mpr (fix (V i))
  filter_upwards [all] with x hx
  obtain ⟨n,hn⟩ := covers x
  intro y hy
  have h : ‖pinv (N x) (N x y)‖^2 ≤ 2*C*‖N x y‖^2 := by
    refine (TopologicalSpace.denseRange_denseSeq Y).induction_on
      (p := fun z => ‖pinv (N x) (N x z)‖^2 ≤ 2*C*‖N x z‖^2) y ?_ (fun i => hx i n hn)
    have hN := (N x).continuous_of_finiteDimensional
    exact isClosed_le (((pinv (N x)).continuous_of_finiteDimensional.comp hN).norm.pow 2)
      (continuous_const.mul (hN.norm.pow 2))
  rwa [pinv_N,Submodule.starProjection_eq_self_iff.mpr hy] at h

/-- Matrix characterization with constants uniform over the entire family.
    Local and reduced tests are formulated homogeneously, so a zero-rank
    resident matrix or a vacuous mobile test needs no special convention. -/
theorem uniform_iff {ι : Type} (small : SmallSets μ)
    (F : ι → Ω → X →ₗ[ℝ] Z) (N : ι → Ω → Y →ₗ[ℝ] Z)
    (R : ∀ i, Regular (F i) (N i) B) :
    (∃ C : ℝ, 0 < C ∧ ∀ i, Joint μ (F i) (N i) C) ↔
    (∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ i, Local μ (N i) s ∧ Reduced μ (F i) (N i) g) := by
  constructor
  · rintro ⟨C,hC,H⟩
    exact ⟨2*C,C,by positivity,hC,fun i =>
      ⟨necessary_local (R i) (H i) small,necessary_reduced (R i) (H i)⟩⟩
  rintro ⟨s,g,hs,hg,Q⟩
  exact ⟨g+2*s*(1+B^2*g),by positivity,fun i =>
    sufficient (R i) hs.le hg.le (Q i).1 (Q i).2⟩

omit [IsProbabilityMeasure μ] in
theorem smallSets_of_atomless [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] [NullSingletonClass μ] [Measure.OuterRegular μ] : SmallSets μ := by
  intro E hE hp M
  obtain ⟨x,_,hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hp.ne'
  have p : 0 < 1/(1+M^2) := by positivity
  obtain ⟨U,hU,op,cap⟩ := ({x} : Set Ω).exists_isOpen_lt_of_lt
    (ENNReal.ofReal (1/(1+M^2))) (by rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr p : μ {x} < _)
  refine ⟨E ∩ U,hE.inter op.measurableSet,inter_subset_left,
    hx _ (inter_mem_nhdsWithin E (op.mem_nhds (hU (mem_singleton x)))),?_⟩
  have h : μ.real (E ∩ U) ≤ 1/(1+M^2) := by
    have le := (measure_mono (show E ∩ U ⊆ U from inter_subset_right)).trans cap.le
    simpa only [measureReal_def,ENNReal.toReal_ofReal p.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  have h' := (le_div_iff₀ (by positivity : 0 < 1+M^2)).mp h
  linarith only [h',measureReal_nonneg (μ := μ) (s := E ∩ U)]

end

/-- Uniform joint distance on bounded perturbations is equivalent to the two
    matrix tests on a spatial probability domain. No rank restriction is needed. -/
theorem uniform_public {Ω X Y Z ι : Type}
    [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [Measure.OuterRegular μ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]
    (F : ι → Ω → X →ₗ[ℝ] Z) (N : ι → Ω → Y →ₗ[ℝ] Z) (B : ℝ) (hB : 0 ≤ B)
    (mF : ∀ i b, Measurable (fun x => F i x b))
    (mN : ∀ i (y : Ω → Y), Measurable y → Measurable (fun x => N i x (y x)))
    (bF : ∀ i x b, ‖F i x b‖ ≤ B*‖b‖)
    (bN : ∀ i x y, ‖N i x y‖ ≤ B*‖y‖) :
    (∃ C : ℝ, 0 < C ∧ ∀ i (b : X) (y : Ω → Y), Measurable y →
      (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) →
      ∃ (d : X) (w : Ω → Y), Measurable w ∧ (∀ᵐ x ∂μ, F i x d+N i x (w x) = 0) ∧
        Integrable (fun x => ‖y x-w x‖^2) μ ∧
        ‖b-d‖^2 + (∫ x, ‖y x-w x‖^2 ∂μ) ≤ C*∫ x, ‖F i x b+N i x (y x)‖^2 ∂μ) ↔
    (∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ i,
      (∀ᵐ x ∂μ, ∀ y ∈ (LinearMap.ker (N i x))ᗮ, ‖y‖^2 ≤ s*‖N i x y‖^2) ∧
      ∀ b, (∀ c, (∀ᵐ x ∂μ, F i x c ∈ LinearMap.range (N i x)) → inner ℝ b c = 0) →
        ‖b‖^2 ≤ g * ∫ x, ‖(LinearMap.range (N i x))ᗮ.starProjection (F i x b)‖^2 ∂μ) := by
  have h := uniform_iff (μ := μ) smallSets_of_atomless F N (B := B)
    (fun i => ⟨hB,mF i,mN i,bF i,bN i⟩)
  simpa only [Joint,Local,Reduced,Submodule.mem_orthogonal',compatible_iff,residual_orth] using h

end SpatialMemory.Strength.Resident
