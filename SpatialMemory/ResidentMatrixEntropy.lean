module
public import SpatialMemory.ResidentMatrix
@[expose] public section
namespace SpatialMemory.Strength.Resident
open Set MeasureTheory Filter Topology
noncomputable section

variable {Ω X Y Z P ι : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {μ : Measure Ω} {F : Ω → X →ₗ[ℝ] Z} {N : Ω → Y →ₗ[ℝ] Z}
  {D H : P → ℝ} {B C l U K : ℝ}

/-- Box estimates for a compatible profile. Here v and y are its mobile
    and resident log ratios, m is the mobile mean, r and s are the two
    blocks of the difference of concentrations from the selected target.
    The last two inequalities are the scalar reaction and Poincaré inputs. -/
def Box (μ : Measure Ω) (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z)
    (l U K D H : ℝ) : Prop :=
  ∃ (m : X) (v : Ω → X) (y : Ω → Y) (r : Ω → X) (s : Ω → Y),
    Measurable y ∧ (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) ∧
    (∀ᵐ x ∂μ, l*(‖v x‖^2+‖y x‖^2) ≤ inner ℝ (r x) (v x)+inner ℝ (s x) (y x) ∧
      ‖r x‖ ≤ U*‖v x‖ ∧ ‖s x‖ ≤ U*‖y x‖) ∧
    (∀ (d : X) (w : Ω → Y), Measurable w → (∀ᵐ x ∂μ, F x d+N x (w x) = 0) →
      Integrable (fun x => ‖y x-w x‖^2) μ →
      Integrable (fun x => inner ℝ (r x) d+inner ℝ (s x) (w x)) μ ∧
      (∫ x, inner ℝ (r x) d+inner ℝ (s x) (w x) ∂μ) = 0) ∧
    H ≤ U*(∫ x, ‖v x‖^2+‖y x‖^2 ∂μ) ∧
    Integrable (fun x => ‖v x‖^2+‖y x‖^2) μ ∧
    Integrable (fun x => ‖F x (v x)+N x (y x)‖^2) μ ∧
    Integrable (fun x => ‖v x-m‖^2) μ ∧
    (∫ x, ‖F x (v x)+N x (y x)‖^2 ∂μ) ≤ K*D ∧
    (∫ x, ‖v x-m‖^2 ∂μ) ≤ K*D

/-- Bounded compatible affine perturbations of the reference state.
    The curve indexed by t has root-flux difference J(t,x); the lower
    entropy bound uses strong convexity on the box. The spatial bound
    needed for dominated convergence may depend on the perturbation. -/
def Tests (μ : Measure Ω) (F : Ω → X →ₗ[ℝ] Z) (N : Ω → Y →ₗ[ℝ] Z)
    (l : ℝ) (D H : P → ℝ) : Prop :=
  ∀ (b : X) (y : Ω → Y), Measurable y → (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) →
    ∃ (d : X) (w : Ω → Y) (u : ℝ → P) (J : ℝ → Ω → Z) (M : Ω → ℝ),
      Measurable w ∧ (∀ᵐ x ∂μ, F x d+N x (w x) = 0) ∧
      Integrable (fun x => ‖y x-w x‖^2) μ ∧ Integrable M μ ∧
      (∀ᵐ x ∂μ, J 0 x = 0 ∧ HasDerivAt (fun t => J t x)
        ((1/2:ℝ) • (F x b+N x (y x))) 0) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (J t) μ ∧
        (∀ᵐ x ∂μ, ‖t⁻¹ • J t x‖^2 ≤ M x) ∧
        D (u t) = (∫ x, ‖J t x‖^2 ∂μ) ∧
        t^2*l*(‖b-d‖^2+(∫ x, ‖y x-w x‖^2 ∂μ)) ≤ H (u t)

/-- Dividing the nonlinear inequality along the perturbation curve gives
    precisely one quarter of the reaction quadratic form in the limit. -/
theorem tests_joint (hl : 0 < l)
    (ht : Tests μ F N l D H) (gap : ∀ p, H p ≤ C * D p) :
    Joint μ F N (C/(4*l)) := by
  intro b y hy byb
  obtain ⟨d,w,u,J,M,mw,hw,Iw,IM,hJ,hu⟩ := ht b y hy byb
  refine ⟨d,w,mw,hw,Iw,?_⟩
  let G := fun x => F x b+N x (y x)
  let f := fun (t : ℝ) x => ‖t⁻¹ • J t x‖^2
  have lim : Tendsto (fun t => ∫ x, f t x ∂μ) (𝓝[≠] (0:ℝ))
      (𝓝 ((1/4:ℝ)*(∫ x, ‖G x‖^2 ∂μ))) := by
    rw [← integral_const_mul]
    apply tendsto_integral_filter_of_dominated_convergence M _ _ IM
    · filter_upwards [hJ] with x hx
      have h := hx.2.tendsto_slope_zero
      simp only [zero_add,hx.1,sub_zero] at h
      have h' := h.norm.pow 2
      rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
        show ((1:ℝ)/2)^2 = 1/4 by norm_num] at h'
      exact h'
    · filter_upwards [hu] with t h
      exact (h.1.const_smul t⁻¹).norm.pow 2
    filter_upwards [hu] with t h
    filter_upwards [h.2.1] with x hx
    rwa [Real.norm_of_nonneg (show 0 ≤ f t x from sq_nonneg _)]
  let Q := ‖b-d‖^2+(∫ x, ‖y x-w x‖^2 ∂μ)
  have le : l*Q ≤ C*((1/4)*(∫ x, ‖G x‖^2 ∂μ)) := by
    apply ge_of_tendsto (lim.const_mul C)
    filter_upwards [hu,self_mem_nhdsWithin] with t h ht'
    have tn : t ≠ 0 := ht'
    have e : (∫ x, f t x ∂μ) = (t^2)⁻¹*D (u t) := by
      rw [h.2.2.1,← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      unfold f
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow]
    rw [e]
    have a : t^2*l*Q ≤ C*D (u t) := h.2.2.2.trans (gap _)
    rw [show C*((t^2)⁻¹*D (u t)) = (C*D (u t))/t^2 by ring,le_div_iff₀ (sq_pos_of_ne_zero tn)]
    linarith only [a]
  change Q ≤ C/(4*l)*(∫ x, ‖G x‖^2 ∂μ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [le]

theorem inner_cost (r v d : X) (hl : 0 < l) (hr : ‖r‖ ≤ U*‖v‖) :
    2*l*(inner ℝ r v-inner ℝ r d) ≤ l^2*‖v‖^2+U^2*‖v-d‖^2 := by
  rw [← inner_sub_right]
  have h := (real_inner_le_norm r (v-d)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h hl.le,sq_nonneg (l*‖v‖-U*‖v-d‖)]

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The reaction error incurred by replacing the mobile field by its
    mean is paid for by its squared fluctuation. -/
theorem mean_cost (R : Regular F N B) (m : X) (v : Ω → X) (y : Ω → Y)
    (hy : Measurable y)
    (IR : Integrable (fun x => ‖F x (v x)+N x (y x)‖^2) μ)
    (IV : Integrable (fun x => ‖v x-m‖^2) μ) :
    (∫ x, ‖F x m+N x (y x)‖^2 ∂μ) ≤
      2*((∫ x, ‖F x (v x)+N x (y x)‖^2 ∂μ)+B^2*(∫ x, ‖v x-m‖^2 ∂μ)) := by
  have h : ∀ᵐ x ∂μ, ‖F x m+N x (y x)‖^2 ≤
      2*(‖F x (v x)+N x (y x)‖^2+B^2*‖v x-m‖^2) := by
    apply Eventually.of_forall
    intro x
    rw [show F x m+N x (y x) = F x (v x)+N x (y x)-F x (v x-m) by rw [map_sub]; abel]
    apply (sq_triangle _ _).trans
    have h' := pow_le_pow_left₀ (norm_nonneg _) (R.bF x (v x-m)) 2
    rw [mul_pow] at h'
    linarith only [h']
  have I := (IR.add (IV.const_mul (B^2))).const_mul 2
  have Ix : Integrable (fun x => ‖F x m+N x (y x)‖^2) μ :=
    I.mono_nonneg (((R.mF m).add (R.mN y hy)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) h
  have le := integral_mono_ae Ix I h
  simp only [Pi.add_apply] at le
  rwa [integral_const_mul,integral_add IR (IV.const_mul (B^2)),integral_const_mul] at le

variable [IsProbabilityMeasure μ]

/-- Use compatibility to remove the exact kernel correction from the
    integrated strong monotonicity inequality. -/
theorem box_gap (R : Regular F N B) (hl : 0 < l) (hU : 0 < U) (hc : 0 < C)
    (J : Joint μ F N C) {diss ent : ℝ} (box : Box μ F N l U K diss ent) :
    ent ≤ (U/l^2*(U^2*(2*K+4*C*(1+B^2)*K)))*diss := by
  obtain ⟨m,v,y,r,s,hy,bdy,hs,hk,he,IE,IR,IV,reac,fluc⟩ := box
  obtain ⟨d,w,mw,hw,Iw,cost⟩ := J m y hy bdy
  obtain ⟨Ik,zero⟩ := hk d w mw hw Iw
  let E := fun x => ‖v x‖^2+‖y x‖^2
  let W := fun x => ‖v x-m‖^2 + ‖m-d‖^2 + ‖y x-w x‖^2
  let A := fun x => inner ℝ (r x) d+inner ℝ (s x) (w x)
  have h : ∀ᵐ x ∂μ, l^2*E x ≤ 2*U^2*W x + 2*l*A x := by
    filter_upwards [hs] with x hx
    have hv := inner_cost (r x) (v x) d hl hx.2.1
    have hy' := inner_cost (s x) (y x) (w x) hl hx.2.2
    have hdist : ‖v x-d‖^2 ≤ 2*(‖v x-m‖^2+‖m-d‖^2) := by
      have a := sq_triangle (v x-m) (d-m)
      rwa [show v x-m-(d-m) = v x-d by abel,norm_sub_rev d m] at a
    unfold E W A
    linarith only [mul_le_mul_of_nonneg_left hx.1 hl.le,hv,hy',
      mul_le_mul_of_nonneg_left hdist (sq_nonneg U),
      show 0 ≤ U^2*‖y x-w x‖^2 by positivity]
  have IW : Integrable W μ := (IV.add (integrable_const _)).add Iw
  have up := integral_mono_ae (IE.const_mul (l^2))
    ((IW.const_mul (2*U^2)).add (Ik.const_mul (2*l))) h
  simp only [Pi.add_apply] at up
  rw [integral_const_mul,integral_add (IW.const_mul _) (Ik.const_mul _),
    integral_const_mul,integral_const_mul,zero,mul_zero,add_zero] at up
  unfold W at up
  have I : Integrable (fun x => ‖v x-m‖^2 + ‖m-d‖^2) μ := IV.add (integrable_const _)
  rw [integral_add I Iw,integral_add IV (integrable_const _),
    integral_const,probReal_univ,one_smul] at up
  have hmean := mean_cost R m v y hy IR IV
  have hcost : ‖m-d‖^2+(∫ x, ‖y x-w x‖^2 ∂μ) ≤ 2*C*(1+B^2)*K*diss := by
    apply cost.trans
    apply (mul_le_mul_of_nonneg_left hmean hc.le).trans
    linarith only [mul_le_mul_of_nonneg_left reac hc.le,
      mul_le_mul_of_nonneg_left fluc (show 0 ≤ C*B^2 by positivity)]
  have hE : l^2*(∫ x, E x ∂μ) ≤ U^2*(2*K+4*C*(1+B^2)*K)*diss := by
    unfold E
    linarith only [up,mul_le_mul_of_nonneg_left hcost (sq_nonneg U),
      mul_le_mul_of_nonneg_left fluc (sq_nonneg U)]
  apply he.trans
  rw [mul_assoc (U/l^2),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold E at hE
  linarith only [mul_le_mul_of_nonneg_left hE hU.le]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [BorelSpace Y]

/-- Uniform entropy coercivity characterized by the two spatial matrix tests,
    conditional on the box comparisons, compatibility and local test curves. -/
theorem entropy_iff (small : SmallSets μ)
    (F : ι → Ω → X →ₗ[ℝ] Z) (N : ι → Ω → Y →ₗ[ℝ] Z)
    {A : ι → Type} (D H : ∀ i, A i → ℝ) (R : ∀ i, Regular (F i) (N i) B)
    (hl : 0 < l) (hU : 0 < U) (hK : 0 < K) {k : ℝ} (hk : 0 < k)
    (box : ∀ i p, Box μ (F i) (N i) l U K (D i p) (H i p))
    (tests : ∀ i, Tests μ (F i) (N i) k (D i) (H i)) :
    (∃ C : ℝ, 0 < C ∧ ∀ i p, H i p ≤ C * D i p) ↔
    (∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ i, Local μ (N i) s ∧ Reduced μ (F i) (N i) g) := by
  rw [← uniform_iff small F N R]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C/(4*k),by positivity,fun i => tests_joint hk (tests i) (h i)⟩
  rintro ⟨C,hC,h⟩
  exact ⟨U/l^2*(U^2*(2*K+4*C*(1+B^2)*K)),by positivity,
    fun i p => box_gap (R i) hl hU hC (h i) (box i p)⟩

/-- Scalar box bounds used in the compatibility estimate. -/
theorem scalar_box {a b l U : ℝ} (hl : 0 < l) (ha : a ∈ Icc l U) (hb : b ∈ Icc l U) :
    l*(Real.log (a/b))^2 ≤ (a-b)*Real.log (a/b) ∧
    |a-b| ≤ U*|Real.log (a/b)| ∧
    a*Real.log (a/b)-a+b ≤ U*(Real.log (a/b))^2 ∧
    (a-b)^2 ≤ 4*U*(a*Real.log (a/b)-a+b) := by
  have pa := hl.trans_le ha.1
  have pb := hl.trans_le hb.1
  have pu := pa.trans_le ha.2
  let t := Real.log (a/b)
  have lo : b*t ≤ a-b := by
    have h := Real.log_le_sub_one_of_pos (div_pos pa pb)
    have h' := mul_le_mul_of_nonneg_right h pb.le
    rw [sub_mul,div_mul_cancel₀ _ pb.ne',one_mul] at h'
    exact (mul_comm b t).le.trans h'
  have hi : a-b ≤ a*t := by
    have h := Real.log_le_sub_one_of_pos (div_pos pb pa)
    have h' := mul_le_mul_of_nonneg_right h pa.le
    rw [sub_mul,div_mul_cancel₀ _ pa.ne',one_mul,show b/a = (a/b)⁻¹ by rw [inv_div],
      Real.log_inv] at h'
    unfold t
    linarith only [h']
  have pair : l*t^2 ≤ (a-b)*t ∧ |a-b| ≤ U*|t| ∧ (a-b)*t ≤ U*t^2 := by
    rcases le_total 0 t with h|h
    · have l' := (mul_le_mul_of_nonneg_right hb.1 h).trans lo
      have u' := hi.trans (mul_le_mul_of_nonneg_right ha.2 h)
      rw [abs_of_nonneg ((mul_nonneg hl.le h).trans l'),abs_of_nonneg h]
      exact ⟨by linarith only [mul_le_mul_of_nonneg_right l' h],u',
        by linarith only [mul_le_mul_of_nonneg_right u' h]⟩
    have l' := hi.trans (mul_le_mul_of_nonpos_right ha.1 h)
    have u' := (mul_le_mul_of_nonpos_right hb.2 h).trans lo
    rw [abs_of_nonpos (l'.trans (mul_nonpos_of_nonneg_of_nonpos hl.le h)),abs_of_nonpos h]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_right l' h],by linarith only [u'],
      by linarith only [mul_le_mul_of_nonpos_right u' h]⟩
  refine ⟨pair.1,pair.2.1,?_,?_⟩
  · change a*t-a+b ≤ U*t^2
    linarith only [lo,pair.2.2]
  have lower : (Real.sqrt a-Real.sqrt b)^2 ≤ a*t-a+b := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos pb pa))
    rw [Real.log_sqrt (div_pos pb pa).le,show b/a = (a/b)⁻¹ by rw [inv_div],Real.log_inv,
      Real.sqrt_inv] at h
    have h' := mul_le_mul_of_nonneg_right h pa.le
    rw [show (Real.sqrt (a/b))⁻¹ = Real.sqrt b / Real.sqrt a by
      rw [Real.sqrt_div pa.le,inv_div],sub_mul,div_mul_eq_mul_div (Real.sqrt b) (Real.sqrt a) a,
      show Real.sqrt b * a / Real.sqrt a = Real.sqrt b * Real.sqrt a by
        rw [div_eq_iff (Real.sqrt_pos.mpr pa).ne',mul_assoc,← sq,Real.sq_sqrt pa.le]] at h'
    unfold t
    linarith only [h',Real.sq_sqrt pa.le,Real.sq_sqrt pb.le]
  have up : (Real.sqrt a+Real.sqrt b)^2 ≤ 4*U := by
    linarith only [sq_nonneg (Real.sqrt a-Real.sqrt b),Real.sq_sqrt pa.le,Real.sq_sqrt pb.le,ha.2,hb.2]
  calc
    (a-b)^2 = (Real.sqrt a+Real.sqrt b)^2 * (Real.sqrt a-Real.sqrt b)^2 := by
      rw [← mul_pow,← sq_sub_sq,Real.sq_sqrt pa.le,Real.sq_sqrt pb.le]
    _ ≤ _ := mul_le_mul up lower (sq_nonneg _) (by positivity)

/-- The scalar derivative of a normalized square-root monomial along
    a bounded affine perturbation at the reference state. -/
theorem root_monomial {I : Type} [Fintype I] (a : I → ℕ) (v : I → ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (∏ i, (1+t*v i)^(a i)))
      ((∑ i, (a i:ℝ)*v i)/2) 0 := by
  classical
  have h (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => (1+t*v i)^(a i)) ((a i:ℝ)*v i) 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add 1).pow (a i))
  simpa using (HasDerivAt.fun_finsetProd h).sqrt (by simp)

/-- The factor 1/2 in the edge derivative gives 1/4 in the limiting form. -/
theorem root_edge {I : Type} [Fintype I] (a b : I → ℕ) (v : I → ℝ) (J : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt J *
      (Real.sqrt (∏ i, (1+t*v i)^(a i))-Real.sqrt (∏ i, (1+t*v i)^(b i))))
      ((1/2:ℝ)*(Real.sqrt J*(∑ i, ((a i:ℝ)-(b i:ℝ))*v i))) 0 := by
  have h := ((root_monomial a v).sub (root_monomial b v)).const_mul (Real.sqrt J)
  simp only [sub_mul,Finset.sum_sub_distrib]
  convert h using 1
  ring

end
end SpatialMemory.Strength.Resident
