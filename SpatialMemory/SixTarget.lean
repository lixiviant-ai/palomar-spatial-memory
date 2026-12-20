module

public import SpatialMemory.Strengthened

@[expose] public section

namespace SpatialMemory.Strength.Six
open MeasureTheory Set Filter Topology
noncomputable section

/-- Twice the conserved total, less n times the conserved difference D-E.
Only E varies in the last term when the other four fields are constant. -/
def inventory {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (m n : ℕ)
    (b y z c : ℝ) (e : Ω → ℝ) : ℝ :=
  2*b+y+(2*(m:ℝ)-1)*z+2*n*(c+∫ x, e x ∂μ)

/-- The positive branch for E at fixed D-E and Y. -/
def targetE (n : ℕ) (y δ : ℝ) : ℝ :=
  (Real.sqrt (δ^2+4*y^(2*n))-δ)/2

lemma targetE_mul (n : ℕ) (y δ : ℝ) :
    targetE n y δ * (targetE n y δ + δ) = (y^2)^n := by
  have hn : 0 ≤ y^(2*n) := by rw [pow_mul]; positivity
  have h := Real.sq_sqrt (show 0 ≤ δ^2+4*y^(2*n) by positivity)
  unfold targetE
  rw [← pow_mul]
  linarith only [h]

lemma targetE_pos (n : ℕ) {y : ℝ} (hy : 0 < y) (δ : ℝ) :
    0 < targetE n y δ := by
  have p : 0 < y^(2*n) := by positivity
  have s := Real.sq_sqrt (show 0 ≤ δ^2+4*y^(2*n) by positivity)
  unfold targetE
  apply div_pos _ (by norm_num)
  apply sub_pos.mpr
  nlinarith [Real.sqrt_nonneg (δ^2+4*y^(2*n))]

section Target
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [BorelSpace Ω]

/-- The prepared constant fields B=Y=A, Z=1, C=E=A² have a uniformly
positive, detailed-balanced target with the same charge and D-E at every
site. The last three pairs all balance at C=ED=B^n. -/
theorem positiveTarget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (a : Ω → ℝ) (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (A : ℝ) (hA : 0 < A) :
    ∃ (b y z c : ℝ) (e d : Ω → ℝ) (δ : ℝ), 0 < δ ∧
      Continuous e ∧ Continuous d ∧
      δ ≤ b ∧ δ ≤ y ∧ δ ≤ z ∧ δ ≤ c ∧
      (∀ x, δ ≤ e x ∧ δ ≤ d x ∧ d x-e x = A^2*a x ∧ e x*d x = b^n) ∧
      b = y^2 ∧ y*z = b^m ∧ c = b^n ∧
      inventory μ m n b y z c e = inventory μ m n A A 1 (A^2) (fun _ => A^2) := by
  let E (y : ℝ) (x : Ω) := targetE n y (A^2*a x)
  have hE : Continuous (Function.uncurry E) := by
    unfold Function.uncurry E targetE
    fun_prop
  have hmean : Continuous (fun y => ∫ x, E y x ∂μ) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) (f := E) hE isCompact_univ)
  let F (y : ℝ) := inventory μ m n (y^2) y (y^(2*m-1)) ((y^2)^n) (E y)
  let I := inventory μ m n A A 1 (A^2) (fun _ => A^2)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have coeff : 0 ≤ 2*(m:ℝ)-1 := by linarith
  have hp : 0 < I := by
    unfold I inventory
    positivity
  have hc : Continuous F := by
    unfold F inventory
    fun_prop
  have he0 : E 0 = 0 := by
    ext x
    have hx := mul_nonneg (sq_nonneg A) (ha0 x)
    simp [E,targetE,zero_pow (by omega : 2*n ≠ 0),Real.sqrt_sq hx]
  have h0 : F 0 = 0 := by
    simp [F,inventory,he0,zero_pow (by omega : 2*m-1 ≠ 0),zero_pow (by omega : n ≠ 0)]
  have hI : I ≤ F I := by
    have he : 0 ≤ ∫ x, E I x ∂μ :=
      integral_nonneg (fun x => (targetE_pos n hp _).le)
    unfold F inventory
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)
  obtain ⟨y,hy,hEq⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show I ∈ Icc (F 0) (F I) from ⟨h0.le.trans hp.le,hI⟩)
  have yp : 0 < y := hy.1.lt_of_ne fun he => hp.ne' (hEq.symm.trans (he ▸ h0))
  have cy : Continuous (E y) := by unfold E targetE; fun_prop
  have : Nonempty Ω := by
    by_contra! h
    have he : (univ : Set Ω) = ∅ := eq_empty_of_forall_notMem fun x _ => isEmptyElim x
    have hzero : μ univ = 0 := by rw [he,measure_empty]
    simp at hzero
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Ω).Nonempty)
    cy.continuousOn
  let δ := min (min (y^2) y) (min (y^(2*m-1)) (min ((y^2)^n) (E y x)))
  have hex : 0 < E y x := targetE_pos n yp _
  refine ⟨y^2,y,y^(2*m-1),(y^2)^n,E y,fun w => E y w+A^2*a w,δ,
    by unfold δ; positivity,cy,by fun_prop,?_,?_,?_,?_,?_,rfl,?_,rfl,hEq⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · intro w
    have low : δ ≤ E y w := le_trans (show δ ≤ E y x from
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (hx (mem_univ w))
    exact ⟨low,low.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg A) (ha0 w))),
      by ring,targetE_mul n y _⟩
  rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*m),pow_mul]


end Target

variable {Ω : Type} [MeasurableSpace Ω]

def band (a : Ω → ℝ) (k : ℕ) (t : ℝ) : Set Ω :=
  {x | 1/t^(1/(k:ℝ)) ≤ a x ∧ a x ≤ 2*(1/t^(1/(k:ℝ)))}

omit [MeasurableSpace Ω] in
theorem bandPower {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t)
    {a : Ω → ℝ} {x : Ω} (hx : x ∈ band a k t) : a x ^ k*t ≤ (2:ℝ)^k := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  change 1/t^(1/(k:ℝ)) ≤ a x ∧ a x ≤ 2*(1/t^(1/(k:ℝ))) at hx
  have h := pow_le_pow_left₀ (le_trans (by positivity) hx.1) hx.2 k
  refine (mul_le_mul_of_nonneg_right h ht.le).trans_eq ?_
  rw [mul_pow,div_pow,one_pow,← Real.rpow_mul_natCast ht.le,
    one_div (k:ℝ),inv_mul_cancel₀ kp.ne',Real.rpow_one]
  field_simp

theorem lateBands (μ : Measure Ω) {a : Ω → ℝ} (ha : Measurable a)
    {k : ℕ} (hk : 0 < k) {ρ θ : ℝ}
    (law : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h}) :
    ∀ᶠ t : ℝ in atTop, MeasurableSet (band a k t) ∧
      ρ/t^(1-θ/(k:ℝ)) ≤ μ.real (band a k t) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have lim : Tendsto (fun t : ℝ => 1/t^(1/(k:ℝ))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity)),
      (eventually_gt_atTop (0:ℝ)).mono fun t ht => show 0 < 1/t^(1/(k:ℝ)) by positivity⟩
  filter_upwards [lim.eventually law,eventually_gt_atTop (0:ℝ)] with t h ht
  refine ⟨(measurableSet_le measurable_const ha).inter (measurableSet_le ha measurable_const),?_⟩
  refine le_trans (le_of_eq ?_) h
  rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,← Real.rpow_mul ht.le,
    show 1/(k:ℝ)*(k-θ) = 1-θ/k by field_simp,← mul_div_assoc,mul_one]

/-- The mean-free heat estimate on the second half of a time interval.
The inputs bound the initial profile and the inhomogeneity separately. -/
def HeatEstimate (μ : Measure Ω) (H : ℝ) (B F : ℝ → Ω → ℝ) (T : ℝ) : Prop :=
  ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (∀ x, |B (T/2) x| ≤ X) →
    (∀ t ∈ Icc (T/2) T, ∀ x, |F t x| ≤ Y) →
    ∀ x, |B T x-(∫ w, B T w ∂μ)| ≤ H*(X/T+Y)

theorem heatWindow {μ : Measure Ω} {H M W T : ℝ} {B F : ℝ → Ω → ℝ}
    (_hH : 0 ≤ H) (hM : 0 ≤ M) (hW : 0 ≤ W) (ht : 2 ≤ T)
    (late : H*(2+4*W) ≤ T^((1:ℝ)/4)/2)
    (heat : HeatEstimate μ H B F T)
    (b : ∀ x, B (T/2) x ∈ Icc 0 (2*M/(T/2)^((3:ℝ)/4)))
    (f : ∀ t ∈ Icc 1 T, ∀ x, |F t x| ≤ W*M/t^((3:ℝ)/2)) :
    ∀ x, |B T x-(∫ w, B T w ∂μ)| ≤ M/T^((3:ℝ)/4)/2 := by
  have tp : 0 < T := by linarith
  have h : 1 ≤ T/2 := by linarith
  have hb (x : Ω) : |B (T/2) x| ≤ 2*M := by
    rw [abs_of_nonneg (b x).1]
    exact (b x).2.trans (div_le_self (by positivity) (Real.one_le_rpow h (by norm_num)))
  have hf (t : ℝ) (h' : t ∈ Icc (T/2) T) (x : Ω) : |F t x| ≤ 4*W*M/T := by
    have h1 := h.trans h'.1
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ) ≤ 3/2)
    rw [Real.rpow_one] at h2
    refine (f t ⟨h1,h'.2⟩ x).trans ?_
    rw [div_le_div_iff₀ (by positivity) tp]
    linarith only [mul_le_mul_of_nonneg_left (show T ≤ 4*t^((3:ℝ)/2) by
      linarith [h'.1]) (show 0 ≤ W*M by positivity)]
  intro x
  refine (heat _ _ (by positivity : 0 ≤ 2*M) (by positivity : 0 ≤ 4*W*M/T) hb hf x).trans ?_
  have hp : T^((1:ℝ)/4)*T^((3:ℝ)/4) = T := by rw [← Real.rpow_add tp]; norm_num
  calc
    _ = H*(2+4*W)*M/T := by ring
    _ ≤ T^((1:ℝ)/4)/2*M/T := by gcongr
    _ = _ := by
      rw [show T^((1:ℝ)/4)/2*M/T = M/2*(T^((1:ℝ)/4)/T) by ring,
        show T^((1:ℝ)/4)/T = 1/T^((3:ℝ)/4) by
          rw [div_eq_div_iff (by positivity) (by positivity),hp,one_mul]]
      ring

end
end SpatialMemory.Strength.Six
