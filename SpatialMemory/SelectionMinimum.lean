module

public import SpatialMemory.SelectionSupport

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]

namespace Data
variable (D : Data Ω P S) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mobileW (a : S → ℝ) (ha : a ∈ D.T) (x : Ω) (i : S) (hi : i ∈ D.mobile) :
    D.W a x i = a i := by
  have he := D.noMobile _ _ (D.Wmem a x) i hi
  rw [Pi.sub_apply,D.lift _ _ ha i hi] at he
  exact sub_eq_zero.mp he

theorem coercive (a : S → ℝ) (ha : a ∈ D.T) (i : S) :
    (∫ x, D.m x i ∂μ)*|a i| ≤ D.envelope μ a + slack D.r D.U := by
  have hh (x : Ω) : D.m x i * |a i| ≤ D.cost a x + slack D.r D.U := by
    by_cases hi : i ∈ D.mobile
    · have h1 : D.Q a x i/2 + D.m x i * |D.W a x i| ≤ D.cost a x + slack D.r D.U :=
        coord_bound D.refPos (D.pos x) (D.upper x) (D.W a x) i
      rw [D.mobileW a ha x i hi] at h1
      linarith [D.positive a x i]
    · rw [D.support a ha i hi,abs_zero,mul_zero]
      exact energy_nonneg D.refPos (D.pos x) (D.upper x) (D.W a x)
  have h := integral_mono ((D.intM μ i).mul_const |a i|)
    ((D.intCost μ a).add (integrable_const (slack D.r D.U))) hh
  rw [integral_mul_const,integral_add' (D.intCost μ a) (integrable_const _)] at h
  simpa [envelope] using h

theorem minimum :
    ∃ a ∈ D.T, ∀ b ∈ D.T, D.envelope μ a ≤ D.envelope μ b := by
  let R (i : S) := (D.envelope μ 0 + slack D.r D.U) / (∫ x, D.m x i ∂μ)
  let box := Icc (fun i => -R i) R
  have sub (a : S → ℝ) (ha : a ∈ D.T) (hle : D.envelope μ a ≤ D.envelope μ 0) :
      a ∈ box := by
    have hr (i) : |a i| ≤ R i := by
      have hp : 0 < ∫ x, D.m x i ∂μ := by
        rw [integral_pos_iff_support_of_nonneg (fun x => (D.pos x i).le) (D.intM μ i)]
        have he : Function.support (fun x => D.m x i) = Set.univ :=
          Set.eq_univ_of_forall fun x => (D.pos x i).ne'
        rw [he,measure_univ]
        exact zero_lt_one
      unfold R
      rw [le_div_iff₀ hp, mul_comm]
      linarith [D.coercive μ a ha i]
    exact ⟨fun i => (abs_le.mp (hr i)).1,fun i => (abs_le.mp (hr i)).2⟩
  have hc : IsCompact (box ∩ (D.T : Set (S → ℝ))) :=
    isCompact_Icc.inter_right D.T.closed_of_finiteDimensional
  have hz : 0 ∈ box ∩ (D.T : Set (S → ℝ)) :=
    ⟨sub 0 D.T.zero_mem le_rfl,D.T.zero_mem⟩
  obtain ⟨a,ha,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨0,hz⟩ hc
    ((D.lsc μ).lowerSemicontinuousOn _)
  refine ⟨a,ha.2,?_⟩
  intro b hb
  rcases le_total (D.envelope μ b) (D.envelope μ 0) with e | e
  · exact hmin ⟨sub b hb e,hb⟩
  exact (hmin hz).trans e

theorem charges {a : S → ℝ} (ha : a ∈ D.T)
    (hmin : ∀ b ∈ D.T, D.envelope μ a ≤ D.envelope μ b) (v : S → ℝ) (hv : v ∈ D.T) :
    (∫ x, D.L (D.cell x) v ⬝ᵥ D.Q a x ∂μ) = ∫ x, D.L (D.cell x) v ⬝ᵥ D.m x ∂μ := by
  let f := fun t : ℝ => D.pair μ (D.Q a) (D.growth v t) - D.pair μ D.m (fun j => t • D.L j v)
  have h0 : f 0 = 0 := by simp [f, pair, growth]
  have hl : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change f 0 ≤ f t
    have h := (hmin _ (D.T.add_mem ha (D.T.smul_mem t hv))).trans (D.above μ a v t)
    rw [h0]
    unfold f
    linarith
  let c := fun j => D.L j v
  have hq : HasDerivAt (fun t => D.pair μ (D.Q a) (D.growth v t)) (D.pair μ (D.Q a) c) 0 := by
    unfold pair
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro i _
    simpa [growth,c] using!
      ((((hasDerivAt_id' (0:ℝ)).mul_const (D.L j v i)).exp.sub_const 1).mul_const
        (D.mass μ (D.Q a) j i))
  have hm : HasDerivAt (fun t : ℝ => D.pair μ D.m (fun j => t • D.L j v)) (D.pair μ D.m c) 0 := by
    unfold pair
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro i _
    simpa [c] using! (((hasDerivAt_id' (0:ℝ)).mul_const (D.L j v i)).mul_const
      (D.mass μ D.m j i))
  have he : HasDerivAt f (D.pair μ (D.Q a) c - D.pair μ D.m c) 0 := hq.sub hm
  exact (D.integrate μ (D.intQ μ a) c).2.trans
    ((sub_eq_zero.mp (he.deriv.symm.trans hl.deriv_eq_zero)).trans
      (D.integrate μ (D.intM μ) c).2.symm)

end Data
end
end SpatialMemory.Selection

