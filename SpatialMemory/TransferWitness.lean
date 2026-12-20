module

public import SpatialMemory.TransferPhysical

@[expose] public section

namespace SpatialMemory.Transfer.Witness

open MeasureTheory Set SpatialMemory.Catalyst Network
noncomputable section

/-- A reservoir and one mobile species with both directed transfers enabled. -/
def pair : Network Bool Bool := ⟨false,id,Bool.not⟩

/-- The common catalyst starts half full. -/
def c (t : ℝ) := logistic 1 t (1/2)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Uniform in space but changing in time, with empty mobile initial state. -/
def state (t : ℝ) (_ : Ω) (i : Bool) := if i then 2*c t-1 else 1

/-- Both transfers have the same logistic weight. -/
def rates : ℝ → Ω → Bool → ℝ :=
  weight (fun _ => ()) (fun _ (_ : Unit) => 1) (fun _ => 1)
    (fun _ _ => 1) (fun _ _ => 1/2)

omit [MeasurableSpace Ω] in
@[simp] theorem rates_apply (t : ℝ) (x : Ω) (e : Bool) : rates t x e = c t := by
  simp [rates,weight,load,c]

private theorem c_deriv (t : ℝ) : HasDerivAt c (c t * (1-c t)) t := by
  unfold c
  simpa only [one_mul] using logistic_solves (x := 1/2) (by norm_num) 1 t

private theorem c_cont : Continuous c := continuous_iff_continuousAt.mpr
  fun t => (c_deriv t).continuousAt

omit [MeasurableSpace Ω] in
theorem state_box {t : ℝ} (ht : 0 ≤ t) (x : Ω) (i : Bool) :
    state t x i ∈ Icc (0:ℝ) 1 := by
  have hl : 1/2 ≤ c t := (logistic_comparison zero_le_one ht (by norm_num : (1/2:ℝ) ∈ Icc 0 1)).1
  have hu : c t ≤ 1 := (logistic_bounds (by norm_num : (1/2:ℝ) ∈ Icc 0 1) 1 t).2
  cases i <;> simp [state]
  constructor <;> linarith

theorem error (t : ℝ) : err μ (state t) = (1-(2*c t-1))^2 := by
  simp [err,state]

theorem dissipation (t : ℝ) :
    (∫ x, pair.loss (fun _ => 1) (rates t x) (state t x) ∂μ) =
      c t * (1-(2*c t-1))^2 := by
  simp [loss,pair,state]
  ring

theorem mass : pair.MassLaw μ (fun _ => 1) rates state := by
  intro b hb
  change b false = 0 at hb
  constructor
  · simp [avg,state,hb]
    exact (continuous_const.mul (((continuous_const.mul c_cont).sub continuous_const))).continuousOn
  · intro t _
    simp [avg,state,current,pair,hb]
    convert ((((c_deriv t).const_mul 2).sub_const 1).const_mul (b true)) using 1
    ring

/-- All analytic tests for a genuine nonstationary solution. -/
theorem tests : pair.WeakTests μ (fun _ => 1) rates state (fun _ => 0) 1 1 := by
  refine ⟨fun _ ht => state_box ht, ?_, ?_, ?_, fun _ _ => le_rfl, ?_, ?_, ?_, mass μ⟩
  · intro t _ x
    rfl
  · intro t _ i
    exact measurable_const
  · intro t _
    simp only [loss,pair,Fintype.sum_bool,state,rates_apply]
    exact integrable_const _
  · intro t _
    simp [fluct,avg,deficit,state]
  · simp_rw [error]
    have h := c_cont
    fun_prop
  · intro t _
    simp_rw [error, dissipation]
    convert (((((c_deriv t).const_mul 2).sub_const 1).const_sub 1).pow 2) using 1
    ring
/-- With one mobile pool the only admissible cut has initial weight one,
coming from two directed edges of weight one half. -/
theorem cut : pair.Cuts (avg μ (rates 0)) 1 := by
  classical
  intro S hg hs
  change false ∉ S at hg
  have ht : true ∈ S := by
    obtain ⟨i,hi⟩ := hs
    cases i
    · exact (hg hi).elim
    · exact hi
  have he : pair.boundary S = Finset.univ := by
    ext e
    let : DecidableEq Bool := Classical.typeDecidableEq Bool
    unfold boundary
    rw [Finset.mem_filter]
    cases e <;> simp [pair,hg,ht]
  rw [he]
  norm_num [avg,c]

/-- Specialization to a half-seeded catalyst and an empty pool. -/
theorem recovers : Recovery μ (fun _ : Unit => state) := by
  have h := pair.logistic_recovery μ (by simp) (fun _ => ())
    (fun _ (_ : Unit) => 1) (fun _ => 1) (fun _ => 1)
    (fun _ _ => 1) (fun (_ : Unit) _ _ => 1/2) (fun _ => state) (fun _ _ => 0)
    (q := 1) (α := 1/2) (W := 1) (A := 1) (Γ := 1)
    (by norm_num) zero_le_one zero_le_one one_pos (by simp) (by norm_num)
    (by simp) (by simp) (by simp) (fun _ => measurable_const)
    (by
      intro x b
      simp [pair]
      ring)
    (by norm_num) (fun _ _ => measurable_const)
    (by
      intro f x i _
      change pair.degree (rates 0 x) i ≤ 1
      cases i <;> norm_num [degree,pair,c])
    (by
      intro f e
      change Integrable (fun x => rates 0 x e) μ
      simp)
    (fun _ => tests μ)
    (by
      intro f
      refine ⟨f,rfl,?_⟩
      intro i hi x
      cases i <;> norm_num [state,c,pair] at *)
  exact h.mpr ⟨1,one_pos,fun _ => cut μ⟩

end
end SpatialMemory.Transfer.Witness

