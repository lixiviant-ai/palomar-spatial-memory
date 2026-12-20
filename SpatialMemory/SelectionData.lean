module
public import Mathlib.MeasureTheory.Integral.IntegrableOn

public import SpatialMemory.SelectionDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]

/-- Finite collection of local conservation spaces and lifts. Inactive coordinates
are padded by the reference concentration. -/
structure Data (Ω P S : Type*) [MeasurableSpace Ω] [Fintype P] [Fintype S] where
  cell : Ω → P
  measurable : ∀ j, MeasurableSet {x | cell x = j}
  m : Ω → S → ℝ
  meas : Measurable m
  pos : ∀ x i, 0 < m x i
  U : ℝ
  upper : ∀ x i, m x i ≤ U
  r : S → ℝ
  refPos : ∀ i, 0 < r i
  K : P → Submodule ℝ (S → ℝ)
  T : Submodule ℝ (S → ℝ)
  L : P → (S → ℝ) →ₗ[ℝ] (S → ℝ)
  mobile : Set S
  support : ∀ b ∈ T, ∀ i ∉ mobile, b i = 0
  lift : ∀ j b, b ∈ T → ∀ i ∈ mobile, L j b i = b i
  noMobile : ∀ j k, k ∈ K j → ∀ i ∈ mobile, k i = 0

namespace Data
variable (D : Data Ω P S)

def W (b : S → ℝ) (x : Ω) :=
  adjust (D.K (D.cell x)) D.r (D.m x) (D.L (D.cell x) b)

def Q (b : S → ℝ) (x : Ω) := tilt D.r (D.W b x)

def cost (b : S → ℝ) (x : Ω) := dualEnergy D.r (D.m x) (D.W b x)

def envelope (μ : Measure Ω) (b : S → ℝ) := ∫ x, D.cost b x ∂μ

theorem piece {Y : Type*} [MeasurableSpace Y] {f : P → Ω → Y}
    (h : ∀ j, Measurable (f j)) : Measurable (fun x => f (D.cell x) x) := by
  intro A hA
  have he : (fun x => f (D.cell x) x) ⁻¹' A =
      ⋃ j : P, {x | D.cell x = j} ∩ (f j ⁻¹' A) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun j => (D.measurable j).inter (h j hA)

theorem measW (b : S → ℝ) : Measurable (D.W b) := by
  apply D.piece (f := fun j x => adjust (D.K j) D.r (D.m x) (D.L j b))
  intro j
  exact measurable_const.add (measurable_selected (D.K j)
    (fun _ i => mul_pos (D.refPos i) (exp_pos _)) D.pos measurable_const D.meas)

theorem measQ (b : S → ℝ) (i : S) : Measurable (fun x => D.Q b x i) :=
  measurable_const.mul ((measurable_pi_apply i).comp (D.measW b)).exp

theorem measCost (b : S → ℝ) : Measurable (D.cost b) := by
  unfold cost dualEnergy
  exact Finset.measurable_fun_sum _ fun i _ => (D.measQ b i).sub
    (((measurable_pi_apply i).comp D.meas).mul ((measurable_pi_apply i).comp (D.measW b)))

theorem cost_le (b : S → ℝ) (x : Ω) :
    D.cost b x ≤ dualEnergy D.r (D.m x) (D.L (D.cell x) b) :=
  (adjust_spec (D.K (D.cell x)) D.refPos (D.pos x) (D.L (D.cell x) b)).2.1 _
    (by simp)

theorem positive (b : S → ℝ) (x : Ω) (i : S) : 0 < D.Q b x i :=
  mul_pos (D.refPos i) (exp_pos _)

theorem cost_bound (b : S → ℝ) : ∃ C : ℝ, ∀ x, |D.cost b x| ≤ C := by
  let R (j : P) := ∑ i, (D.r i * exp (D.L j b i) + D.U * |D.L j b i|)
  refine ⟨|slack D.r D.U| + ∑ j, |R j|,?_⟩
  intro x
  have hR : R (D.cell x) ≤ ∑ j, |R j| := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ _))
  have hL : dualEnergy D.r (D.m x) (D.L (D.cell x) b) ≤ R (D.cell x) := by
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (D.L (D.cell x) b i)) (D.pos x i).le
    have h' := mul_le_mul_of_nonneg_right (D.upper x i) (abs_nonneg (D.L (D.cell x) b i))
    linarith
  have he : 0 ≤ D.cost b x + slack D.r D.U :=
    energy_nonneg D.refPos (D.pos x) (D.upper x) (D.W b x)
  have hn : 0 ≤ ∑ j, |R j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [le_abs_self (slack D.r D.U)],
    by linarith [D.cost_le b x, abs_nonneg (slack D.r D.U)]⟩

theorem Q_bound (b : S → ℝ) : ∃ C : ℝ, ∀ x i, D.Q b x i ≤ C := by
  obtain ⟨R,hR⟩ := D.cost_bound b
  refine ⟨2*(R+slack D.r D.U),?_⟩
  intro x i
  have he : D.Q b x i/2 + D.m x i * |D.W b x i| ≤ D.cost b x + slack D.r D.U :=
    coord_bound D.refPos (D.pos x) (D.upper x) (D.W b x) i
  linarith [mul_nonneg (D.pos x i).le (abs_nonneg (D.W b x i)), (abs_le.mp (hR x)).2]

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem intCost (b : S → ℝ) : Integrable (D.cost b) μ := by
  obtain ⟨R,hR⟩ := D.cost_bound b
  exact Integrable.of_bound (D.measCost b).aestronglyMeasurable R
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hR x)

theorem intQ (b : S → ℝ) (i : S) : Integrable (fun x => D.Q b x i) μ := by
  obtain ⟨R,hR⟩ := D.Q_bound b
  exact Integrable.of_bound (D.measQ b i).aestronglyMeasurable R
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (D.positive b x i)]
      exact hR x i)

theorem intM (i : S) : Integrable (fun x => D.m x i) μ :=
  Integrable.of_bound ((measurable_pi_apply i).comp D.meas).aestronglyMeasurable D.U
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (D.pos x i)]
      exact D.upper x i)

end Data
end
end SpatialMemory.Selection
