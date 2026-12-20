module

public import SpatialMemory.SelectionData
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]

namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)

def mass (u : Ω → S → ℝ) (j : P) (i : S) :=
  ∫ x, {x | D.cell x = j}.indicator (fun x => u x i) x ∂μ

def pair (u : Ω → S → ℝ) (c : P → S → ℝ) :=
  ∑ j, ∑ i, c j i * D.mass μ u j i

theorem integrate {u : Ω → S → ℝ} (hi : ∀ i, Integrable (fun x => u x i) μ)
    (c : P → S → ℝ) :
    Integrable (fun x => c (D.cell x) ⬝ᵥ u x) μ ∧
    (∫ x, c (D.cell x) ⬝ᵥ u x ∂μ) = D.pair μ u c := by
  classical
  let f := fun (j : P) (i : S) (x : Ω) =>
    c j i * {x | D.cell x = j}.indicator (fun x => u x i) x
  have ht (j i) : Integrable (f j i) μ :=
    ((hi i).indicator (D.measurable j)).const_mul _
  have he : (fun x => c (D.cell x) ⬝ᵥ u x) =
      (fun x => ∑ j, ∑ i, f j i x) := by
    ext x
    rw [Finset.sum_eq_single (D.cell x)]
    · simp [dotProduct,f]
    · intro j _ hj
      simp [f,hj.symm]
    · simp
  rw [he]
  have hj (j) : Integrable (fun x => ∑ i, f j i x) μ :=
    integrable_finsetSum _ fun i _ => ht j i
  refine ⟨integrable_finsetSum _ (fun j _ => hj j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => ht j i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_const_mul _ _

end Data
end
end SpatialMemory.Selection

