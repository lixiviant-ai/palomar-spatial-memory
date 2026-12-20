module

public import SpatialMemory.SelectionMeasurable

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section

variable {S : Type*} [Fintype S]

def adjust (K : Submodule ℝ (S → ℝ)) (r m c : S → ℝ) :=
  c + selected K (tilt r c) m

theorem adjust_spec (K : Submodule ℝ (S → ℝ)) {r m : S → ℝ}
    (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i) (c : S → ℝ) :
    let w := adjust K r m c
    w - c ∈ K ∧
    (∀ z : S → ℝ, z - c ∈ K → dualEnergy r m w ≤ dualEnergy r m z) ∧
    (∀ v ∈ K, v ⬝ᵥ (tilt r w - m) = 0) := by
  have hq (i) : 0 < tilt r c i := mul_pos (hr i) (exp_pos _)
  obtain ⟨hw, hl, hs⟩ := selected_spec K hq hm
  have eq (z : S → ℝ) : dualEnergy r m (c+z) =
      dualEnergy (tilt r c) m z - ∑ i, m i*c i := by
    unfold dualEnergy
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, exp_add]
    unfold tilt
    ring
  have he : tilt r (adjust K r m c) = tilt (tilt r c) (selected K (tilt r c) m) := by
    ext i; simp [adjust,tilt,exp_add,mul_assoc]
  refine ⟨by simpa [adjust] using hw,?_,by rw [he]; exact hs⟩
  intro z hz
  have h := hl (z-c) hz
  rw [← sub_add_cancel z c, add_comm (z-c) c, eq,adjust,eq]
  linarith

theorem tangent {r m : S → ℝ} (hr : ∀ i, 0 < r i) (w z : S → ℝ) :
    dualEnergy r m w + (z-w) ⬝ᵥ (tilt r w - m) ≤ dualEnergy r m z := by
  unfold dualEnergy dotProduct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z i-w i))
    (mul_pos (hr i) (exp_pos (w i))).le
  rw [mul_assoc _ _ (exp _),← exp_add,show w i + (z i-w i) = z i by ring] at h
  simp only [tilt,Pi.sub_apply]
  linarith

def slack (r : S → ℝ) (U : ℝ) :=
  ∑ i, |2*U*(1-log (2*U/(r i/2)))|

theorem coord_bound {r m : S → ℝ} {U : ℝ} (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    (hu : ∀ i, m i ≤ U) (w : S → ℝ) (i : S) :
    tilt r w i / 2 + m i * |w i| ≤ dualEnergy r m w + slack r U := by
  have hn (j) : 0 ≤ tilt r w j / 2 + m j * |w j| :=
    add_nonneg (half_pos (mul_pos (hr j) (exp_pos _))).le (mul_nonneg (hm j).le (abs_nonneg _))
  have h := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  refine h.trans ?_
  unfold dualEnergy slack
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hU := (hm j).trans_le (hu j)
  have h1 := dualBound (r j/2) U (w j) (half_pos (hr j)) hU
  have h2 := mul_le_mul_of_nonneg_right (hu j) (show 0 ≤ |w j|+w j by linarith [neg_le_abs (w j)])
  unfold tilt
  linarith

theorem energy_nonneg {r m : S → ℝ} {U : ℝ} (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    (hu : ∀ i, m i ≤ U) (w : S → ℝ) :
    0 ≤ dualEnergy r m w + slack r U := by
  by_cases hs : Nonempty S
  · obtain ⟨i⟩ := hs
    exact (add_nonneg (half_pos (mul_pos (hr i) (exp_pos _))).le
      (mul_nonneg (hm i).le (abs_nonneg _))).trans (coord_bound hr hm hu w i)
  · have := not_nonempty_iff.mp hs
    simp [dualEnergy,slack]

end
end SpatialMemory.Selection

