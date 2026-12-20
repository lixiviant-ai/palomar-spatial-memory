module

public import SpatialMemory.SelectionIntegrals
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]

namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)

theorem Wmem (b : S → ℝ) (x : Ω) :
    D.W b x - D.L (D.cell x) b ∈ D.K (D.cell x) :=
  (adjust_spec _ D.refPos (D.pos x) _).1

theorem local_pair (b : S → ℝ) (x : Ω) (k : S → ℝ) (hk : k ∈ D.K (D.cell x)) :
    k ⬝ᵥ (D.Q b x - D.m x) = 0 :=
  (adjust_spec _ D.refPos (D.pos x) _).2.2 k hk

theorem minorant (a b : S → ℝ) (x : Ω) :
    D.cost a x + D.L (D.cell x) (b-a) ⬝ᵥ (D.Q a x - D.m x) ≤ D.cost b x := by
  have he := D.local_pair a x _ ((D.K (D.cell x)).sub_mem (D.Wmem b x) (D.Wmem a x))
  have ht : D.cost a x + (D.W b x - D.W a x) ⬝ᵥ (D.Q a x - D.m x) ≤ D.cost b x :=
    tangent D.refPos _ _
  simp only [map_sub, sub_dotProduct] at he ht ⊢
  linarith

def growth (v : S → ℝ) (t : ℝ) (j : P) (i : S) := exp (t * D.L j v i) - 1

theorem majorant (a v : S → ℝ) (t : ℝ) (x : Ω) :
    D.cost (a+t • v) x ≤ D.cost a x + D.growth v t (D.cell x) ⬝ᵥ D.Q a x -
      (t • D.L (D.cell x) v) ⬝ᵥ D.m x := by
  let w := D.W a x
  let l := t • D.L (D.cell x) v
  have hc : w+l-D.L (D.cell x) (a+t • v) ∈ D.K (D.cell x) := by
    rw [map_add,map_smul]
    unfold l
    rw [add_sub_add_right_eq_sub]
    exact D.Wmem a x
  refine ((adjust_spec _ D.refPos (D.pos x) _).2.1 _ hc).trans ?_
  change dualEnergy D.r (D.m x) (w+l) ≤ dualEnergy D.r (D.m x) w +
    D.growth v t (D.cell x) ⬝ᵥ tilt D.r w - l ⬝ᵥ D.m x
  unfold dualEnergy dotProduct
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [growth, tilt, l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, exp_add]
  exact le_of_eq (by ring)

variable [IsFiniteMeasure μ]

theorem supporting (a b : S → ℝ) :
    D.envelope μ a + D.pair μ (D.Q a - D.m) (fun j => D.L j (b-a)) ≤ D.envelope μ b := by
  have hint (i) : Integrable (fun x => (D.Q a - D.m) x i) μ :=
    (D.intQ μ a i).sub (D.intM μ i)
  obtain ⟨hi,he⟩ := D.integrate μ hint (fun j => D.L j (b-a))
  have h := integral_mono ((D.intCost μ a).add hi) (D.intCost μ b)
    (fun x => D.minorant a b x)
  rw [integral_add' (D.intCost μ a) hi, he] at h
  exact h

theorem lsc : LowerSemicontinuous (D.envelope μ) := by
  intro a y hy
  let f := fun b => D.envelope μ a + D.pair μ (D.Q a - D.m) (fun j => D.L j (b-a))
  have hc : Continuous f := by
    have hL (j) := (D.L j).continuous_of_finiteDimensional
    unfold f pair
    fun_prop
  have hf : f a = D.envelope μ a := by simp [f,pair]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hy.trans_eq hf.symm))] with b hb
  exact lt_of_lt_of_le (show y < f b from hb) (D.supporting μ a b)

theorem above (a v : S → ℝ) (t : ℝ) :
    D.envelope μ (a+t • v) ≤ D.envelope μ a + D.pair μ (D.Q a) (D.growth v t)
      - D.pair μ D.m (fun j => t • D.L j v) := by
  obtain ⟨hi,he⟩ := D.integrate μ (D.intQ μ a) (D.growth v t)
  obtain ⟨hj,hf⟩ := D.integrate μ (D.intM μ) (fun j => t • D.L j v)
  have h := integral_mono (D.intCost μ (a+t • v)) (((D.intCost μ a).add hi).sub hj)
    (fun x => D.majorant a v t x)
  rw [integral_sub' ((D.intCost μ a).add hi) hj, integral_add' (D.intCost μ a) hi, he,hf] at h
  exact h

end Data
end
end SpatialMemory.Selection

