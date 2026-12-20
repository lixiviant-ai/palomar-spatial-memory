module

public import R4.Clock
public import R4.Space
public import R4.Compare

@[expose] public section
namespace SpatialMemory.R4
open Set
noncomputable section

def roof (A t x : ℝ) := W A (clock A t) x

def loadW (A t x : ℝ) :=
  Ws A (clock A t) x * (A^2/(4*(clock A t)^3)) - Wxx A (clock A t) x

theorem roof_cont (A T : ℝ) : Cont T (roof A) := by
  intro p hp
  have hp' : 0 < clock A p.1 := zero_lt_one.trans_le (clock_one hp.1.1)
  have hc := clock_cont A
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun z : ℝ × ℝ => roof A z.1 z.2) p
  unfold roof W φ
  fun_prop (disch := positivity)

theorem loadW_cont (A T : ℝ) : Cont T (loadW A) := by
  intro p hp
  have hp' : 0 < clock A p.1 := zero_lt_one.trans_le (clock_one hp.1.1)
  have hc := clock_cont A
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun z : ℝ × ℝ => loadW A z.1 z.2) p
  unfold loadW Ws Wxx φ φx φxx
  fun_prop (disch := positivity)

theorem roof_test {A : ℝ} (hA : 0 < A) (T : ℝ) :
    Test T (fun t x => roof A t x - A/2) (loadW A) := by
  refine ⟨(roof_cont A T).sub continuousOn_const,?_⟩
  intro t ht
  have hs : 1 ≤ clock A t := clock_one ht.1.le
  refine ⟨Wx A (clock A t),Wxx A (clock A t),?_,?_,?_⟩
  · simp [Wx,φx]
  · have hp := zero_lt_one.trans_le hs
    unfold Wx φx
    apply mul_nonneg (by positivity)
    rw [mul_one,sub_nonneg,le_div_iff₀ (by positivity)]
    linarith [one_le_pow₀ (n := 4) hs]
  intro x _
  refine ⟨?_,(W_deriv_x A _ x hs).sub_const (A/2),W_deriv_xx A _ x hs⟩
  unfold loadW
  rw [show ∀ a b : ℝ, a + (b - a) = b by intros; ring]
  exact ((W_deriv_s A _ x hs).comp t (clock_deriv ht.1.le)).sub_const (A/2)

end
end SpatialMemory.R4
