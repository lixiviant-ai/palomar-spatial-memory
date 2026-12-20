module
public import R4.ResidentStore

@[expose] public section
open Set Real
namespace SpatialMemory.R4
noncomputable section

theorem release_bound {x S A y z : ℝ} (hA : 0 < A) (hs : A ≤ 1/10^30)
    (hx : 0 ≤ x) (hS : 1 ≤ S) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : y ≤ 512000*A*x^2) (h2 : z ≤ 2*x^3/(denom x S)^2) :
    1000*z*y^2+4*A^2*x^4*z ≤ A/(10*S^7) := by
  have hp := zero_lt_one.trans_le hS
  have hd := zero_lt_one.trans_le (denom_one x S)
  have h3 : (S*x)^7 ≤ 16*(denom x S)^2 := by
    have h : (S*x)^7 ≤ 1+(S*x)^8 := by
      rcases le_total (S*x) 1 with h|h
      · exact (pow_le_one₀ (mul_nonneg hp.le hx) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h (show 7 ≤ 8 by decide)).trans (le_add_of_nonneg_left one_pos.le)
    unfold denom
    nlinarith [show 0 ≤ (S*x)^4 by positivity]
  have h4 : z*x^4 ≤ 32/S^7 := by
    calc
      _ ≤ 2*x^3/(denom x S)^2 * x^4 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2*(S*x)^7/((denom x S)^2*S^7) := by field_simp
      _ ≤ 2*(16*(denom x S)^2)/((denom x S)^2*S^7) := by gcongr
      _ = _ := by field_simp; norm_num
  calc
    _ ≤ 1000*z*(512000*A*x^2)^2+4*A^2*x^4*z := by gcongr
    _ = (1000*512000^2+4)*A*A*(z*x^4) := by ring
    _ ≤ (1000*512000^2+4)*A*(1/10^30)*(32/S^7) := by gcongr
    _ ≤ _ := by field_simp; norm_num

theorem resident {A x S : ℝ} (hA : 0 < A) (hs : A ≤ 1/10^30)
    (hx : x ∈ Icc (0:ℝ) 1) (hS : 1 ≤ S) {B z Y : ℝ → ℝ}
    (box : ∀ s ∈ Icc 1 S, B s ∈ Icc 0 (2*A/s^3) ∧ 0 ≤ z s ∧ 0 ≤ Y s)
    (init : z 1 = x^3 ∧ Y 1 = 0)
    (cz : ContinuousOn z (Icc 1 S)) (cy : ContinuousOn Y (Icc 1 S))
    (dz : ∀ s ∈ Ioo 1 S, HasDerivAt z (4*s^3*x^4*(B s^4/A^2 - z s)) s)
    (dy : ∀ s ∈ Ioo 1 S, HasDerivAt Y (8000*s^3*z s*(B s - Y s^2)) s) :
    ((S*x)^4 ≤ 2 → x^3/9 ≤ z S) ∧
      1000*z S*(Y S)^2 + 4*A^2*x^4*z S ≤ A/(10*S^7) := by
  have hc := catalyst_ceiling hA hs hx hS (fun s h => (box s h).1) init.1 cz dz
  have hr := reservoir_ceiling hA hx.1 hS
    (fun s h => ⟨(box s h).1.2,(box s h).2.1⟩) hc init.2 cy dy
  obtain ⟨_,hz,hy⟩ := box S (right_mem_Icc.mpr hS)
  exact ⟨catalyst_floor hA hx hS init.1 cz dz,
    release_bound hA hs hx.1 hS hy hz hr (hc S (right_mem_Icc.mpr hS))⟩

end
end SpatialMemory.R4
