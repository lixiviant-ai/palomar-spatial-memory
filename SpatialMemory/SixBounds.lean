module

public import SpatialMemory.Strengthened

@[expose] public section

namespace SpatialMemory.Strength.Six
open MeasureTheory Set Filter Topology
noncomputable section

/-- Both regeneration powers have the common decay needed in the
resident equations. The amplitude condition uses the larger order. -/
theorem regeneration {t b M A : ℝ} {k n m r : ℕ} (ht : 1 ≤ t)
    (hb : b ∈ Icc 0 (2*M/t^((3:ℝ)/4))) (hM : 1 ≤ M)
    (hA : A ∈ Icc 0 1) (hs : A*(2*M)^max m n ≤ 1)
    (hn : k+6 ≤ n) (hr : 1 ≤ r) :
    A^r*b^n ∈ Icc 0 (1/t^(3*(k:ℝ)/4+4)) := by
  have hb0 := hb.1
  have ha := hA.1
  have tp := zero_lt_one.trans_le ht
  have mp := zero_lt_one.trans_le hM
  have hp : A^r*(2*M)^n ≤ 1 := by
    have h1 : A^r ≤ A := by simpa using pow_le_pow_of_le_one ha hA.2 hr
    exact (mul_le_mul h1 (pow_le_pow_right₀ (by linarith : 1 ≤ 2*M) (le_max_right m n))
      (by positivity) ha).trans hs
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ A^r*(2*M/t^((3:ℝ)/4))^n := by have := hb.2; gcongr
    _ = A^r*(2*M)^n/t^((3:ℝ)/4*n) := by
      rw [div_pow,Real.rpow_mul tp.le,Real.rpow_natCast,mul_div_assoc]
    _ ≤ _ := by
      have h : 3*(k:ℝ)/4+4 ≤ 3/4*(n:ℝ) := by
        have : (k:ℝ)+6 ≤ n := by exact_mod_cast hn
        linarith
      gcongr

/-- Uniform coefficient in the estimate for the regenerating pairs. -/
def regenCost (k : ℕ) (θ D : ℝ) : ℝ :=
  12+2*θ*D+2^k*(2^k*D+D)

lemma monoDecay {t p q C : ℝ} (ht : 1 ≤ t) (hp : p ≤ q) (hC : 0 ≤ C) :
    C/t^q ≤ C/t^p := by gcongr

/-- No time integrals are needed to bound the two positive feedback terms.
Only the weighted estimate on the residual catalyst and the clock enter. -/
theorem regenLoss {a t e c D θ : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (ha : 0 ≤ a) (ht : 1 ≤ t) (hθ : 0 ≤ θ) (_hD : 0 ≤ D)
    (he : e ∈ Icc 0 (2/t)) (hea : a*e ≤ 8/t^2)
    (hc : c ∈ Icc 0 (D/t^((3:ℝ)/4))) (hca : a^k*c ≤ D/t^((7:ℝ)/4)) :
    e*(e+a)+(θ*e+(e+a)^k)*c ≤ regenCost k θ D/t^((7:ℝ)/4) := by
  have tp := zero_lt_one.trans_le ht
  have he0 := he.1
  have hc0 := hc.1
  have he2 := pow_le_pow_left₀ he0 he.2 2
  rw [div_pow] at he2
  have h1 : e*(e+a) ≤ 12/t^((7:ℝ)/4) := by
    have h := monoDecay ht (by norm_num : (7:ℝ)/4 ≤ 2) (by norm_num : (0:ℝ) ≤ 12)
    rw [Real.rpow_two] at h
    exact le_trans (by linarith only [add_le_add he2 hea, show (2:ℝ)^2/t^2+8/t^2=12/t^2 by ring]) h
  have ec : 2/t*(D/t^((3:ℝ)/4)) = 2*D/t^((7:ℝ)/4) := by
    rw [div_mul_div_comm,show t*t^((3:ℝ)/4) = t^((7:ℝ)/4) by
      rw [mul_comm,← Real.rpow_add_one tp.ne']; norm_num]
  have h2 : θ*e*c ≤ 2*θ*D/t^((7:ℝ)/4) := by
    have h := mul_le_mul he.2 hc.2 hc0 (by positivity)
    rw [ec] at h
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hθ).trans (le_of_eq (by ring))
  have ek : e^k ≤ (2:ℝ)^k/t := by
    refine (pow_le_pow_left₀ he0 he.2 k).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) tp (le_self_pow₀ ht (by omega))
  have h3 : e^k*c ≤ 2^k*D/t^((7:ℝ)/4) := by
    have h := mul_le_mul ek hc.2 hc0 (by positivity)
    rw [div_mul_div_comm,show t*t^((3:ℝ)/4) = t^((7:ℝ)/4) by
      rw [mul_comm,← Real.rpow_add_one tp.ne']; norm_num] at h
    exact h
  have h4 : (e+a)^k ≤ 2^k*(e^k+a^k) := by
    rcases le_total a e with h|h
    · calc
        _ ≤ (2*e)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · calc
        _ ≤ (2*a)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h4 hc0
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h3 hca) (show (0:ℝ) ≤ 2^k by positivity)
  unfold regenCost
  rw [← add_div,← mul_div_assoc] at h6
  rw [add_div,add_div]
  linarith only [h1,h2,h5,h6]

/-- Absolute bounds on the two exchange fluxes. All constants are
independent of the length of the time interval and of the prefactor M. -/
def uptakeCost (D J K : ℝ) := K*(2*D+4*J^2*D)
def returnCost (L J : ℝ) := L*(20*J+4)
def feedbackCost (k : ℕ) (θ D : ℝ) := regenCost k θ D + 1 + (2*θ+3^k)

theorem exchangeBounds {a t b c e y z A D J M K L : ℝ} {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (ha : 0 ≤ a) (ht : 1 ≤ t)
    (hA : 0 < A) (hs : A*(2*M) ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hM : 1 ≤ M)
    (hb : b ∈ Icc 0 (2*M/t^((3:ℝ)/4))) (he : e ∈ Icc 0 (2/t))
    (hy : y ∈ Icc 0 (J*M*(1/t^((k:ℝ)/2)+a^((k:ℝ)/2))))
    (hz : z ∈ Icc 0 2) (hc : c ∈ Icc 0 (D/t^((3:ℝ)/4)))
    (hey : e*y ≤ 10*J*M/t^2) (hca : a^k*c ≤ D/t^((7:ℝ)/4)) :
    |K*c*(b-A*y^2)| ≤ uptakeCost D J K*M/t^((3:ℝ)/2) ∧
    |L*e*(y*z-A^(m-1)*b^m)| ≤ returnCost L J*M/t^2 := by
  have tp := zero_lt_one.trans_le ht
  have mp := zero_lt_one.trans_le hM
  have hb0 := hb.1
  have he0 := he.1
  have hc0 := hc.1
  have hz0 := hz.1
  have hy0 := hy.1
  constructor
  · have h0 := hc.2.trans (div_le_self hD (Real.one_le_rpow ht (by norm_num)))
    have ca : c*a^(k:ℝ) ≤ D/t^((7:ℝ)/4) := by rw [Real.rpow_natCast,mul_comm]; exact hca
    have cy := product_flux ha ht (by exact_mod_cast hk : (2:ℝ) ≤ k) hc0 hy0
      (by positivity : 0 ≤ J*M) hy.2 h0 ca
    have small : A*M ≤ 1 := by nlinarith
    have cb := mul_le_mul hc.2 hb.2 hb0 (by positivity)
    rw [div_mul_div_comm,← Real.rpow_add tp,show (3:ℝ)/4+3/4=3/2 by norm_num] at cb
    have cy' : A*(c*y^2) ≤ 4*J^2*D*M/t^((3:ℝ)/2) := by
      refine (mul_le_mul_of_nonneg_left cy hA.le).trans ?_
      rw [← mul_div_assoc]
      refine le_trans ?_ (monoDecay ht (by norm_num : (3:ℝ)/2 ≤ 7/4) (by positivity))
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ 4*J^2*D*M by positivity)]
    rw [abs_mul,abs_of_nonneg (show 0 ≤ K*c by positivity)]
    have hd : |b-A*y^2| ≤ b+A*y^2 := by
      exact (abs_sub b (A*y^2)).trans_eq (congrArg₂ (· + ·) (abs_of_nonneg hb0)
        (abs_of_nonneg (by positivity)))
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ K*c)).trans ?_
    unfold uptakeCost
    exact le_trans (le_of_eq (show K*c*(b+A*y^2) = K*(c*b+A*(c*y^2)) by ring))
      ((mul_le_mul_of_nonneg_left (add_le_add cb cy') hK).trans (le_of_eq (by ring)))
  have rev := reverse_power (k := 3) hA hM ht hm (by omega) hs hb0 hb.2
  have rev' := rev.trans (monoDecay ht (by norm_num : (1:ℝ) ≤ (3:ℕ)/2) (by positivity))
  rw [Real.rpow_one] at rev'
  have h1 := mul_le_mul he.2 rev' (by positivity) (by positivity)
  rw [div_mul_div_comm,← sq] at h1
  have h2 := (mul_le_mul_of_nonneg_right hey hz0).trans
    (mul_le_mul_of_nonneg_left hz.2 (by positivity))
  have hd : |y*z-A^(m-1)*b^m| ≤ y*z+A^(m-1)*b^m := by
    simpa [abs_of_nonneg (show 0 ≤ y*z by positivity),
      abs_of_nonneg (show 0 ≤ A^(m-1)*b^m by positivity)] using abs_sub (y*z) (A^(m-1)*b^m)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ L*e by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ L*e)).trans ?_
  rw [mul_assoc, mul_add e, ← mul_assoc e y z]
  unfold returnCost
  exact (mul_le_mul_of_nonneg_left (add_le_add h2 h1) hL).trans (le_of_eq (by ring))

def sourceCost (k m n : ℕ) (θ D J K L : ℝ) :=
  uptakeCost D J K + m*returnCost L J + n*feedbackCost k θ D

theorem sourceBound {k m n : ℕ} {A K L θ a t b c e y z D J M : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hn : k+6 ≤ n) (ht : 1 ≤ t)
    (ha : a ∈ Icc 0 1) (hA : A ∈ Ioc 0 1)
    (hs : A*(2*M) ≤ 1) (hs' : A*(2*M)^max m n ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hM : 1 ≤ M)
    (hb : b ∈ Icc 0 (2*M/t^((3:ℝ)/4))) (he : e ∈ Icc 0 (2/t))
    (hy : y ∈ Icc 0 (J*M*(1/t^((k:ℝ)/2)+a^((k:ℝ)/2))))
    (hz : z ∈ Icc 0 2) (hc : c ∈ Icc 0 (D/t^((3:ℝ)/4)))
    (hey : e*y ≤ 10*J*M/t^2) (hea : a*e ≤ 8/t^2)
    (hca : a^k*c ≤ D/t^((7:ℝ)/4)) :
    |source m n k A K L θ a b c e y z| ≤ sourceCost k m n θ D J K L*M/t^((3:ℝ)/2) := by
  have tp := zero_lt_one.trans_le ht
  have mp := zero_lt_one.trans_le hM
  have e0 := he.1
  have a0 := ha.1
  have c0 := hc.1
  have ap := hA.1
  obtain ⟨hf,hl⟩ := exchangeBounds hk hm a0 ht ap hs hK hL hD hJ hM hb he hy hz hc hey hca
  have hL' := monoDecay ht (by norm_num : (3:ℝ)/2 ≤ 2)
    (show 0 ≤ returnCost L J*M by unfold returnCost; positivity)
  rw [Real.rpow_two] at hL'
  have hu := regenLoss hk a0 ht hθ hD he hea hc hca
  have hreg (r : ℕ) (hr : 1 ≤ r) : A^r*b^n ∈ Icc 0 (1/t^((7:ℝ)/4)) := by
    have h := regeneration ht hb hM ⟨ap.le,hA.2⟩ hs' hn hr
    exact ⟨h.1,h.2.trans (monoDecay ht (by linarith [Nat.cast_nonneg (α := ℝ) k])
      zero_le_one)⟩
  obtain ⟨hv0,hv⟩ := hreg (n-4) (by omega)
  obtain ⟨hw0,hw⟩ := hreg (n-2) (by omega)
  have hcoef : θ*e+(e+a)^k ≤ 2*θ+3^k := by
    have he' := he.2.trans (div_le_self (by norm_num) ht)
    rw [mul_comm (2:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left he' hθ)
      (pow_le_pow_left₀ (by positivity) (by linarith [ha.2]) _)
  have h0 : 0 ≤ θ*e+(e+a)^k := by positivity
  have huv := add_le_add hv (mul_le_mul hcoef hw hw0 (by positivity))
  have hvw : |e*(e+a)-A^(n-4)*b^n+(θ*e+(e+a)^k)*(c-A^(n-2)*b^n)| ≤
      feedbackCost k θ D/t^((7:ℝ)/4) := by
    unfold feedbackCost
    rw [add_div,add_div]
    rw [← mul_div_assoc,mul_one] at huv
    apply abs_le.mpr
    constructor
    · linarith only [hu, huv, show 0 ≤ e*(e+a) by positivity,
        show 0 ≤ (θ*e+(e+a)^k)*c by positivity]
    · linarith only [hu, huv, hv0, mul_nonneg h0 hw0]
  have hfac : 0 ≤ feedbackCost k θ D := by unfold feedbackCost regenCost; positivity
  have hfinal := hvw.trans (monoDecay ht (by norm_num : (3:ℝ)/2 ≤ 7/4) hfac)
  have hlast := mul_le_mul hA.2 hfinal (abs_nonneg _) zero_le_one
  rw [one_mul] at hlast
  have hlast' := hlast.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hfac hM) (by positivity))
  unfold source sourceCost
  rw [show -K*c*(b-A*y^2) = -(K*c*(b-A*y^2)) by ring,
      show (m:ℝ)*L*e*(y*z-A^(m-1)*b^m) = m*(L*e*(y*z-A^(m-1)*b^m)) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_neg,abs_mul (m:ℝ),abs_mul ((n:ℝ)*A),abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*A),mul_assoc (n:ℝ) A]
  exact (add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left (hl.trans hL') (by positivity)))
    (mul_le_mul_of_nonneg_left hlast' (by positivity))).trans (le_of_eq (by ring))

end
end SpatialMemory.Strength.Six
