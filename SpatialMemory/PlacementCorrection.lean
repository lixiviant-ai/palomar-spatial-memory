module

public import SpatialMemory.PlacementCubic

@[expose] public section
namespace SpatialMemory.Placement

open Real Set
noncomputable section

private theorem combine {r h z a b : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hu : h < 1) (ha : 0 ≤ a)
    (h1 : a^2*(1-h) ≤ 3*r^2*(z-a)) (h2 : 3*r^2*(z-a) ≤ z^2*(1-h))
    (h3 : z^2*h ≤ 3*r^2*(b-z)) (h4 : 3*r^2*(b-z) ≤ b^2*h) :
    a^2 ≤ 3*r^2*(b-a) ∧ 3*r^2*(b-a) ≤ b^2 := by
  have hg : 0 < 3*r^2 := by positivity
  have haz : a ≤ z := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.le)).trans h1) hg
  have hzb : z ≤ b := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) hh.le).trans h3) hg
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haz 2) hh.le
  have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans haz) hzb 2) (sub_nonneg.mpr hu.le)
  constructor <;> linarith

private theorem scalar {a b c m E : ℝ} (hE : 0 < E)
    (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hbm : b ≤ m)
    (hlo : a^2 ≤ E*(b-a)) (hhi : E*(b-a) ≤ b^2) :
    |-(b-a)+c^2/E| ≤ 2*m^3/E^2 := by
  have hab := hac.trans hcb
  have hb := ha.trans hab
  have hm := hb.trans hbm
  have h1 := pow_le_pow_left₀ ha hac 2
  have h2 := pow_le_pow_left₀ (ha.trans hac) hcb 2
  have h3 := hhi.trans (pow_le_pow_left₀ hb hbm 2)
  have h4 := mul_le_mul_of_nonneg_right (show b+a ≤ 2*m by linarith) (sub_nonneg.mpr hab)
  have h5 : (b^2-a^2)*E ≤ 2*m^3 := by
    have h6 : b^2-a^2 ≤ 2*m*(b-a) := by linarith
    linarith [mul_le_mul_of_nonneg_right h6 hE.le,mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 2*m by positivity)]
  have h7 : |-(b-a)*E+c^2| ≤ b^2-a^2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_div_cancel_right₀ (-(b-a)) hE.ne', ← add_div, abs_div, abs_of_pos hE]
  exact (div_le_div_iff₀ hE (by positivity)).mpr (by
    linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h7 hE.le).trans h5) hE.le])

theorem correction {β h t r : ℝ} (hh : 0 < h) (hu : h < 1) (hr : 0 < r)
    (ht : t ∈ Ioo 0 β) (hz : residual β h r t = 0) :
    |t-β*h+(β*h)^2*(1-h)^2/(3*r^2)| ≤ 2*(β*h)^3/(9*r^4) := by
  let s := √t
  let p := √(β-t)
  have hs : 0 < s := sqrt_pos.mpr ht.1
  have hp : 0 < p := sqrt_pos.mpr (sub_pos.mpr ht.2)
  have he : s*(1-h)/r = arctan (p/s * tanh (p*(h/r))) :=
    (div_eq_iff hr.ne').mpr ((sub_eq_zero.mp hz).trans (mul_comm _ _))
  have he' : r*s*tan (s*(1-h)/r) = r*p*tanh (p*h/r) := by
    rw [he,tan_arctan,← mul_div_assoc]
    field_simp
  obtain ⟨h1,h2⟩ := tan_scaled hr hs (sub_pos.mpr hu) (by rw [he]; exact arctan_lt_pi_div_two _)
  obtain ⟨h3,h4⟩ := tanh_scaled hr hp hh
  rw [he',show s^2 = t from sq_sqrt ht.1.le] at h1 h2
  rw [show p^2 = β-t from sq_sqrt (sub_nonneg.mpr ht.2.le)] at h3 h4
  have ha := mul_nonneg ht.1.le (sub_nonneg.mpr hu.le)
  obtain ⟨hlo,hhi⟩ := combine hr hh hu ha h1 h2 h3 h4
  have hlt := (residual_bracket hh ht hr).1.trans_eq hz
  have hle : t ≤ β*h := by linarith [(div_lt_iff₀ hs).mp hlt]
  have hh1 := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hu.le)
  have hh2 : β*h*(1-h) ≤ (β-t)*h := by nlinarith
  have hh3 : (β-t)*h ≤ β*h := by nlinarith [ht.1]
  have hfinal := scalar (by positivity) ha hh1 hh2 hh3 hlo hhi
  rwa [show -((β-t)*h - t*(1-h)) = t-β*h by ring,
       mul_pow (β*h) (1-h), show (3*r^2)^2 = 9*r^4 by ring] at hfinal

