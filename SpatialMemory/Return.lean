module

public import SpatialMemory.Strengthened

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology Real
noncomputable section

/-- Uniform prefactor for the product across both sides of the clock transition. -/
def returnJ (k : ℕ) (D K L : ℝ) : ℝ :=
  1+(4*K*D+4*L)/(L/(2*Real.exp 1)-(k:ℝ)/2)+17*(4*K*D+4*L)

private def phaseX (a : ℝ) (k : ℕ) (t : ℝ) := a^((k:ℝ)/4)*t^((1:ℝ)/4)

private theorem phaseBound {a t : ℝ} (k : ℕ) (ha : 0 < a) (ht : 0 < t) :
    (1+phaseX a k t)^2 ≤ 4*(1+a^k*t)^2 := by
  have hx : 0 ≤ phaseX a k t := by unfold phaseX; positivity
  have he : (phaseX a k t)^4 = a^k*t := by
    unfold phaseX
    rw [mul_pow,← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast ht.le]
    norm_num
  have h : phaseX a k t ≤ 1+a^k*t := by
    rw [← he]
    rcases le_total (phaseX a k t) 1 with hl|hl
    · exact hl.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  rw [show 4*(1+a^k*t)^2 = (2*(1+a^k*t))^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ a^k*t by positivity]) 2

private def primitive (a U : ℝ) (k : ℕ) (t : ℝ) :=
  16*U*a^((k:ℝ)/2)*(phaseX a k t/(1+phaseX a k t))-U/t^((k:ℝ)/2)

private theorem primitiveDeriv {a t U : ℝ} (k : ℕ) (ht : 0 < t) (ha : 0 < a) :
    HasDerivAt (primitive a U k)
      ((4*U*a^(3*(k:ℝ)/4)*t^((1:ℝ)/4)/(1+phaseX a k t)^2
        + (k:ℝ)/2*U/t^((k:ℝ)/2))/t) t := by
  have hx : 0 < phaseX a k t := by unfold phaseX; positivity
  have d : HasDerivAt (phaseX a k) (phaseX a k t/(4*t)) t := by
    have h := ((hasDerivAt_rpow_const (p := (1:ℝ)/4) (Or.inl ht.ne')).const_mul
      (a^((k:ℝ)/4)))
    convert h using 1
    · rfl
    unfold phaseX
    rw [Real.rpow_sub ht,Real.rpow_one]
    ring
  have e := hasDerivAt_rpow_const (p := (k:ℝ)/2) (Or.inl ht.ne')
  have h := ((d.div (d.const_add 1) (by positivity)).const_mul
    (16*U*a^((k:ℝ)/2))).sub ((hasDerivAt_const t U).div e (by positivity))
  convert h using 1
  · rfl
  rw [show 3*(k:ℝ)/4 = (k:ℝ)/2 + (k:ℝ)/4 by ring,Real.rpow_add ha,Real.rpow_sub ht,
    Real.rpow_one]
  unfold phaseX
  field_simp
  ring

/-- The rate condition in Corollary 4.8 gives a strict gap even at L=3k. -/
theorem returnGap {k : ℕ} {L : ℝ} (hk : 2 ≤ k) (hL : 3*(k:ℝ) ≤ L) :
    (k:ℝ)/2 < L/(2*Real.exp 1) := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [lt_div_iff₀ (by positivity : 0 < 2*Real.exp 1)]
  linarith only [hL,mul_lt_mul_of_pos_right Real.exp_one_lt_three kp]

theorem returnJ_ge_one {k : ℕ} {D K L : ℝ} (hD : 1 ≤ D) (hK : 0 < K)
    (hL : 0 < L) (hα : (k:ℝ)/2 < L/(2*Real.exp 1)) : 1 ≤ returnJ k D K L := by
  have hd := zero_lt_one.trans_le hD
  have hdiff := sub_pos.mpr hα
  unfold returnJ
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

private theorem valueCompare {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ x y, HasDerivAt f x t ∧ HasDerivAt g y t ∧ x ≤ y) :
    f b - g b ≤ f a - g a := by
  have h : AntitoneOn (f-g) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf.sub hg)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨x,y,dx,dy,_⟩ := hd t ht
      exact (dx.sub dy).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨x,y,dx,dy,hxy⟩ := hd t ht
    rw [(dx.sub dy).deriv]
    exact sub_nonpos.mpr hxy
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- An explicit bounded antiderivative majorant handles the late input.
Its phase is the fourth root of the time measured in the slower clock. -/
private theorem barrier {a U S : ℝ} {k : ℕ} {y : ℝ → ℝ}
    (hk : 1 ≤ (k:ℝ)/2) (ha : 0 < a) (hu : 0 ≤ U) (hs : 1/a ≤ S)
    (hy : ContinuousOn y (Icc (1/a) S))
    (hd : ∀ t ∈ Ioo (1/a) S, ∃ d, HasDerivAt y d t ∧
      t*d ≤ U*a^(3*(k:ℝ)/4)*t^((1:ℝ)/4)/(1+a^k*t)^2 + U/t^((k:ℝ)/2)) :
    y S ≤ y (1/a) + 17*U*a^((k:ℝ)/2) := by
  have tp : 0 < 1/a := by positivity
  have hc : ContinuousOn (primitive a U k) (Icc (1/a) S) := by
    intro t ht
    exact (primitiveDeriv k (tp.trans_le ht.1) ha).continuousAt.continuousWithinAt
  have cmp := valueCompare hs hy hc (by
    intro t ht
    obtain ⟨d,dd,h⟩ := hd t ht
    have ht0 := tp.trans ht.1
    refine ⟨_,_,dd,primitiveDeriv k ht0 ha,?_⟩
    rw [le_div_iff₀ ht0,mul_comm d]
    apply h.trans
    apply add_le_add
    · have hx : 0 < phaseX a k t := by unfold phaseX; positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (phaseBound k ha ht0)
        (show 0 ≤ U*a^(3*(k:ℝ)/4)*t^((1:ℝ)/4) by positivity)
      linarith only [h1]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hu hk) (by positivity))
  have sp := tp.trans_le hs
  have high : primitive a U k S ≤ 16*U*a^((k:ℝ)/2) := by
    unfold primitive
    apply (sub_le_self _ (by positivity)).trans
    have hx : 0 < phaseX a k S := by unfold phaseX; positivity
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have low : -(U*a^((k:ℝ)/2)) ≤ primitive a U k (1/a) := by
    unfold primitive
    have hx : 0 < phaseX a k (1/a) := by unfold phaseX; positivity
    rw [Real.div_rpow zero_le_one ha.le,Real.one_rpow,one_div (a^((k:ℝ)/2)),div_inv_eq_mul]
    linarith only [show 0 ≤ 16*U*a^((k:ℝ)/2)*
      (phaseX a k (1/a)/(1+phaseX a k (1/a))) by positivity]
  linarith only [high,low,cmp]

private theorem fluxBound {A K L b c e y z : ℝ} {m : ℕ}
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 1/2 ≤ z) :
    (2*K*c*(b-A*y^2)-L*e*(y*z-A^(m-1)*b^m))+L*e*y/2 ≤
    2*K*c*b + L*e*(A^(m-1)*b^m) := by
  linarith only [show 0 ≤ 2*K*c*A*y^2 by positivity,
    mul_nonneg (show 0 ≤ L*e*y by positivity) (sub_nonneg.mpr hz)]

private theorem commonInput {k m : ℕ} {K L A M b c e y z t : ℝ}
    (hm : 2 ≤ m) (hkm : 2*k ≤ 3*m) (hK : 0 < K) (hL : 0 < L)
    (hA : 0 < A) (hM : 1 ≤ M) (hAM : A*(2*M) ≤ 1) (ht : 1 ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ 2*M/t^((3:ℝ)/4)) (hy : 0 ≤ y)
    (hz : 1/2 ≤ z) (he : 0 ≤ e) (he' : e ≤ 2/t) (hc : 0 ≤ c) :
    t*(2*K*c*(b-A*y^2)-L*e*(y*z-A^(m-1)*b^m))+L*t*e*y/2 ≤
    4*K*M*c*t^((1:ℝ)/4) + 4*L*M/t^((k:ℝ)/2) := by
  have tp := zero_lt_one.trans_le ht
  have mp := zero_lt_one.trans_le hM
  have h1 := mul_le_mul_of_nonneg_left
    (fluxBound (m := m) (b := b) hA hK hL hc he hy hz) tp.le
  have h2 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ t*(2*K*c) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul he'
    (reverse_power hA hM ht hm hkm hAM hb hb') (by positivity) (by positivity))
    (show 0 ≤ t*L by positivity)
  have h4 : t*(2*K*c)*(2*M/t^((3:ℝ)/4)) = 4*K*M*c*t^((1:ℝ)/4) := by
    rw [show (1:ℝ)/4 = 1-3/4 by norm_num,Real.rpow_sub tp,Real.rpow_one]
    ring
  have h5 : t*L*(2/t*(2*M/t^((k:ℝ)/2))) = 4*L*M/t^((k:ℝ)/2) := by
    field_simp
    all_goals ring
  rw [h4] at h2
  rw [h5] at h3
  linarith only [h1,h2,h3]

private theorem productBound {k m : ℕ} {D K L A M a S : ℝ} {b c e y z : ℝ → ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : 2*k ≤ 3*m)
    (hD : 1 ≤ D) (hK : 0 < K) (hL : 0 < L) (hα : (k:ℝ)/2 < L/(2*Real.exp 1))
    (hA : 0 < A) (hM : 1 ≤ M) (hAM : A*(2*M) ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hS : 1 ≤ S) (cy : ContinuousOn y (Icc 1 S))
    (iy : y 1 = 1)
    (bounds : ∀ t ∈ Icc 1 S, 0 ≤ b t ∧ b t ≤ 2*M/t^((3:ℝ)/4) ∧ 0 ≤ y t ∧
      z t ∈ Icc (1/2:ℝ) 2 ∧ 0 ≤ e t ∧ e t ≤ 2/t ∧ a*e t ≤ 8/t^2 ∧
      (a*t ≤ 1 → 1/(Real.exp 1*t) ≤ e t) ∧ 0 ≤ c t ∧
      (a*t ≤ 1 → c t ≤ D/t^(3*(k:ℝ)/4)) ∧
      (1 ≤ a*t → c t ≤ D*a^(3*(k:ℝ)/4)/(1+a^k*t)^2))
    (dy : ∀ t ∈ Ioo 1 S, HasDerivAt y (2*K*c t*(b t-A*y t^2)-L*e t*(y t*z t-A^(m-1)*b t^m)) t)
    : y S ≤ returnJ k D K L*M*(1/S^((k:ℝ)/2)+a^((k:ℝ)/2)) := by
  let α := L/(2*Real.exp 1)
  let p := (k:ℝ)/2
  let U := 4*K*D+4*L
  let B := 1+U/(α-p)
  have hp : 1 ≤ p := by
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold p
    linarith
  have hdiff : 0 < α-p := sub_pos.mpr hα
  have mp := zero_lt_one.trans_le hM
  have dp := zero_lt_one.trans_le hD
  have up : 0 < U := by unfold U; positivity
  have bp : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have bp' := zero_lt_one.trans_le bp
  have ap := ha.1
  have sp := zero_lt_one.trans_le hS
  have early (R : ℝ) (hr : R ∈ Icc 1 S) (ear : a*R ≤ 1) :
      y R ≤ B*M/R^p := by
    apply damped_product hr.1 (cy.mono (Icc_subset_Icc_right hr.2))
      (iy.le.trans (one_le_mul_of_one_le_of_one_le bp hM)) hα
    intro t ht
    have ht' : t ∈ Ioo 1 S := ⟨ht.1,ht.2.trans_le hr.2⟩
    have ht0 := zero_lt_one.trans ht.1
    have hta := (mul_le_mul_of_nonneg_left ht.2.le ap).trans ear
    obtain ⟨hb,hb',hy,hz,he,he',_,hE,hc,hC,_⟩ := bounds t (Ioo_subset_Icc_self ht')
    refine ⟨_,dy t ht',?_⟩
    have q := commonInput hm hkm hK hL hA hM hAM ht.1.le hb hb' hy hz.1 he he' hc
    have hd : α ≤ L*t*e t/2 := by
      apply le_trans _ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE hta) (show 0 ≤ L*t by positivity))
        (by norm_num : (0:ℝ) ≤ 2))
      unfold α
      exact le_of_eq (by field_simp)
    have hc' : c t*t^((1:ℝ)/4) ≤ D/t^p := by
      calc
        _ ≤ D/t^(3*(k:ℝ)/4)*t^((1:ℝ)/4) :=
          mul_le_mul_of_nonneg_right (hC hta) (by positivity)
        _ = D/t^(3*(k:ℝ)/4-1/4) := by rw [Real.rpow_sub ht0,div_div_eq_mul_div]; ring
        _ ≤ D/t^p := by
          have h : p ≤ 3*(k:ℝ)/4-1/4 := by unfold p at hp ⊢; linarith
          exact div_le_div_of_nonneg_left dp.le (by positivity) (Real.rpow_le_rpow_of_exponent_le ht.1.le h)
    have hB : U ≤ (α-p)*B := by
      unfold B
      rw [mul_add,mul_div_cancel₀ _ hdiff.ne']
      linarith
    have h1 := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 4*K*M)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB mp.le)
      (by positivity : 0 ≤ t^p)
    change _ + α*y t ≤ (α-p)*(B*M)/t^p
    change _ ≤ _ + 4*L*M/t^p at q
    unfold U at h2
    have h3 := mul_le_mul_of_nonneg_right hd hy
    simp only [div_eq_mul_inv] at q h1 h2 h3 ⊢
    linarith only [q,h1,h2,h3]
  change y S ≤ (B+17*U)*M*(1/S^p+a^p)
  rcases le_or_gt (a*S) 1 with hs|hs
  · apply (early S (right_mem_Icc.mpr hS) hs).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ 17*U)) mp.le) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity)
  have ha' : 0 < a := lt_of_le_of_ne ap (by rintro he; rw [← he,zero_mul] at hs; linarith)
  have lo : 1 ≤ 1/a := (le_div_iff₀ ha').mpr (by simpa using ha.2)
  have hi : 1/a ≤ S := (div_le_iff₀ ha').mpr (by rw [mul_comm]; exact hs.le)
  have h0 := early (1/a) ⟨lo,hi⟩ (by rw [mul_one_div,div_self ha'.ne'])
  rw [Real.div_rpow zero_le_one ha'.le,Real.one_rpow,one_div (a^p),div_inv_eq_mul] at h0
  have h1 := barrier (U := U*M) hp ha' (by positivity) hi
    (cy.mono (Icc_subset_Icc_left lo)) (by
    intro t ht
    have ht' : t ∈ Ioo 1 S := ⟨lo.trans_lt ht.1,ht.2⟩
    have ht0 := zero_lt_one.trans ht'.1
    obtain ⟨hb,hb',hy,hz,he,he',_,_,hc,_,hC⟩ := bounds t (Ioo_subset_Icc_self ht')
    refine ⟨_,dy t ht',?_⟩
    have haT : 1 ≤ a*t := by rw [mul_comm]; exact (div_le_iff₀ ha').mp ht.1.le
    have q := commonInput hm hkm hK hL hA hM hAM ht'.1.le hb hb' hy hz.1 he he' hc
    have hc' := mul_le_mul_of_nonneg_left (hC haT) (show 0 ≤ 4*K*M*t^((1:ℝ)/4) by positivity)
    have h2 : 0 ≤ 4*L*M*a^(3*(k:ℝ)/4)*t^((1:ℝ)/4)/(1+a^k*t)^2 := by positivity
    have h3 : 0 ≤ 4*K*D*M/t^((k:ℝ)/2) := by positivity
    unfold U
    have h4 : 0 ≤ L*t*e t*y t/2 := by positivity
    simp only [div_eq_mul_inv] at q hc' h2 h3 h4 ⊢
    linarith only [q,hc',h2,h3,h4])
  change _ ≤ _ + 17*(U*M)*a^p at h1
  linarith only [h0,h1,show 0 ≤ (B+17*U)*M*(1/S^p) by positivity]

private theorem derivativeTotal {z : ℝ → ℝ} {R S : ℝ}
    (hs : 1 ≤ S) (hr : 0 ≤ R) (cz : ContinuousOn z (Icc 1 S))
    (hd : ∀ t ∈ Ioo 1 S, ∃ d, HasDerivAt z d t ∧ |d| ≤ R/t^2) :
    |z S-z 1| ≤ R := by
  have sp := zero_lt_one.trans_le hs
  have cf : ContinuousOn (fun t => -R/t) (Icc 1 S) :=
    continuousOn_const.div continuousOn_id fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  have df (t : ℝ) (ht : t ∈ Ioo 1 S) :
      HasDerivAt (fun s => -R/s) (R/t^2) t := by
    have tp := zero_lt_one.trans ht.1
    simpa [Pi.div_def] using (hasDerivAt_const t (-R)).div (hasDerivAt_id' t) tp.ne'
  have h1 := valueCompare hs cz cf (by
    intro t ht
    obtain ⟨d,dd,h⟩ := hd t ht
    exact ⟨_,_,dd,df t ht,(abs_le.mp h).2⟩)
  have h2 := valueCompare hs cz.neg cf (by
    intro t ht
    obtain ⟨d,dd,h⟩ := hd t ht
    exact ⟨_,_,dd.neg,df t ht,by linarith only [(abs_le.mp h).1]⟩)
  simp only [Pi.neg_apply,div_one,neg_div] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2,show 0 ≤ R/S by positivity]

/-- From a tentative upper bound for b and the two resident envelopes,
derive pointwise control of the product, its return term and the cofactor. -/
theorem returnBound {k m : ℕ} {D K L A M a S : ℝ} {b c e y z : ℝ → ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : 2*k ≤ 3*m)
    (hD : 1 ≤ D) (hK : 0 < K) (hL : 0 < L) (hα : (k:ℝ)/2 < L/(2*Real.exp 1))
    (hA : 0 < A) (hM : 1 ≤ M) (hAM : A*(2*M) ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hS : 1 ≤ S) (cy : ContinuousOn y (Icc 1 S)) (cz : ContinuousOn z (Icc 1 S))
    (iy : y 1 = 1) (iz : z 1 = 1)
    (bounds : ∀ t ∈ Icc 1 S, 0 ≤ b t ∧ b t ≤ 2*M/t^((3:ℝ)/4) ∧ 0 ≤ y t ∧
      z t ∈ Icc (1/2:ℝ) 2 ∧ 0 ≤ e t ∧ e t ≤ 2/t ∧ a*e t ≤ 8/t^2 ∧
      (a*t ≤ 1 → 1/(Real.exp 1*t) ≤ e t) ∧ 0 ≤ c t ∧
      (a*t ≤ 1 → c t ≤ D/t^(3*(k:ℝ)/4)) ∧
      (1 ≤ a*t → c t ≤ D*a^(3*(k:ℝ)/4)/(1+a^k*t)^2))
    (dy : ∀ t ∈ Ioo 1 S, HasDerivAt y (2*K*c t*(b t-A*y t^2)-L*e t*(y t*z t-A^(m-1)*b t^m)) t)
    (dz : ∀ t ∈ Ioo 1 S, HasDerivAt z (-A*L*e t*(y t*z t-A^(m-1)*b t^m)) t) :
    y S ≤ returnJ k D K L*M*(1/S^((k:ℝ)/2)+a^((k:ℝ)/2)) ∧
    e S*y S ≤ 10*returnJ k D K L*M/S^2 ∧
    |z S-1| ≤ A*M*L*(20*returnJ k D K L+4) := by
  let J := returnJ k D K L
  have dp := zero_lt_one.trans_le hD
  have mp := zero_lt_one.trans_le hM
  have jp : 0 < J := by
    have hdiff := sub_pos.mpr hα
    unfold J returnJ
    positivity
  have hp : 1 ≤ (k:ℝ)/2 := by
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ret (t : ℝ) (ht : t ∈ Icc 1 S) :
      y t ≤ J*M*(1/t^((k:ℝ)/2)+a^((k:ℝ)/2)) :=
    productBound (b := b) (z := z) (c := c) (e := e) hk hm hkm hD hK hL hα hA hM hAM ha
      ht.1 (cy.mono (Icc_subset_Icc_right ht.2)) iy
      (fun s hs => bounds s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs => dy s ⟨hs.1,hs.2.trans_le ht.2⟩)
  have ey (t : ℝ) (ht : t ∈ Icc 1 S) : e t*y t ≤ 10*J*M/t^2 := by
    have tp := zero_lt_one.trans_le ht.1
    obtain ⟨_,_,_,_,he,he',hae,_⟩ := bounds t ht
    have q : 1/t^((k:ℝ)/2) ≤ 1/t := by
      exact one_div_le_one_div_of_le tp (Real.self_le_rpow_of_one_le ht.1 hp)
    have r : a^((k:ℝ)/2) ≤ a := Real.rpow_le_self_of_le_one ha.1 ha.2 hp
    have h1 := mul_le_mul_of_nonneg_left ((ret t ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add q r) (by positivity : 0 ≤ J*M))) he
    have h2 := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 1/t)
    have h3 : e t*(1/t+a) ≤ 10/t^2 := by
      rw [show (2:ℝ)/t*(1/t)=2/t^2 by ring] at h2
      simp only [div_eq_mul_inv] at hae h2 ⊢
      linarith only [hae,h2]
    exact h1.trans ((show e t*(J*M*(1/t+a)) = J*M*(e t*(1/t+a)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ J*M)).trans (le_of_eq (by ring))))
  refine ⟨ret S (right_mem_Icc.mpr hS),ey S (right_mem_Icc.mpr hS),?_⟩
  rw [← iz]
  apply derivativeTotal hS (by change 0 ≤ A*M*L*(20*J+4); positivity) cz
  intro t ht
  have tp := zero_lt_one.trans ht.1
  obtain ⟨hb,hb',hy,hz,he,he',_⟩ := bounds t (Ioo_subset_Icc_self ht)
  refine ⟨_,dz t ht,?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz.2 hy) he
  have h2 := mul_le_mul he' (reverse_power hA hM ht.1.le hm hkm hAM hb hb')
    (by positivity) (by positivity)
  have h3 : e t*(A^(m-1)*b t^m) ≤ 4*M/t^2 := by
    apply h2.trans
    have q := Real.self_le_rpow_of_one_le ht.1.le hp
    calc
      _ ≤ 2/t*(2*M/t) := by gcongr
      _ = _ := by ring
  have h4 : |e t*(y t*z t-A^(m-1)*b t^m)| ≤ (20*J+4)*M/t^2 := by
    have hz0 : 0 ≤ z t := le_trans (by norm_num) hz.1
    have h5 := ey t (Ioo_subset_Icc_self ht)
    have h6 : 0 ≤ 4*M/t^2 := by positivity
    have h7 : 0 ≤ 20*J*M/t^2 := by positivity
    simp only [div_eq_mul_inv] at h3 h5 h6 h7 ⊢
    rw [abs_le]
    constructor
    · linarith only [h3,show 0 ≤ e t*y t*z t by positivity,h7]
    linarith only [h1,h5,show 0 ≤ e t*A^(m-1)*b t^m by positivity,h6]
  rw [mul_assoc (-A*L),abs_mul,neg_mul,abs_neg,abs_of_pos (mul_pos hA hL)]
  apply (mul_le_mul_of_nonneg_left h4 (mul_pos hA hL).le).trans
  change _ ≤ A*M*L*(20*J+4)/t^2
  exact le_of_eq (by ring)

end
end SpatialMemory.Strength
