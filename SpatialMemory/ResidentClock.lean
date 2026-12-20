module
public import SpatialMemory.Strengthened
@[expose] public section
namespace SpatialMemory.Strength
open Set Real
noncomputable section

/-- A nonincreasing comparison function need only have a derivative on the open time interval. -/
theorem residentCompare {T : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T)
    (hc : ContinuousOn g (Icc 1 T))
    (hd : ∀ t ∈ Ioo 1 T, ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    g T ≤ g 1 := by
  have h : AntitoneOn g (Icc 1 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,h,_⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨_,h,h'⟩ := hd t ht
    rwa [h.deriv]
  exact h (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

set_option maxHeartbeats 1000000 in
/-- Bounds on the perturbed clock and its offset. -/
theorem residentClock {T a : ℝ} {e f : ℝ → ℝ} (hT : 1 ≤ T) (ha : a ∈ Icc 0 1)
    (he : ContinuousOn e (Icc 1 T)) (hp : ∀ t ∈ Icc 1 T, 0 < e t) (hi : e 1 = 1)
    (hd : ∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t)
    (hf : ∀ t ∈ Ioo 1 T, 0 ≤ f t ∧ t^4*f t ≤ 1) :
    e T ≤ 1/T+1/T^2 ∧ a*e T ≤ 2/T^2 ∧ 1/T ≤ e T+a ∧
      (a*T ≤ 1 → 1/(exp 1*T) ≤ e T) := by
  have tp := zero_lt_one.trans_le hT
  have ap := ha.1
  have ep := hp T (right_mem_Icc.mpr hT)
  have h1 (t : ℝ) (ht : t ∈ Ioo 1 T) :
      2*t*e t+t^2*(-e t*(e t+a)+f t) ≤ 1+1/t^2-a*t^2*e t := by
    have h : t^2*f t ≤ 1/t^2 := by
      have ht0 := zero_lt_one.trans ht.1
      apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
      linarith only [(hf t ht).2]
    linarith only [h,sq_nonneg (t*e t-1)]
  have h2 := residentCompare (g := fun t => t^2*e t-t+1/t) hT (by
    fun_prop (disch := intro t ht; exact (zero_lt_one.trans_le ht.1).ne')) (by
      intro t ht
      have ht0 := zero_lt_one.trans ht.1
      refine ⟨_, ((((hasDerivAt_id' t).pow 2).mul (hd t ht)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht0.ne'), ?_⟩
      simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,Pi.pow_apply,zero_mul,zero_sub,neg_div]
      have et := hp t (Ioo_subset_Icc_self ht)
      linarith only [h1 t ht,show 0 ≤ a*t^2*e t by positivity])
  simp only [hi,one_pow,mul_one,sub_self,div_one,zero_add] at h2
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    linarith only [h2,show 0 ≤ 1/T by positivity]
  · have H := residentCompare (g := fun t => exp (a*t)*(a*(t^2*e t)-2)) hT (by fun_prop) (by
      intro t ht
      have ht0 := zero_lt_one.trans ht.1
      refine ⟨_, (((hasDerivAt_id' t).const_mul a).exp.mul
        (((((hasDerivAt_id' t).pow 2).mul (hd t ht)).const_mul a).sub_const 2)), ?_⟩
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
      have h : 1/t^2 ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < t^2),one_mul]; nlinarith [ht.1]
      have b := mul_le_mul_of_nonneg_left ((h1 t ht).trans
        (show 1+1/t^2-a*t^2*e t ≤ 2-a*t^2*e t by linarith)) (show 0 ≤ exp (a*t)*a by positivity)
      linarith only [b])
    simp only [hi,one_pow,mul_one] at H
    have b := nonpos_of_mul_nonpos_right (H.trans (mul_nonpos_of_nonneg_of_nonpos
      (exp_pos _).le (show a-2 ≤ 0 by linarith [ha.2]))) (exp_pos _)
    apply (le_div_iff₀ (by positivity : 0 < T^2)).mpr
    linarith only [b]
  · have hne (t) (ht : t ∈ Icc 1 T) : e t+a ≠ 0 := (add_pos_of_pos_of_nonneg (hp t ht) ap).ne'
    have H := residentCompare (g := fun t => 1/(e t+a)-t) hT
      ((continuousOn_const.div (he.add continuousOn_const) hne).sub continuousOn_id) (by
      intro t ht
      have et := hp t (Ioo_subset_Icc_self ht)
      refine ⟨_, (((hasDerivAt_const t (1:ℝ)).div ((hd t ht).add_const a)
        (hne t (Ioo_subset_Icc_self ht))).sub (hasDerivAt_id' t)), sub_nonpos.mpr ?_⟩
      apply (div_le_iff₀ (by positivity : 0 < (e t+a)^2)).mpr
      nlinarith [(hf t ht).1])
    rw [hi] at H
    have b : 1/(1+a) ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < 1+a)]; linarith
    have c : 1/(e T+a) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity : 0 < e T+a)] at c
    rw [div_le_iff₀ tp,mul_comm]
    exact c
  intro ht
  have hne (t) (hs : t ∈ Icc 1 T) : e t ≠ 0 := (hp t hs).ne'
  have H := residentCompare (g := fun t => exp (-a*(t-1))/e t-t) hT
    (((by fun_prop : Continuous (fun t : ℝ => exp (-a*(t-1)))).continuousOn.div he hne).sub
      continuousOn_id) (by
    intro t hs
    have et := hp t (Ioo_subset_Icc_self hs)
    refine ⟨_, ((((((hasDerivAt_id' t).sub_const 1).const_mul (-a)).exp).div
      (hd t hs) et.ne').sub (hasDerivAt_id' t)), sub_nonpos.mpr ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (e t)^2)).mpr
    have b : exp (-a*(t-1)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ap) (sub_nonneg.mpr hs.1.le))
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (e t)),
      mul_nonneg (exp_pos (-a*(t-1))).le (hf t hs).1])
  simp only [hi,sub_self,mul_zero,exp_zero,div_one] at H
  have u : exp (-1) ≤ exp (-a*(T-1)) := exp_le_exp.mpr (by linarith)
  have hh : exp (-a*(T-1))/e T ≤ T := sub_nonpos.mp H
  rw [div_le_iff₀ ep] at hh
  rw [exp_neg] at u
  rw [div_le_iff₀ (by positivity : 0 < exp 1*T)]
  have c := (inv_le_iff_one_le_mul₀ (exp_pos 1)).mp (u.trans hh)
  linarith only [c]

set_option maxHeartbeats 1000000 in
theorem residentDamp {r t x : ℝ} (hr : 0 ≤ r) (ht : 1 ≤ t)
    (hx : x ∈ Icc 0 (1/t^(r+4))) : 0 ≤ x ∧ t^4*x ≤ 1 := by
  have tp := zero_lt_one.trans_le ht
  refine ⟨hx.1,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < t^4)]
  apply hx.2.trans
  rw [← Real.rpow_natCast t 4]
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num; linarith)

theorem residentAt {T a r : ℝ} {e f : ℝ → ℝ}
    (hr : 0 ≤ r) (ha : a ∈ Icc 0 1)
    (he : ContinuousOn e (Icc 1 T)) (hp : ∀ t ∈ Icc 1 T, 0 < e t) (hi : e 1 = 1)
    (hd : ∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t)
    (hf : ∀ t ∈ Ioo 1 T, f t ∈ Icc 0 (1/t^(r+4)))
    (t : ℝ) (ht : t ∈ Icc 1 T) :
    e t ≤ 2/t ∧ a*e t ≤ 2/t^2 ∧ 1/t ≤ e t+a ∧ (a*t ≤ 1 → 1/(exp 1*t) ≤ e t) := by
  have h : Icc 1 t ⊆ Icc 1 T := fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have h' : Ioo 1 t ⊆ Ioo 1 T := fun _ hs => ⟨hs.1,hs.2.trans_le ht.2⟩
  obtain ⟨hu,hv⟩ := residentClock ht.1 ha (he.mono h) (fun s hs => hp s (h hs)) hi
    (fun s hs => hd s (h' hs)) (fun s hs => residentDamp hr hs.1.le (hf s (h' hs)))
  refine ⟨hu.trans ?_,hv⟩
  have tp := zero_lt_one.trans_le ht.1
  field_simp
  linarith [ht.1]

set_option maxHeartbeats 1000000 in
/-- For upper survival bounds use the normalized concentration
    W = c (2 + a^k t)^2 / (e + a)^r.  The two losses pay for the
    two factors of the weight. The forcing contributes at most B / t². -/
theorem residentUpper {k : ℕ} {θ r T a : ℝ} {e c f g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : a ∈ Icc 0 1)
    (he : ContinuousOn e (Icc 1 T)) (hc : ContinuousOn c (Icc 1 T))
    (hp : ∀ t ∈ Icc 1 T, 0 < e t) (hq : ∀ t ∈ Icc 1 T, 0 < c t)
    (hi : e 1 = 1) (hj : c 1 = 1)
    (de : ∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t)
    (dc : ∀ t ∈ Ioo 1 T, HasDerivAt c (-(θ*e t+(e t+a)^k)*(c t-g t)) t)
    (hf : ∀ t ∈ Ioo 1 T, f t ∈ Icc 0 (1/t^(r+4)))
    (hg : ∀ t ∈ Ioo 1 T, g t ∈ Icc 0 (1/t^(r+4)))
    (hr : 0 ≤ r) (hrt : r ≤ θ) :
    c T * (2+a^k*T)^2 ≤ (9+9*(2*θ+3^k))*(e T+a)^r := by
  let B := 9*(2*θ+3^k)
  have ap := ha.1
  have th := hr.trans hrt
  have ak := show a^k ≤ 1 from pow_le_one₀ ap ha.2
  have tp := zero_lt_one.trans_le hT
  have nn : 0 ≤ B := by unfold B; positivity
  have hne (t) (ht : t ∈ Icc 1 T) : e t+a ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hp t ht) ap).ne'
  let W := fun t => c t * (2+a^k*t)^2 / (e t+a)^r
  have H : W T+B/T ≤ W 1+B/1 := by
    apply residentCompare (g := fun t => W t+B/t) hT
    · unfold W
      refine (ContinuousOn.div (hc.mul (by fun_prop)) ?_ ?_).add (continuousOn_const.div
        continuousOn_id fun t ht => (zero_lt_one.trans_le ht.1).ne')
      · exact (he.add continuousOn_const).rpow_const (fun t ht => Or.inl (hne t ht))
      · exact fun t ht => (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (hp t ht) ap) r).ne'
    intro t ht
    have h := Ioo_subset_Icc_self ht
    have et := hp t h
    have ct := hq t h
    have t0 := zero_lt_one.trans ht.1
    have dp : 0 < e t+a := by positivity
    obtain ⟨hu,_,hl,_⟩ := residentAt hr ha he hp hi de hf t h
    have d := (dc t ht).mul ((((hasDerivAt_id' t).const_mul (a^k)).const_add 2).pow 2)
    have hder := d.div (((de t ht).add_const a).rpow_const (p := r) (Or.inl dp.ne'))
      (Real.rpow_pos_of_pos dp r).ne'
    refine ⟨_,hder.add ((hasDerivAt_const t B).div (hasDerivAt_id' t) t0.ne'),?_⟩
    have ed : e t ≤ 2 := hu.trans (div_le_self (by norm_num) ht.1.le)
    have j : θ*e t+(e t+a)^k ≤ 2*θ+3^k := by
      rw [mul_comm 2]
      gcongr
      linarith [ha.2]
    have b : (2+a^k*t)^2 ≤ (3*t)^2 := by
      gcongr
      nlinarith [ht.1]
    have hh : 1/t^r ≤ (e t+a)^r := by
      rw [one_div,← Real.inv_rpow t0.le, ← one_div]
      exact Real.rpow_le_rpow (by positivity) hl hr
    have hforce : (θ*e t+(e t+a)^k)*g t*(2+a^k*t)^2 ≤ B/t^2*(e t+a)^r := by
      have gp := (hg t ht).1
      apply (mul_le_mul (mul_le_mul j (hg t ht).2 gp (by positivity)) b
        (by positivity) (by positivity)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B/t^2))
      rw [Real.rpow_add t0,show t^(4:ℝ) = t^4 by simp]
      unfold B
      field_simp
      ring_nf
      norm_num
    have dK : 2*a^k ≤ (e t+a)^k*(2+a^k*t) := by
      rw [mul_comm 2]
      gcongr <;> nlinarith [show 0 ≤ a^k*t by positivity]
    have loss : 2*a^k + (r*e t)*(2+a^k*t) ≤ (θ*e t+(e t+a)^k)*(2+a^k*t) := by
      linarith only [dK,mul_le_mul_of_nonneg_right hrt (show 0 ≤ e t*(2+a^k*t) by positivity)]
    have hf0 := (hf t ht).1
    have ds : r*f t*(e t+a)^(r-1) ≥ 0 := by positivity
    have rpow : (e t+a)^(r-1)*(e t+a) = (e t+a)^r := by
      rw [← Real.rpow_add_one dp.ne',sub_add_cancel]
    have dif : -((-e t*(e t+a)+f t)*r*(e t+a)^(r-1)) ≤ r*e t*(e t+a)^r := by
      have hrr := congrArg (fun x => r*e t*x) rpow
      change r*e t*((e t+a)^(r-1)*(e t+a)) = r*e t*(e t+a)^r at hrr
      linarith only [ds,hrr]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.mul_apply,Pi.pow_apply,zero_mul,zero_sub,neg_div]
    rw [← sub_eq_add_neg,sub_nonpos,div_le_iff₀ (by positivity : 0 < ((e t+a)^r)^2)]
    linarith only [mul_le_mul_of_nonneg_right hforce (Real.rpow_pos_of_pos dp r).le,
      mul_le_mul_of_nonneg_right loss (show 0 ≤ c t*(2+a^k*t)*(e t+a)^r by positivity),
      mul_le_mul_of_nonneg_left dif (show 0 ≤ c t*(2+a^k*t)^2 by positivity)]
  have init : W 1 ≤ 9 := by
    unfold W
    rw [hj,hi,mul_one,one_mul]
    apply (div_le_self (by positivity) (Real.one_le_rpow (by linarith : 1 ≤ 1+a) hr)).trans
    nlinarith [show 0 ≤ a^k by positivity]
  change c T * (2+a^k*T)^2 ≤ (9+B)*(e T+a)^r
  apply (div_le_iff₀ (by have := hp T (right_mem_Icc.mpr hT); positivity : 0 < (e T+a)^r)).mp
  change W T ≤ 9+B
  rw [div_one] at H
  linarith only [init,H,show 0 ≤ B/T by positivity]

set_option maxHeartbeats 1000000 in
/-- To keep the sharp lower exponent θ, compare θ log (e + a) with log c.
    Their derivatives cancel the linear loss. The remaining loss is
    controlled by the elapsed slow time a^k T and an integrable error. -/
theorem residentLower {k : ℕ} {θ r T a : ℝ} {e c f g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : a ∈ Icc 0 1)
    (he : ContinuousOn e (Icc 1 T)) (hc : ContinuousOn c (Icc 1 T))
    (hp : ∀ t ∈ Icc 1 T, 0 < e t) (hq : ∀ t ∈ Icc 1 T, 0 < c t)
    (hi : e 1 = 1) (hj : c 1 = 1)
    (de : ∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t)
    (dc : ∀ t ∈ Ioo 1 T, HasDerivAt c (-(θ*e t+(e t+a)^k)*(c t-g t)) t)
    (hf : ∀ t ∈ Ioo 1 T, f t ∈ Icc 0 (1/t^(r+4)))
    (hg : ∀ t ∈ Ioo 1 T, g t ∈ Icc 0 (1/t^(r+4)))
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hk : 2 ≤ k) :
    (e T+a)^θ * exp (-(3^k*(a^k*T+1)+θ*(1+log 2))) ≤ c T := by
  have tp := zero_lt_one.trans_le hT
  have ap := ha.1
  have hne (t) (ht : t ∈ Icc 1 T) : e t+a ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hp t ht) ap).ne'
  let W := fun t => θ*log (e t+a)-log (c t)
  have H : W T - 3^k*a^k*T + (3^k+θ)/T ≤ W 1 - 3^k*a^k*1 + (3^k+θ)/1 := by
    apply residentCompare (g := fun t => W t-3^k*a^k*t+(3^k+θ)/t) hT
    · have hw := (continuousOn_const.mul ((he.add continuousOn_const).log hne) :
          ContinuousOn (fun t => θ*log (e t+a)) (Icc 1 T)).sub (hc.log fun t ht => (hq t ht).ne')
      exact (hw.sub (by fun_prop)).add (continuousOn_const.div continuousOn_id
        fun t ht => (zero_lt_one.trans_le ht.1).ne')
    intro t ht
    have h := Ioo_subset_Icc_self ht
    have et := hp t h
    have ct := hq t h
    have t0 := zero_lt_one.trans ht.1
    have dp : 0 < e t+a := by positivity
    obtain ⟨hu,_,hl,_⟩ := residentAt hr ha he hp hi de hf t h
    have d := ((((de t ht).add_const a).log dp.ne').const_mul θ).sub ((dc t ht).log ct.ne')
    refine ⟨_, (d.sub ((hasDerivAt_id' t).const_mul (3^k*a^k))).add
      ((hasDerivAt_const t (3^k+θ)).div (hasDerivAt_id' t) t0.ne'),?_⟩
    have h1 : (e t+a)^k ≤ 3^k*a^k + 3^k/t^2 := by
      rw [show 2/t = 2*(1/t) by ring] at hu
      rcases le_total a (1/t) with ha'|ha'
      · have h2 : e t+a ≤ 3/t := by rw [show 3/t = 3*(1/t) by ring]; linarith only [hu,ha']
        apply (pow_le_pow_left₀ dp.le h2 k).trans
        rw [div_pow]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ ht.1.le hk)).trans (le_add_of_nonneg_left (by positivity))
      have h2 : e t+a ≤ 3*a := by linarith only [hu,ha']
      apply (pow_le_pow_left₀ dp.le h2 k).trans
      rw [mul_pow]
      exact le_add_of_nonneg_right (by positivity)
    have h2 : (-e t*(e t+a)+f t)/(e t+a) ≤ -e t+1/t^2 := by
      apply (div_le_iff₀ dp).mpr
      have u := (residentDamp hr ht.1.le (hf t ht)).2
      have f4 : f t ≤ 1/t^4 := by apply (le_div_iff₀ (by positivity : 0 < t^4)).mpr; rwa [mul_comm]
      have h3 : 1/t^4 ≤ (1/t^2)*(1/t) := by
        rw [div_mul_div_comm,one_mul,← pow_succ]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht.1.le (by decide))
      linarith only [f4,h3,mul_le_mul_of_nonneg_left hl (show 0 ≤ 1/t^2 by positivity)]
    have h3 : -(θ*e t+(e t+a)^k) ≤ -(θ*e t+(e t+a)^k)*(c t-g t)/c t := by
      apply (le_div_iff₀ ct).mpr
      have gp := (hg t ht).1
      linarith only [show 0 ≤ (θ*e t+(e t+a)^k)*g t by positivity]
    simp only [mul_one,zero_mul,zero_sub,neg_div]
    rw [← sub_eq_add_neg,sub_nonpos,add_div ((3:ℝ)^k) θ,show θ/t^2 = θ*(1/t^2) by ring]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hθ,h3]
  have eT := hp T (right_mem_Icc.mpr hT)
  have ep := hq T (right_mem_Icc.mpr hT)
  apply (Real.log_le_log_iff (by positivity) ep).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),Real.log_exp]
  unfold W at H
  rw [hi,hj,Real.log_one,div_one] at H
  linarith only [H,show 0 ≤ (3^k+θ)/T by positivity, show 0 ≤ (3:ℝ)^k*a^k by positivity,
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : 0 < 1+a) (by linarith [ha.2] : 1+a ≤ 2)) hθ]

set_option maxHeartbeats 1000000 in
/-- The constants are uniform in the slow parameter a, the time horizon T and
    the two source functions.  Time here is shifted so that the initial instant is 1. -/
theorem residentBounds (k : ℕ) (θ : ℝ) (hk : 2 ≤ k) (hθ : 3*(k:ℝ)/4 ≤ θ) :
    ∃ d D : ℝ, 0 < d ∧ 2 ≤ D ∧ ∀ (T a : ℝ) (e c f g : ℝ → ℝ),
    1 ≤ T → a ∈ Icc 0 1 → ContinuousOn e (Icc 1 T) → ContinuousOn c (Icc 1 T) →
    (∀ t ∈ Icc 1 T, 0 < e t) → (∀ t ∈ Icc 1 T, 0 < c t) → e 1 = 1 → c 1 = 1 →
    (∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t) →
    (∀ t ∈ Ioo 1 T, HasDerivAt c (-(θ*e t+(e t+a)^k)*(c t-g t)) t) →
    (∀ t ∈ Ioo 1 T, f t ∈ Icc 0 (1/t^(3*(k:ℝ)/4+4))) →
    (∀ t ∈ Ioo 1 T, g t ∈ Icc 0 (1/t^(3*(k:ℝ)/4+4))) →
    e T ≤ 2/T ∧ a*e T ≤ 2/T^2 ∧ (a*T ≤ 1 → 1/(Real.exp 1*T) ≤ e T) ∧
    (a*T ≤ 1 → c T ≤ D/T^(3*(k:ℝ)/4)) ∧
    (1 ≤ a*T → c T ≤ D*a^(3*(k:ℝ)/4)/(1+a^k*T)^2) ∧
    c T ≤ D/T^((3:ℝ)/4) ∧ a^k*c T ≤ D/T^((7:ℝ)/4) ∧
    (1/T^(1/(k:ℝ)) ≤ a → a^k*T ≤ (2:ℝ)^k → d/T^(θ/(k:ℝ)) ≤ c T) := by
  let r := 3*(k:ℝ)/4
  let b := 9+9*(2*θ+3^k)
  let D := max 2 (b*3^r)
  let d := exp (-(3^k*((2:ℝ)^k+1)+θ*(1+log 2)))
  refine ⟨d,D,exp_pos _,le_max_left _ _,?_⟩
  intro T a e c f g hT ha he hc hp hq hi hj de dc hf hg
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have th := hr.trans hθ
  have bp : 0 ≤ b := by unfold b; positivity
  have dp : 0 ≤ D := le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)
  have ap := ha.1
  have tp := zero_lt_one.trans_le hT
  have ep := hp T (right_mem_Icc.mpr hT)
  have cp := hq T (right_mem_Icc.mpr hT)
  obtain ⟨hu,hv,_,hw⟩ := residentAt hr ha he hp hi de hf T (right_mem_Icc.mpr hT)
  refine ⟨hu,hv,hw,?_⟩
  rw [show 2/T = 2*(1/T) by ring] at hu
  have u := residentUpper hT ha he hc hp hq hi hj de dc hf hg hr hθ
  have general (m : ℝ) (hm : 0 ≤ m) (h : e T+a ≤ 3*m) :
      c T * (1+a^k*T)^2 ≤ D*m^r := by
    have up := Real.rpow_le_rpow (by positivity : 0 ≤ e T+a) h hr
    rw [Real.mul_rpow (by norm_num) hm] at up
    apply le_trans _ (le_trans u (le_trans (mul_le_mul_of_nonneg_left up bp) ?_))
    · gcongr
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have early (h : a*T ≤ 1) : c T ≤ D/T^r := by
    have hh := (le_div_iff₀ tp).mpr h
    have h1 := general (1/T) (by positivity) (by linarith)
    rw [Real.div_rpow (by norm_num) tp.le,Real.one_rpow,← mul_div_assoc,mul_one] at h1
    exact le_trans (le_mul_of_one_le_right cp.le (one_le_pow₀
      (le_add_of_nonneg_right (by positivity)))) h1
  have late (h : 1 ≤ a*T) : c T ≤ D*a^r/(1+a^k*T)^2 := by
    have hh := (div_le_iff₀ tp).mpr h
    apply (le_div_iff₀ (by positivity : 0 < (1+a^k*T)^2)).mpr
    exact general a ap (by linarith)
  have bound : c T * (1+a^k*T) ≤ D/T^((3:ℝ)/4) := by
    have mm := general (max (1/T) a) (le_trans ap (le_max_right _ _)) (by
      linarith only [hu,le_max_left (1/T) a,le_max_right (1/T) a])
    apply (le_div_iff₀ (by positivity : 0 < T^((3:ℝ)/4))).mpr
    apply le_of_mul_le_mul_right _ (show 0 < 1+a^k*T by positivity)
    rw [mul_right_comm, mul_assoc (c T), ← sq]
    apply le_trans (mul_le_mul_of_nonneg_right mm (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ dp
    have bound' : (max (1/T) a)^k*T ≤ 1+a^k*T := by
      rcases le_total (1/T) a with h|h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h,div_pow,one_pow,one_div,inv_mul_eq_div]
      apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ a^k*T by positivity))
      rw [div_le_iff₀ (by positivity : 0 < T^k),one_mul]
      simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ k by omega)
    have nh : 0 ≤ max (1/T) a := le_trans ap (le_max_right _ _)
    rw [show r = (k:ℝ)*(3/4) by unfold r;ring,Real.rpow_mul nh,Real.rpow_natCast,
        ← Real.mul_rpow (pow_nonneg nh _) tp.le]
    exact (Real.rpow_le_rpow (by positivity) bound' (by norm_num : (0:ℝ) ≤ 3/4)).trans
      (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (by positivity)) (by norm_num))
  refine ⟨early,late,?_,?_,?_⟩
  · exact (le_mul_of_one_le_right cp.le (le_add_of_nonneg_right (by positivity))).trans bound
  · have h1 : a^k*c T*T ≤ D/T^((3:ℝ)/4) := by linarith only [bound,cp]
    rw [show (7:ℝ)/4=3/4+1 by norm_num,Real.rpow_add_one tp.ne',← div_div]
    exact (le_div_iff₀ tp).mpr h1
  intro low high
  have lower := residentLower hT ha he hc hp hq hi hj de dc hf hg hr th hk
  apply le_trans _ lower
  have h1 : d ≤ exp (-(3^k*(a^k*T+1)+θ*(1+log 2))) := by
    unfold d
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left high (show (0:ℝ) ≤ 3^k by positivity)]
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ 1/T^(1/(k:ℝ)))
    (low.trans (le_add_of_nonneg_left ep.le)) th
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,← Real.rpow_mul tp.le,
    show 1/(k:ℝ)*θ = θ/(k:ℝ) by ring] at h2
  rw [show d/T^(θ/(k:ℝ)) = 1/T^(θ/(k:ℝ))*d by ring]
  exact mul_le_mul h2 h1 (exp_pos _).le (by positivity)

end
end SpatialMemory.Strength
end
