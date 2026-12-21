module
public import SpatialMemory.TransferOrders
public import SpatialMemory.Structure
@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Transfer
variable {Ω V F : Type} [MeasurableSpace Ω] [Fintype V]

/-- The ordered-cut inequality is a test of the actual reaction field on
the whole box, including activities equal to the upper threshold. -/
theorem orderedCuts [Nonempty V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : F → Ω → Set V) [∀ f x, DecidablePred (· ∈ A f x)]
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) (r : V → ℝ)
    (R : Ω → (V → ℝ) → V → ℝ) (U : V → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (hu : ∀ f t, 0 < t → ∀ x i, u f t x i ∈ Icc 0 (U i))
    (cut : ∀ f x (v : V → ℝ), (∀ i, v i ∈ Icc 0 (U i)) →
      ∀ z ∈ Ioo (0:ℝ) 1,
      0 ≤ ∑ i, if i ∈ A f x ∧ v i < level r n z i then R x v i / n i else 0)
    (test : ∀ f z, z ∈ Ioo (0:ℝ) 1 →
      (∀ t, 0 < t → Integrable (fun x => shortfall r n z (A f x) (u f t x)) μ) ∧
      ∀ s t, 0 < s → s ≤ t →
        let flux := fun (a : ℝ) (x : Ω) => ∑ i,
          if i ∈ A f x ∧ u f a x i < level r n z i then R x (u f a x) i / n i else 0
        (∀ᵐ a ∂volume.restrict (Ioc s t), Integrable (flux a) μ) ∧
        IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Ioc s t) volume ∧
        budget μ r n z (A f) (u f t) - budget μ r n z (A f) (u f s) ≤
          -(∫ a in Ioc s t, ∫ x, flux a x ∂μ))
    (heat : HigherHeat μ A u n) (ha : Act μ A u) : Tail μ A u := by
  apply tail_of_comparison hn hr (fun f t ht x i => (hu f t ht x i).1) _ heat ha
  intro f z hz hz'
  obtain ⟨hi,hb⟩ := test f z ⟨hz,hz'⟩
  refine ⟨hi,?_⟩
  intro s hs t _ hst
  apply sub_nonpos.mp
  apply (hb s t hs hst).2.2.trans
  apply neg_nonpos.mpr
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha'
  exact integral_nonneg (fun x => cut f x _ (hu f a (lt_trans hs ha'.1) x) z ⟨hz,hz'⟩)

/-- A positive core controls the entire energy, including the mean. -/
theorem coreDecay {E : ℝ → ℝ} {a g d c P : ℝ} (hg : 0 < g) (_hd : 0 < d)
    (_hc : 0 < c) (_hp : 0 < P) (ha : 0 < a)
    (hdiff : a*((1+2/g)*P) ≤ d) (hcore : a*(2/g) ≤ c)
    (cont : ContinuousOn E (Ici 0))
    (energy : ∀ t > 0, ∃ D G V W J : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ D ≤ -d*G-c*J ∧ HasDerivAt E D t ∧
      E t ≤ V + W ∧ V ≤ P*G ∧ g*W ≤ 2*V + 2*J) :
    ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-a*t) := by
  have H : AntitoneOn (fun t => Real.exp (a*t)*E t) (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) ((by fun_prop : Continuous
      (fun t : ℝ => Real.exp (a*t))).continuousOn.mul cont)
    · rw [interior_Ici]
      intro t ht
      obtain ⟨D,_,_,_,_,_,_,_,he,_⟩ := energy t ht
      exact (((hasDerivAt_id' t).const_mul a).exp.mul he).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    obtain ⟨D,G,V,W,J,hG,hQ,hD,he,he1,hv,hw⟩ := energy t ht
    rw [(((hasDerivAt_id' t).const_mul a).exp.mul he).deriv]
    have hb : E t ≤ (1+2/g)*P*G + (2/g)*J := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left he1 hg.le,mul_le_mul_of_nonneg_left hv hg.le]
    have H1 := mul_le_mul_of_nonneg_right hdiff hG
    have H2 := mul_le_mul_of_nonneg_right hcore hQ
    have H3 := mul_le_mul_of_nonneg_left hb ha.le
    have H4 : a*E t+D ≤ 0 := by linarith
    simpa only [mul_one,mul_add,mul_assoc] using
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (a*t)).le H4
  intro t ht
  have h := H (show (0:ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  simp only [mul_zero,Real.exp_zero,one_mul] at h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real

/-- A time rescaling p = k/2. The comparison uses the strict gap α-p,
including the endpoints of the initial interval. -/
theorem damped_product {y : ℝ → ℝ} {S p α B : ℝ}
    (hs : 1 ≤ S) (hy : ContinuousOn y (Icc 1 S)) (hi : y 1 ≤ B)
    (_ha : p < α)
    (h : ∀ t ∈ Ioo 1 S, ∃ d, HasDerivAt y d t ∧
      t*d + α*y t ≤ (α-p)*B / t^p) :
    y S ≤ B/S^p := by
  let f := fun t : ℝ => B*t^(α-p) - t^α*y t
  have hf : ContinuousOn f (Icc 1 S) := by
    unfold f
    fun_prop (disch := intro t ht; exact (zero_lt_one.trans_le ht.1).ne')
  have hm : MonotoneOn f (Icc 1 S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hd,_⟩ := h t ht
      have tp := zero_lt_one.trans ht.1
      exact (((hasDerivAt_rpow_const (p := α-p) (Or.inl tp.ne')).const_mul B).sub
        ((hasDerivAt_rpow_const (p := α) (Or.inl tp.ne')).mul hd)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hd,hle⟩ := h t ht
      have tp := zero_lt_one.trans ht.1
      have H := ((hasDerivAt_rpow_const (p := α-p) (Or.inl tp.ne')).const_mul B).sub
        ((hasDerivAt_rpow_const (p := α) (Or.inl tp.ne')).mul hd)
      rw [show deriv f t = _ from H.deriv]
      simp only [Real.rpow_sub tp, Real.rpow_one]
      have HH := mul_le_mul_of_nonneg_left hle (show 0 ≤ t^α/t by positivity)
      field_simp at HH ⊢
      nlinarith only [mul_le_mul_of_nonneg_left HH (show 0 ≤ t^α by positivity)]
  have H := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have sp := zero_lt_one.trans_le hs
  simp only [f,Real.one_rpow,one_mul,mul_one,Real.rpow_sub sp] at H
  rw [le_div_iff₀ (by positivity)]
  have h0 : S^α*y S ≤ B*(S^α/S^p) := by linarith
  field_simp at h0
  nlinarith

/-- Reverse production from m copies of the mobile decays sufficiently
quickly at the switching time for every 3m ≥ 2k. -/
theorem reverse_power {A M T b : ℝ} {m k : ℕ} (hA : 0 < A) (hM : 1 ≤ M)
    (ht : 1 ≤ T) (hm : 2 ≤ m) (hk : 2*k ≤ 3*m) (hs : A*(2*M) ≤ 1)
    (hb : 0 ≤ b) (hu : b ≤ 2*M / T^((3:ℝ)/4)) :
    A^(m-1)*b^m ≤ 2*M / T^((k:ℝ)/2) := by
  have tp := zero_lt_one.trans_le ht
  have mp := zero_lt_one.trans_le hM
  calc
    _ ≤ A^(m-1)*(2*M / T^((3:ℝ)/4))^m := by gcongr
    _ = (A*(2*M))^(m-1)*(2*M) / T^((3:ℝ)/4 * m) := by
      rw [div_pow,Real.rpow_mul tp.le,Real.rpow_natCast,mul_pow A (2*M), ← mul_div_assoc]
      rw [mul_assoc (A^(m-1)), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    _ ≤ 1*(2*M)/T^((k:ℝ)/2) := by
      have he : (k:ℝ)/2 ≤ 3/4*m := by
        have : 2*(k:ℝ) ≤ 3*m := by exact_mod_cast hk
        linarith
      have hp := pow_le_one₀ (by positivity : 0 ≤ A*(2*M)) hs (n := m-1)
      gcongr
    _ = _ := by ring

/-- The late product must retain the entire power a^(k/2). -/
theorem product_flux {a T k c y B D : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) (hk : 2 ≤ k)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (_hb : 0 ≤ B)
    (h : y ≤ B*(1/T^(k/2) + a^(k/2))) (h0 : c ≤ D)
    (h1 : c*a^k ≤ D / T^((7:ℝ)/4)) :
    c*y^2 ≤ 4*B^2*D/T^((7:ℝ)/4) := by
  have tp := zero_lt_one.trans_le ht
  have hd := hc.trans h0
  have sq (x : ℝ) (hx : 0 ≤ x) : (x^(k/2))^2 = x^k := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have he : (1/T^(k/2)+a^(k/2))^2 ≤ 2*(1/T^k+a^k) := by
    have H := sq_nonneg (1/T^(k/2)-a^(k/2))
    rw [← sq T tp.le,← sq a ha,show 1/(T^(k/2))^2=(1/T^(k/2))^2 by rw [div_pow,one_pow]]
    nlinarith
  have H : c*(1/T^k) ≤ D / T^((7:ℝ)/4) := by
    rw [← mul_div_assoc,mul_one]
    have hh : (7:ℝ)/4 ≤ k := by linarith
    gcongr
  calc
    _ ≤ c*(B*(1/T^(k/2)+a^(k/2)))^2 := by gcongr
    _ = B^2*(c*(1/T^(k/2)+a^(k/2))^2) := by ring
    _ ≤ B^2*(c*(2*(1/T^k+a^k))) := by gcongr
    _ ≤ _ := by
      rw [show c*(2*(1/T^k+a^k)) = 2*(c*(1/T^k)+c*a^k) by ring]
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add H h1) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg B))
      exact le_of_eq (by ring)

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real

/-- Damping until T=1/a followed by an integrable source. In particular
the full switching power is retained in the late estimate. -/
theorem switching {y dy G : ℝ → ℝ} {S a p α B R : ℝ}
    (hs : 1 ≤ S) (ha : a ∈ Icc (0:ℝ) 1) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hp : p < α) (hc : ContinuousOn y (Icc 1 S)) (hi : y 1 ≤ B)
    (hd : ∀ t ∈ Ioo 1 S, HasDerivAt y (dy t) t)
    (early : ∀ t ∈ Ioo 1 S, a*t ≤ 1 → t*dy t + α*y t ≤ (α-p)*B/t^p)
    (late : 1 < a*S → IntervalIntegrable dy volume (1/a) S ∧
      IntervalIntegrable G volume (1/a) S ∧ (∀ t ∈ Icc (1/a) S, dy t ≤ G t) ∧
      (∫ t in (1/a)..S, G t) ≤ R*a^p) :
    y S ≤ (B+R)*(1/S^p+a^p) := by
  have sp := zero_lt_one.trans_le hs
  have h0 := ha.1
  have first (t : ℝ) (ht : t ∈ Icc 1 S) (hat : a*t ≤ 1) : y t ≤ B/t^p := by
    apply damped_product ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) hi hp
    intro v hv
    have hl : v ∈ Ioo 1 S := ⟨hv.1,hv.2.trans_le ht.2⟩
    exact ⟨dy v,hd v hl,early v hl ((mul_le_mul_of_nonneg_left hv.2.le h0).trans hat)⟩
  rcases le_or_gt (a*S) 1 with h|h
  · refine (first S ⟨hs,le_rfl⟩ h).trans ?_
    rw [show B/S^p=B*(1/S^p) by ring]
    exact mul_le_mul (le_add_of_nonneg_right hr) (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  have ap : 0 < a := lt_of_le_of_ne h0 (by intro he; rw [← he,zero_mul] at h; linarith)
  have lo : 1 ≤ 1/a := (le_div_iff₀ ap).mpr (by simpa using ha.2)
  have up : 1/a ≤ S := (div_le_iff₀ ap).mpr (by linarith)
  have k := first _ ⟨lo,up⟩ (by rw [mul_one_div,div_self ap.ne'])
  rw [Real.div_rpow zero_le_one ap.le,Real.one_rpow,one_div (a ^ p),div_inv_eq_mul] at k
  obtain ⟨hdy,hg,hbnd,hint⟩ := late h
  have hh := (intervalIntegral.integral_mono_on up hdy hg hbnd).trans hint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le up
    (hc.mono (Icc_subset_Icc_left lo)) (fun t ht => hd t ⟨lo.trans_lt ht.1,ht.2⟩) hdy] at hh
  nlinarith only [hh,k,show 0 ≤ (B+R)*(1/S^p) by positivity]

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real

/-- Physical reaction field in the order B,Y,Z,C,E,D.
f and l are the two exchange fluxes, g removes the pair E+D,
and j is the sum of the two catalyzed C losses. -/
def flux (m n f l g j : ℝ) : Fin 6 → ℝ :=
  ![-f+m*l+n*(g+j),2*f-l,-l,-j,-g,-g]

theorem charge (m n f l g j : ℝ) :
    let v := flux m n f l g j
    v 0 + v 1/2 + (m-1/2)*v 2 + n*v 3 + n/2*(v 4+v 5) = 0 ∧ v 5-v 4 = 0 := by
  simp [flux]
  ring

/-- Exact mobile source with scaled concentrations and both reverse orders. -/
def source (m n k : ℕ) (A K L θ a b c e y z : ℝ) :=
  -K*c*(b-A*y^2) + m*L*e*(y*z-A^(m-1)*b^m) +
    n*A*(e*(e+a)-A^(n-4)*b^n+(θ*e+(e+a)^k)*(c-A^(n-2)*b^n))

theorem positiveSource (m n k : ℕ) {A K L θ a b c e y z : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : z ≤ 2) :
    source m n k A K L θ a b c e y z ≤
    -K*c*b + K*A*(c*y^2) + 2*m*L*(e*y) + n*A*(e*(e+a)+(θ*e+(e+a)^k)*c) := by
  have h1 : y*z-A^(m-1)*b^m ≤ 2*y := by
    nlinarith [show 0 ≤ A^(m-1)*b^m by positivity]
  have h2 : e*(e+a)-A^(n-4)*b^n+(θ*e+(e+a)^k)*(c-A^(n-2)*b^n) ≤
      e*(e+a)+(θ*e+(e+a)^k)*c := by
    have hu := mul_le_mul_of_nonneg_left
      (sub_le_self c (by positivity : 0 ≤ A^(n-2)*b^n))
      (by positivity : 0 ≤ θ*e+(e+a)^k)
    exact add_le_add (sub_le_self _ (by positivity)) hu
  unfold source
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m:ℝ)*L*e by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)*A by positivity)]

private theorem left_contact {f : ℝ → ℝ} {a t d : ℝ} (h : a < t)
    (m : ∀ s ∈ Icc a t, f s ≤ f t) (hd : HasDerivAt f d t) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT h] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (m s ⟨hs.1.le,hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Continue simultaneous strict bounds. The only heat comparison needed at
a possible first contact is an oscillation estimate. The catalyst, return
and resident estimates are needed on stripes satisfying the tentative bounds. -/
theorem closeMean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B C Z F : ℝ → Ω → ℝ) (M K κ t₀ T : ℝ)
    (hm : 0 < M) (hk : 0 < K) (hκ : 4 ≤ K*κ) (ht : 1 ≤ t₀) (hT : t₀ ≤ T)
    (closed : IsClosed {t ∈ Icc t₀ T |
      M/t^((3:ℝ)/4) ≤ (∫ x, B t x ∂μ) ∨ ∃ x, 2*(M/t^((3:ℝ)/4)) ≤ B t x ∨
        1/2 ≤ |Z t x-1|})
    (initial : (∫ x, B t₀ x ∂μ) < M/t₀^((3:ℝ)/4) ∧
      ∀ x, B t₀ x < 2*(M/t₀^((3:ℝ)/4)) ∧ |Z t₀ x-1| < 1/2)
    (cont : ContinuousOn (fun t => ∫ x, B t x ∂μ) (Icc t₀ T) ∧
      ∀ x, ContinuousOn (fun t => B t x) (Icc t₀ T) ∧
        ContinuousOn (fun t => Z t x) (Icc t₀ T))
    (mass : ∀ t ∈ Ioc t₀ T, Integrable (F t) μ ∧ Integrable (C t) μ ∧
      HasDerivAt (fun s => ∫ x, B s x ∂μ) (∫ x, F t x ∂μ) t)
    (strip : ∀ t ∈ Ioc t₀ T, (∀ r ∈ Icc t₀ t,
        (∫ x, B r x ∂μ) ≤ M/r^((3:ℝ)/4) ∧
        ∀ x, B r x ≤ 2*(M/r^((3:ℝ)/4)) ∧ |Z r x-1| ≤ 1/2) →
      κ/t ≤ (∫ x, C t x ∂μ) ∧ ∀ x,
        0 ≤ C t x ∧ |Z t x-1| ≤ 1/4 ∧
        |B t x-(∫ y, B t y ∂μ)| ≤ M/t^((3:ℝ)/4)/2 ∧
        F t x ≤ -K*C t x*B t x + M/t^((3:ℝ)/4)/t) :
    (∫ x, B T x ∂μ) < M/T^((3:ℝ)/4) ∧
      ∀ x, B T x < 2*(M/T^((3:ℝ)/4)) ∧ |Z T x-1| < 1/2 := by
  let r := fun t : ℝ => M/t^((3:ℝ)/4)
  let b := fun t => ∫ x, B t x ∂μ
  let bad := {t ∈ Icc t₀ T | r t ≤ b t ∨ ∃ x, 2*r t ≤ B t x ∨ 1/2 ≤ |Z t x-1|}
  by_contra! hn
  have non : bad.Nonempty := by
    refine ⟨T,⟨hT,le_rfl⟩,?_⟩
    by_cases h : b T < r T
    · obtain ⟨x,hx⟩ := hn h
      exact .inr ⟨x,or_iff_not_imp_left.mpr (fun hx' => hx (not_le.mp hx'))⟩
    exact .inl (le_of_not_gt h)
  have compact : IsCompact bad := isCompact_Icc.of_isClosed_subset closed fun _ h => h.1
  obtain ⟨t,hmem,hmin⟩ := compact.exists_isMinOn non continuousOn_id
  have ht0 : t₀ < t := by
    refine hmem.1.1.lt_of_ne ?_
    rintro rfl
    rcases hmem.2 with h|⟨x,h|h⟩
    · exact initial.1.not_ge h
    · exact (initial.2 x).1.not_ge h
    · exact (initial.2 x).2.not_ge h
  have tp := lt_trans (zero_lt_one.trans_le ht) ht0
  have prev (s : ℝ) (hs : s ∈ Ico t₀ t) :
      b s < r s ∧ ∀ x, B s x < 2*r s ∧ |Z s x-1| < 1/2 := by
    have h : ¬ (r s ≤ b s ∨ ∃ x, 2*r s ≤ B s x ∨ 1/2 ≤ |Z s x-1|) :=
      fun h => hs.2.not_ge (hmin (show s ∈ bad from
        ⟨⟨hs.1,hs.2.le.trans hmem.1.2⟩,h⟩))
    push Not at h
    exact h
  have lim (f : ℝ → ℝ) (hf : ContinuousOn f (Icc t₀ T))
      (h : ∀ s ∈ Ico t₀ t, f s ≤ 0) : f t ≤ 0 := by
    have e : Ico t₀ t ⊆ Icc t₀ T := fun s hs => ⟨hs.1,hs.2.le.trans hmem.1.2⟩
    have : NeBot (𝓝[Ico t₀ t] t) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico ht0.ne]; exact ⟨ht0.le,le_rfl⟩)
    exact le_of_tendsto (hf.continuousWithinAt hmem.1 |>.mono e).tendsto
      (eventually_mem_nhdsWithin.mono h)
  have cr : ContinuousOn r (Icc t₀ T) := by
    unfold r
    fun_prop (disch := intro x hx; have := lt_of_lt_of_le zero_lt_one (ht.trans hx.1); positivity)
  have H (s) (hs : s ∈ Icc t₀ t) : b s ≤ r s ∧
      ∀ x, B s x ≤ 2*r s ∧ |Z s x-1| ≤ 1/2 := by
    rcases hs.2.eq_or_lt with he|he
    · subst s
      exact ⟨sub_nonpos.mp (lim _ (cont.1.sub cr) (fun v hv => sub_nonpos.mpr (prev v hv).1.le)),
        fun x => ⟨sub_nonpos.mp (lim _ ((cont.2 x).1.sub (continuousOn_const.mul cr))
          (fun v hv => sub_nonpos.mpr ((prev v hv).2 x).1.le)),
          sub_nonpos.mp (lim _ (((cont.2 x).2.sub continuousOn_const).abs.sub continuousOn_const)
          (fun v hv => sub_nonpos.mpr ((prev v hv).2 x).2.le))⟩⟩
    exact ⟨(prev s ⟨hs.1,he⟩).1.le,fun x =>
      ((prev s ⟨hs.1,he⟩).2 x).imp LT.lt.le LT.lt.le⟩

  have hi : t ∈ Ioc t₀ T := ⟨ht0,hmem.1.2⟩
  obtain ⟨havg,localBound⟩ := strip t hi H
  have rp : 0 < r t := by unfold r; positivity
  have eq : b t = r t := by
    have hu := (H t ⟨ht0.le,le_rfl⟩).1
    rcases hmem.2 with he|⟨x,hx⟩
    · exact hu.antisymm he
    obtain ⟨_,hz,hb,_⟩ := localBound x
    change |B t x - b t| ≤ r t / 2 at hb
    rcases hx with h|h
    · linarith [(abs_le.mp hb).2]
    · linarith
  obtain ⟨hf,hc,hd⟩ := mass t hi
  have der : HasDerivAt r (-(3/4)*(r t/t)) t := by
    unfold r
    have hh := (hasDerivAt_const t M).div (hasDerivAt_rpow_const (x := t) (p := (3:ℝ)/4) (Or.inl tp.ne'))
      (by positivity)
    convert hh using 1
    simp only [zero_mul,zero_sub]
    rw [Real.rpow_sub tp, Real.rpow_one]
    field_simp
  have low := left_contact ht0 (f := fun s => b s-r s)
    (fun s hs => by rw [eq,sub_self]; exact sub_nonpos.mpr (H s hs).1) (hd.sub der)
  have bound (x : Ω) : F t x ≤ -(K*(r t/2))*C t x + r t/t := by
    obtain ⟨hc',_,hb,hf'⟩ := localBound x
    change |B t x - b t| ≤ r t/2 at hb
    have hl : r t/2 ≤ B t x := by linarith [(abs_le.mp hb).1]
    exact hf'.trans (by
      change -K*C t x*B t x + r t/t ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hk.le hc')])
  have hh := integral_mono hf ((hc.const_mul (-(K*(r t/2)))).add (integrable_const (r t/t))) bound
  simp only [Pi.add_apply] at hh
  rw [integral_add (hc.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hh
  have h1 := mul_le_mul_of_nonneg_left havg (show 0 ≤ K*(r t/2) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hκ (show 0 ≤ r t/t by positivity)
  have hl : 0 < r t/t := by positivity
  rw [show K*(r t/2)*(κ/t) = K*κ*(r t/t)/2 by ring] at h1
  linarith only [low,hh,h1,h2,hl]

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

/-- Quantitative two-block quotient estimate. The reaction operator on
constant mobiles and arbitrary resident fields is (x,y) ↦ F x + N y. -/
theorem twoBlocks {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (N : Y →L[ℝ] Z) (s g : ℝ) (hs : 0 ≤ s) (_hg : 0 ≤ g)
    (resident : ∀ y, ∃ z, N z = 0 ∧ ‖y-z‖ ≤ s * ‖N y‖)
    (mobile : ∀ x y, ∃ b w, F b + N w = 0 ∧ ‖x-b‖ ≤ g*‖F x + N y‖) :
    ∀ x y, ∃ b w, F b + N w = 0 ∧
      ‖x-b‖+‖y-w‖ ≤ (g+s*(1+‖F‖*g))*‖F x + N y‖ := by
  intro x y
  obtain ⟨b,w,hb,hx⟩ := mobile x y
  obtain ⟨z,hz,hy⟩ := resident (y-w)
  refine ⟨b,w+z,by rw [map_add,hz,add_zero,hb],?_⟩
  have hh : N (y-w) = F x + N y - F (x-b) := by
    rw [map_sub,map_sub,show N w = -F b by exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hb)]
    abel
  have hu : ‖N (y-w)‖ ≤ ‖F x+N y‖ + ‖F‖*(g*‖F x+N y‖) := by
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))
  rw [← sub_sub]
  apply le_trans (add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left hu hs)))
  exact le_of_eq (by ring)

/-- Necessity of the two tests. Localized resident perturbations are
orthogonal to every global lift (subtracting finite-dimensional modes
costs at most half the squared norm). -/
theorem gapTests {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (N : Y →L[ℝ] Z) (s : ℝ) (hs : 0 < s)
    (gap : ∀ x y, ∃ b w, F b + N w = 0 ∧ ‖x-b‖+‖y-w‖ ≤ s*‖F x+N y‖) :
    (∀ x y, ∃ b w, F b + N w = 0 ∧ ‖x-b‖ ≤ s*‖F x+N y‖) ∧
      ∀ y, (∀ b w, F b + N w = 0 → 1/2 ≤ ‖y-w‖) → 1/(2*s) ≤ ‖N y‖ := by
  constructor
  · intro x y
    obtain ⟨b,w,h,hw⟩ := gap x y
    exact ⟨b,w,h,(le_add_of_nonneg_right (norm_nonneg _)).trans hw⟩
  intro y hy
  obtain ⟨b,w,h,hw⟩ := gap 0 y
  rw [map_zero,zero_add] at hw
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hw,hy b w h,norm_nonneg ((0:X)-b)]

/-- Compatibility kills the invariant projection of the logarithm.
The resulting entropy inequality is uniform in the state. -/
theorem entropyGap {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u v w : X) {l U C D H : ℝ} (hl : 0 < l) (hu : 0 < U) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (compatible : inner ℝ u w = 0)
    (strong : l*‖v‖^2 ≤ inner ℝ u v)
    (norm : ‖u‖ ≤ U*‖v‖) (entropy : H ≤ U*‖v‖^2)
    (proj : ‖v-w‖ ≤ C*Real.sqrt D) :
    H ≤ U*(U*C/l)^2*D := by
  have h : l*‖v‖^2 ≤ (U*‖v‖)*(C*Real.sqrt D) := by
    have he := real_inner_le_norm u (v-w)
    rw [inner_sub_right,compatible,sub_zero] at he
    exact strong.trans (he.trans (mul_le_mul norm proj (norm_nonneg _) (by positivity)))
  have hv : ‖v‖ ≤ U*C/l*Real.sqrt D := by
    by_cases h0 : ‖v‖ = 0
    · rw [h0]; positivity
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    apply le_of_mul_le_mul_right _ ((norm_nonneg v).lt_of_ne (Ne.symm h0))
    nlinarith only [h]
  refine entropy.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hu.le).trans ?_)
  rw [mul_pow (U*C/l),Real.sq_sqrt hd,mul_assoc]

/-- Cell-wise balanced coverage. The input on the fluctuation is the
cell Poincaré inequality with diameter constant ℓ. -/
theorem subdivision {H E L D G X Y : ℝ} (hd : 0 < D) (hl : 0 ≤ L)
    (_hg : 0 ≤ G) (hy : 0 ≤ Y) (h : H + D/2*G^2 ≤ E + L*X*Y)
    (hx : X ≤ 2) {ell : ℝ} (_he : 0 ≤ ell) (hp : Y ≤ ell*G) :
    H-E ≤ 2*L^2*ell^2/D := by
  have a : L*X*Y ≤ L*2*(ell*G) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx hl) hp hy (by positivity)
  rw [le_div_iff₀ hd]
  nlinarith only [sq_nonneg (D*G-2*L*ell),mul_le_mul_of_nonneg_right (h.trans
    (add_le_add le_rfl a)) hd.le]

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real
/-- A common spatial sample determines every mode. This keeps the norm
outside the vector average and the optimizing patch volume common. -/
theorem layoutLimit {X I Y : Type} [MeasurableSpace X] [Nonempty I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (h : I → ℝ) (j : ℕ) (H : ℝ → X → Y) (err : ℝ → I → ℝ)
    (τ : ℝ) (x₀ : X) (path : ℝ → I)
    (pos : ∀ i, 0 < h i) (ht : 0 < τ)
    (peak : ∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖)
    (mass : ∀ᶠ t in atTop, t*h (path t) = τ)
    (localize : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ᵐ x ∂ν (path t), ‖H τ x-H τ x₀‖ ≤ ε)
    (integrable : ∀ s > 0, ∀ i, Integrable (H s) (ν i))
    (est : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ i,
      |t^j*err t i - ‖∫ x, H (t*h i) x ∂ν i‖| ≤ ε) :
    Tendsto (fun t => t^j * ⨆ i, err t i) atTop (𝓝 ‖H τ x₀‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [est (ε/3) (by positivity),mass,localize (ε/3) (by positivity),
    eventually_gt_atTop (0:ℝ)] with t ha hm hl hp
  have tp : 0 < t^j := by positivity
  have upper (i) : err t i ≤ (‖H τ x₀‖+ε/3)/t^j := by
    have hu : ‖∫ x, H (t*h i) x ∂ν i‖ ≤ ‖H τ x₀‖ := by
      simpa using norm_integral_le_of_norm_le_const
        (μ := ν i) (f := H (t*h i)) (ae_of_all _ (peak _ (mul_pos hp (pos i))))
    rw [le_div_iff₀ tp]
    linarith [(abs_le.mp (ha i)).2]
  have bd : BddAbove (range (err t)) := ⟨_, by rintro _ ⟨i,rfl⟩; exact upper i⟩
  have lo : ‖(∫ x, H τ x ∂ν (path t))-H τ x₀‖ ≤ ε/3 := by
    have hu := norm_integral_le_of_norm_le_const (μ := ν (path t))
      (f := fun x => H τ x-H τ x₀) hl
    rw [integral_sub (integrable _ ht _) (integrable_const _),integral_const,
      probReal_univ,one_smul] at hu
    simpa using hu
  have h1 := (abs_le.mp (ha (path t))).1
  rw [hm] at h1
  have low := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans lo)).1
  have h2 := mul_le_mul_of_nonneg_left (le_ciSup bd (path t)) tp.le
  have h3 := (le_div_iff₀ tp).mp (ciSup_le upper)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Iterate the eigenfunction identity until the first projection that
is not pointwise zero. No restriction to one positive eigenvalue. -/
theorem projectionStep {lam : ℝ} {j : ℕ} {a q : ℕ → ℝ}
    (step : ∀ k < j+1, a k = lam*a (k+1) - q k)
    (cancel : ∀ k < j, q k = 0) :
    a 0 = lam^(j+1)*a (j+1)-lam^j*q j := by
  have H (k : ℕ) (hk : k ≤ j) : a 0 = lam^k*a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega),step k (by omega),cancel k hk,sub_zero,pow_succ,mul_assoc]
  rw [H j le_rfl]
  conv_lhs => rhs; rw [step j (by omega)]
  ring

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

/-- A lift can be random in its resident coordinates. Common mobile
coefficients and pointwise inventory determine its expected pairing. -/
theorem noBlockedLaw {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (u q w b : Ω → ι → ℝ)
    (target : ∀ᵐ x ∂μ, ∀ i, 0 < q x i)
    (cert : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w x i ∧ (u x i ≠ 0 → w x i = 0))
    (seen : ∃ᵐ x ∂μ, ∃ i, w x i ≠ 0)
    (inventory : ∀ᵐ x ∂μ, ∑ i, (w x i-b x i)*(u x i-q x i) = 0)
    (charge : ∫ x, ∑ i, b x i*(u x i-q x i) ∂μ = 0)
    (hint : Integrable (fun x => ∑ i, w x i*q x i) μ) : False := by
  have he : (fun x => ∑ i, b x i*(u x i-q x i)) =ᵐ[μ]
      fun x => -(∑ i, w x i*q x i) := by
    filter_upwards [cert,inventory] with x hw hi
    have hz (i) : w x i * u x i = 0 := by
      by_cases h : u x i = 0
      · rw [h,mul_zero]
      rw [(hw i).2 h,zero_mul]
    simp only [sub_mul,Finset.sum_sub_distrib] at hi
    rw [sub_eq_zero.mp hi |>.symm]
    simp only [mul_sub,hz,zero_sub,Finset.sum_neg_distrib]
  rw [integral_congr_ae he,integral_neg,neg_eq_zero] at charge
  have nn : 0 ≤ᵐ[μ] fun x => ∑ i, w x i*q x i := by
    filter_upwards [target,cert] with x hq hw
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).1 (hq i).le)
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn hint).mp charge
  apply seen
  filter_upwards [target,cert,hz] with x hq hw heq
  rintro ⟨i,hi⟩
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (hw j).1 (hq j).le)
    ⟨i,Finset.mem_univ _,mul_pos ((hw i).1.lt_of_ne (Ne.symm hi)) (hq i)⟩).ne' heq

/-- The actual face criterion for edge-balanced states, allowing zeros.
A product vanishes exactly when a reactant of positive multiplicity vanishes. -/
theorem faceSiphon {ι : Type} [Fintype ι] (v : ι → ℝ)
    (α β : ι → ℕ) (eq : ∏ i, v i ^ α i = ∏ i, v i ^ β i)
    (i) (hi : 0 < β i) (hz : v i = 0) : ∃ j, 0 < α j ∧ v j = 0 := by
  have h : ∏ i, v i ^ α i = 0 := eq.trans
    (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz,zero_pow hi.ne']))
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨j,Nat.pos_of_ne_zero (fun hn => by simp [hn] at hj),
    Classical.byContradiction fun hv => pow_ne_zero _ hv hj⟩

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real
/-- On the active band, volume supplies precisely the missing exponent. -/
theorem bandLoss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {C : Ω → ℝ} {S : Set Ω} {T d ρ γ : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d) (hs : MeasurableSet S)
    (vol : ρ / T^(1-γ) ≤ μ.real S) (hc : Integrable C μ)
    (hn : ∀ x, 0 ≤ C x) (floor : ∀ x ∈ S, d / T^γ ≤ C x) :
    ρ*d/T ≤ ∫ x, C x ∂μ := by
  have h := integral_mono ((integrable_const (d/T^γ)).indicator hs) hc
    (show S.indicator (fun _ => d/T^γ) ≤ C from fun x => by
      by_cases hx : x ∈ S
      · simpa [hx] using floor x hx
      simpa [hx] using hn x)
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul] at h
  apply le_trans _ ((mul_le_mul_of_nonneg_right vol (show 0 ≤ d/T^γ by positivity)).trans h)
  rw [div_mul_div_comm,← Real.rpow_add hT,sub_add_cancel,Real.rpow_one]

/-- Quantitative heat comparison on the last half interval. The kernel
mass is uniform, and the weighted initial transient is exponentially small. -/
theorem heatMix {X : Type} [MeasurableSpace X] (μ : Measure X)
    (H f : X → ℝ) {b m v q D r : ℝ} (hr : 0 ≤ r)
    (hH : Integrable H μ) (hp : ∀ x, 0 ≤ H x)
    (hf : Integrable (fun x => H x * f x) μ)
    (forcing : ∀ x, |f x| ≤ D*r*q)
    (evol : b-m = v + ∫ x, H x*f x ∂μ)
    (transient : |v| ≤ r/4) (small : (∫ x, H x ∂μ)*D*q ≤ 1/4) :
    |b-m| ≤ r/2 := by
  have bound := integral_mono hf.abs (hH.mul_const (D*r*q))
    (show (fun x => |H x*f x|) ≤ fun x => H x*(D*r*q) from fun x => by
      dsimp
      rw [abs_mul,abs_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_left (forcing x) (hp x))
  rw [integral_mul_const] at bound
  rw [evol]
  refine (abs_add_le _ _).trans (add_le_add transient
    ((abs_integral_le_integral_abs).trans bound) |>.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right small hr]

/-- Stability of the scalar resident clock. The perturbation of the
Riccati equation is positive and decays like the sixth power or faster. -/
theorem clockError {e p f : ℝ → ℝ} {S a : ℝ} (hs : 1 ≤ S)
    (hc : ContinuousOn (fun t => e t-p t) (Icc 1 S)) (init : e 1 = p 1)
    (order : ∀ t ∈ Icc 1 S, p t ≤ e t)
    (damping : ∀ t ∈ Ioo 1 S, 2 ≤ t*(2*p t+a))
    (force : ∀ t ∈ Ioo 1 S, t^6*f t ≤ 1)
    (de : ∀ t ∈ Ioo 1 S, HasDerivAt e (-e t*(e t+a)+f t) t)
    (dp : ∀ t ∈ Ioo 1 S, HasDerivAt p (-p t*(p t+a)) t) :
    S^2*(e S-p S) ≤ 1-1/S := by
  let g := fun t => t^2*(e t-p t)+1/t
  have h : AntitoneOn g (Icc 1 S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      2*t*(e t-p t)+t^2*((-e t*(e t+a)+f t)-(-p t*(p t+a))) + -(1/t^2))
      (convex_Icc _ _)
    · exact ((continuousOn_id.pow 2).mul hc).add (continuousOn_const.div continuousOn_id
        fun t ht => (zero_lt_one.trans_le ht.1).ne')
    · rw [interior_Icc]
      intro t ht
      have ht0 := zero_lt_one.trans ht.1
      have d := (((hasDerivAt_id' t).pow 2).mul ((de t ht).sub (dp t ht))).add
        ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht0.ne')
      convert d.hasDerivWithinAt (s := Ioo 1 S) using 1
      simp
      ring
    rw [interior_Icc]
    intro t ht
    have ht0 := zero_lt_one.trans ht.1
    have h1 := order t (Ioo_subset_Icc_self ht)
    have h2 : t^4*f t ≤ 1 := by
      by_cases hf : 0 ≤ f t
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht.1.le (by decide : 4 ≤ 6)) hf).trans (force t ht)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hf)).trans zero_le_one
    have h3 : t^2*f t ≤ 1/t^2 := by
      apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
      linarith only [h2]
    have h4 : 2 ≤ t*(e t+p t+a) := by nlinarith [damping t ht]
    linarith only [h3,mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr h4)]
  have z := h (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp [g,init] at z
  rw [one_div]
  linarith

/-- Absorb the two feedbacks after applying the fast convolution bound.
W is the excess over the free exponential, in slow weighted norm. -/
theorem meanFeedback {W M h δ D ε η : ℝ}
    (hn : 0 ≤ M) (hd : 0 ≤ D) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (small : 2*D*ε + η ≤ 1/2)
    (fast : W ≤ ε*(W+M)) (slow : M ≤ h*δ+D*W+η*M) :
    M ≤ 2*h*δ ∧ W ≤ 4*ε*h*δ := by
  have step : W ≤ 2*ε*M := by
    by_cases hw : 0 ≤ W
    · nlinarith
    exact (le_of_not_ge hw).trans (by positivity)
  have bound : M ≤ 2*h*δ := by
    linarith only [slow,mul_le_mul_of_nonneg_left step hd,mul_le_mul_of_nonneg_right small hn]
  exact ⟨bound,step.trans (by nlinarith [mul_le_mul_of_nonneg_left bound he])⟩

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

/-- A two-sided differential bound preserves the zero set, even without
any positive lower bound uniform in the spatial parameter. -/
theorem supportIff {u : ℝ → ℝ} {K : ℝ} (hc : ContinuousOn u (Ici 0))
    (hd : ∀ t > 0, ∃ d, HasDerivAt u d t ∧ -K*u t ≤ d ∧ d ≤ K*u t)
    (t : ℝ) (ht : 0 ≤ t) : 0 < u t ↔ 0 < u 0 := by
  have cmp (a b : ℝ) (bound : ∀ s > 0, ∃ d, HasDerivAt u d s ∧ 0 ≤ b*(a*u s+d)) :
      b*u 0 ≤ Real.exp (a*t)*(b*u t) := by
    have h : MonotoneOn (fun s => Real.exp (a*s)*(b*u s)) (Ici (0:ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) ((by fun_prop : Continuous
        (fun s : ℝ => Real.exp (a*s))).continuousOn.mul (continuousOn_const.mul hc))
      · rw [interior_Ici]
        intro s hs
        obtain ⟨d,hu,_⟩ := bound s hs
        exact (((hasDerivAt_id' s).const_mul a).exp.mul
          (hu.const_mul b)).differentiableAt.differentiableWithinAt
      rw [interior_Ici]
      intro s hs
      obtain ⟨d,hu,hb⟩ := bound s hs
      change 0 ≤ deriv ((fun x => Real.exp (a * x)) * fun y => b * u y) s
      rw [(((hasDerivAt_id' s).const_mul a).exp.mul (hu.const_mul b)).deriv]
      linarith only [mul_nonneg (Real.exp_pos (a*s)).le hb]
    simpa using h (show (0:ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  constructor
  · intro pos
    have h := cmp (-K) (-1) fun s hs => by
      obtain ⟨d,hu,_,h⟩ := hd s hs
      exact ⟨d,hu,by linarith⟩
    linarith only [h,mul_pos (Real.exp_pos (-K*t)) pos]
  intro pos
  have h := cmp K 1 fun s hs => by
    obtain ⟨d,hu,h,_⟩ := hd s hs
    exact ⟨d,hu,by linarith⟩
  simp only [one_mul] at h
  exact pos_of_mul_pos_right (pos.trans_le h) (Real.exp_pos _).le

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

open Real
variable {Ω : Type} [MeasurableSpace Ω]
/-- The scaled first-contact theorem for the two reaction orders.
The resident and mixing estimates are only required up to contact. -/
theorem scaledContact (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B C Z E Y F : ℝ → Ω → ℝ) (a : Ω → ℝ) (m n k : ℕ)
    (A L θ D J Q d ρ γ : ℝ) (S : ℝ → Set Ω) (M K κ t₀ T : ℝ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hk2 : 2 ≤ (k:ℝ))
    (hd : 0 ≤ d) (hJ : 0 ≤ J) (hκd : κ = ρ*d)
    (hm : 0 < M) (hk : 0 < K) (hκ : 4 ≤ K*κ) (ht : 1 ≤ t₀) (hT : t₀ ≤ T)
    (closed : IsClosed {t ∈ Icc t₀ T |
      M/t^((3:ℝ)/4) ≤ (∫ x, B t x ∂μ) ∨ ∃ x, 2*(M/t^((3:ℝ)/4)) ≤ B t x ∨
        1/2 ≤ |Z t x-1|})
    (initial : (∫ x, B t₀ x ∂μ) < M/t₀^((3:ℝ)/4) ∧
      ∀ x, B t₀ x < 2*(M/t₀^((3:ℝ)/4)) ∧ |Z t₀ x-1| < 1/2)
    (cont : ContinuousOn (fun t => ∫ x, B t x ∂μ) (Icc t₀ T) ∧
      ∀ x, ContinuousOn (fun t => B t x) (Icc t₀ T) ∧
        ContinuousOn (fun t => Z t x) (Icc t₀ T))
    (mass : ∀ t ∈ Ioc t₀ T, Integrable (F t) μ ∧ Integrable (C t) μ ∧
      HasDerivAt (fun s => ∫ x, B s x ∂μ) (∫ x, F t x ∂μ) t)
    (strip : ∀ t ∈ Ioc t₀ T, (∀ r ∈ Icc t₀ t,
        (∫ x, B r x ∂μ) ≤ M/r^((3:ℝ)/4) ∧
        ∀ x, B r x ≤ 2*(M/r^((3:ℝ)/4)) ∧ |Z r x-1| ≤ 1/2) →
      MeasurableSet (S t) ∧ ρ / t^(1-γ) ≤ μ.real (S t) ∧
      (∀ x ∈ S t, d / t^γ ≤ C t x) ∧
      K*A*(4*J^2*D) + 2*m*L*Q / t^((1:ℝ)/4) + n*A*D ≤ M ∧
      ∀ x, 0 ≤ a x ∧ 0 ≤ B t x ∧ 0 ≤ C t x ∧ 0 ≤ E t x ∧ 0 ≤ Y t x ∧
        |Z t x-1| ≤ 1/4 ∧ |B t x-(∫ y, B t y ∂μ)| ≤ M/t^((3:ℝ)/4)/2 ∧
        F t x = source m n k A K L θ (a x) (B t x) (C t x) (E t x) (Y t x) (Z t x) ∧
        Y t x ≤ J*(1/t^((k:ℝ)/2) + a x^((k:ℝ)/2)) ∧ C t x ≤ D ∧
        C t x*a x^(k:ℝ) ≤ D/t^((7:ℝ)/4) ∧ E t x*Y t x ≤ Q/t^(2:ℝ) ∧
        E t x*(E t x+a x)+(θ*E t x+(E t x+a x)^k)*C t x ≤ D/t^((7:ℝ)/4)) :
    (∫ x, B T x ∂μ) < M/T^((3:ℝ)/4) ∧
      ∀ x, B T x < 2*(M/T^((3:ℝ)/4)) ∧ |Z T x-1| < 1/2 := by
  apply closeMean μ B C Z F M K κ t₀ T hm hk hκ ht hT closed initial cont mass
  intro t ht' prefixBound
  obtain ⟨hs,hvol,hfloor,hsmall,hx⟩ := strip t ht' prefixBound
  have ht1 := ht.trans ht'.1.le
  have tp := zero_lt_one.trans_le ht1
  constructor
  · rw [hκd]
    exact bandLoss μ tp hd hs hvol (mass t ht').2.1 (fun x => (hx x).2.2.1) hfloor
  intro x
  obtain ⟨ha,hb,hc,he,hy,hz,hmix,hf,hY,hC,hCa,hEY,hR⟩ := hx x
  refine ⟨hc,hz,hmix,?_⟩
  rw [hf]
  have hz' : Z t x ≤ 2 := by linarith [(abs_le.mp hz).2]
  have hcy := product_flux ha ht1 hk2 hc hy hJ hY hC hCa
  apply (positiveSource m n k hA hL hθ ha hb he hy hz').trans
  have h1 := mul_le_mul_of_nonneg_left hcy (show 0 ≤ K*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hEY (show 0 ≤ 2*(m:ℝ)*L by positivity)
  have h3 := mul_le_mul_of_nonneg_left hR (show 0 ≤ (n:ℝ)*A by positivity)
  have hs' := div_le_div_of_nonneg_right hsmall (show 0 ≤ t^((7:ℝ)/4) by positivity)
  have eq1 : t^((1:ℝ)/4)*t^((7:ℝ)/4) = t^(2:ℝ) := by
    rw [← Real.rpow_add tp]
    norm_num
  have eq2 : t^((3:ℝ)/4)*t = t^((7:ℝ)/4) := by
    rw [← Real.rpow_add_one tp.ne']
    norm_num
  rw [add_div,add_div,div_div,eq1] at hs'
  rw [div_div,eq2]
  rw [← mul_div_assoc] at h1 h2 h3
  linarith only [h1,h2,h3,hs']

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

/-- Square-root Poincare gives L1 homogenization without any upper box.
A and B bound the L2 norms of the difference and the sum respectively. -/
theorem rootMix {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) (m A B : ℝ) (ha : 0 ≤ A) (hb : 0 < B)
    (hi : Integrable (fun x => |w x ^ 2-m^2|) μ)
    (hd : Integrable (fun x => (w x-m)^2) μ)
    (hs : Integrable (fun x => (w x+m)^2) μ)
    (poincare : (∫ x, (w x-m)^2 ∂μ) ≤ A^2)
    (mass : (∫ x, (w x+m)^2 ∂μ) ≤ B^2) :
    (∫ x, |w x ^ 2-m^2| ∂μ) ≤ A*B := by
  apply le_of_forall_pos_le_add
  intro ε hp
  let a := A + ε/B
  have ap : 0 < a := by unfold a; positivity
  have al : A ≤ a := le_add_of_nonneg_right (by positivity)
  have h := integral_mono (hi.const_mul (2*a*B))
    ((hd.const_mul (B^2)).add (hs.const_mul (a^2)))
    (show (fun x => 2*a*B*|w x^2-m^2|) ≤ fun x => B^2*(w x-m)^2+a^2*(w x+m)^2 from by
      intro x
      dsimp
      rw [sq_sub_sq,abs_mul]
      nlinarith only [sq_nonneg (B*|w x-m|-a*|w x+m|),
        show (B*|w x-m|)^2 = B^2*(w x-m)^2 by rw [mul_pow,sq_abs],
        show (a*|w x+m|)^2 = a^2*(w x+m)^2 by rw [mul_pow,sq_abs]])
  simp only [Pi.add_apply] at h
  rw [integral_add (hd.const_mul (B^2)) (hs.const_mul (a^2)),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  have h1 := mul_le_mul_of_nonneg_left (poincare.trans (pow_le_pow_left₀ ha al 2)) (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left mass (sq_nonneg a)
  rw [show A*B+ε = a*B by unfold a; rw [add_mul,div_mul_cancel₀ _ hb.ne']]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*B by positivity)
  linarith only [h,h1,h2]

end
end SpatialMemory.Strength

end

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology
noncomputable section

/-- Freeze the propagator along arbitrary shrinking layouts. The input
can depend on n, including its spatial averaging measure. K is extended
by zero beyond the observation horizon. -/
theorem freezeImpulse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ℝ) (K : ℕ → ℝ → Y →L[ℝ] Y) (P : ℕ → Y →L[ℝ] Y)
    (f : ℕ → ℝ → Y) (h T : ℕ → ℝ) (C : ℝ) (g : ℝ → ℝ)
    (small : Tendsto h atTop (𝓝 0)) (time : Tendsto T atTop atTop)
    (decay : Integrable g μ) (major : ∀ n, ∀ᵐ s ∂μ, ‖f n s‖ ≤ g s)
    (hi : ∀ n, Integrable (f n) μ)
    (hk : ∀ n, Integrable (fun s => K n s (f n s)) μ)
    (bound : ∀ n s, ‖K n s-P n‖ ≤ C)
    (lip : ∀ n s, s ≤ T n → ‖K n s-P n‖ ≤ C*h n*|s|) :
    Tendsto (fun n => (∫ s, K n s (f n s) ∂μ) - P n (∫ s, f n s ∂μ)) atTop (𝓝 0) := by
  let F := fun n s => K n s (f n s) - P n (f n s)
  have hf (n) : Integrable (F n) μ := (hk n).sub ((P n).integrable_comp (hi n))
  have lim : Tendsto (fun n => ∫ s, F n s ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:Y) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun s => C*g s)
      (fun n => (hf n).aestronglyMeasurable) (decay.const_mul C)
    · intro n
      filter_upwards [major n] with s hs
      exact ((K n s-P n).le_opNorm (f n s)).trans
        (mul_le_mul (bound n s) hs (norm_nonneg _) ((norm_nonneg _).trans (bound n s)))
    filter_upwards [ae_all_iff.mpr major] with s hs
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 : Tendsto (fun n => C*h n*|s| * g s) atTop (𝓝 0) := by
      simpa using (((small.const_mul C).mul_const |s|).mul_const (g s))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [time.eventually (eventually_ge_atTop s)] with n hn
    exact ((K n s-P n).le_opNorm (f n s)).trans
      (mul_le_mul (lip n s hn) (hs n) (norm_nonneg _) ((norm_nonneg _).trans (lip n s hn)))
  rw [integral_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  unfold F
  rw [integral_sub (hk n) ((P n).integrable_comp (hi n)), (P n).integral_comp_comm (hi n)]

end
end SpatialMemory.Strength

end
