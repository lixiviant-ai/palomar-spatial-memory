module

public import SpatialMemory.MultiExpansion
public import SpatialMemory.RestartHit

@[expose] public section
open Filter Topology Real Set MeasureTheory
noncomputable section
namespace SpatialMemory.Strength.Multi.Bootstrap


/-- Quantitative spectral floor on patches with volume at least b.
R is restriction followed by projection onto the positive reaction
range. On constants in that range it multiplies squared mass by the
patch volume; on fluctuations it is contractive. P and B are the
reciprocals of the diffusion and positive reaction gaps. -/
theorem spectralFloor {A Z : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : A →L[ℝ] Z) (c v : A) (b P B E : ℝ)
    (hb : 0 < b) (hp : 0 < P) (hB : 0 < B)
    (unit : ‖c+v‖^2 = 1) (orth : inner ℝ c v = 0)
    (constant : b*‖c‖^2 ≤ ‖R c‖^2)
    (contract : ‖R v‖ ≤ ‖v‖)
    (diffusion : ‖v‖^2 ≤ P*E)
    (reaction : ‖R (c+v)‖^2 ≤ B*E) :
    0 < b/(2*B+(2+b)*P) ∧ b/(2*B+(2+b)*P) ≤ E := by
  rw [norm_add_sq_real,orth,mul_zero,add_zero] at unit
  have tri : ‖R c‖ ≤ ‖R (c+v)‖+‖v‖ := by
    apply le_trans _ (add_le_add le_rfl contract)
    simpa only [map_add,add_sub_cancel_right] using norm_sub_le (R (c+v)) (R v)
  have small : b*‖c‖^2 ≤ 2*(B*E)+2*(P*E) := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    nlinarith only [constant,sq,diffusion,reaction,sq_nonneg (‖R (c+v)‖-‖v‖)]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [small,congrArg (fun a => b*a) unit,mul_le_mul_of_nonneg_left diffusion hb.le]


/-- Local solutions are recorded through the times for which they
exist. The continuation alternative is the standard local PDE input. -/
structure Local (u : ℝ → ℝ) (radius : ℝ) where
  live : ℝ → Prop
  initial : u 0 < radius
  earlier : ∀ T, live T → ∀ t ∈ Icc 0 T, live t
  cont : ∀ T, live T → ContinuousOn u (Icc 0 T)
  extend : (∀ t ≥ 0, live t → u t ≤ radius) → ∀ t ≥ 0, live t

/-- No finite exit is possible once all estimates valid up to the
first exit give a strict improvement at the endpoint. -/
theorem Local.global {u : ℝ → ℝ} {r : ℝ} (L : Local u r)
    (improve : ∀ T ≥ 0, L.live T → (∀ s ∈ Icc 0 T, u s ≤ r) → u T < r) :
    ∀ T ≥ 0, L.live T ∧ (∀ s ∈ Icc 0 T, u s ≤ r) := by
  have safe (T : ℝ) (ht : 0 ≤ T) (hl : L.live T) : u T ≤ r := by
    by_contra! fail
    obtain ⟨t,hm,hs,_,he⟩ := SpatialMemory.Restart.first_hit
      (m := -r) (v := fun t (_ : Unit) => -u t) ht
      (fun _ => (L.cont T hl).neg) (fun _ => neg_lt_neg L.initial)
      ⟨(),neg_le_neg fail.le⟩
    have h := improve t hm.1 (L.earlier T hl t hm)
      (fun s h => neg_le_neg_iff.mp (hs s h ()))
    exact h.ne (neg_injective he)
  have all := L.extend safe
  exact fun T ht => ⟨all T ht, fun s hs => safe s hs.1 (all s hs.1)⟩

/-- A nonnegative kernel need only be tested on the two exponential
weights. The kernel measure already includes truncation to [0,t]. -/
structure Bound (K : Measure ℝ) (p q : ℝ → ℝ) (T A B : ℝ) : Prop where
  support : ∀ᵐ s ∂K, s ∈ Icc 0 T
  pint : Integrable p K
  qint : Integrable q K
  fast : (∫ s, p s ∂K) ≤ A
  slow : (∫ s, q s ∂K) ≤ B

theorem Bound.apply {K : Measure ℝ} {p q : ℝ → ℝ} {T A B : ℝ}
    (b : Bound K p q T A B) {f : ℝ → ℝ}
    (fi : Integrable f K) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (le : ∀ s ∈ Icc 0 T, f s ≤ a*p s+c*q s) :
    (∫ s, f s ∂K) ≤ a*A+c*B := by
  have h : (∫ s, f s ∂K) ≤ ∫ s, a*p s+c*q s ∂K := by
    apply integral_mono_ae fi ((b.pint.const_mul a).add (b.qint.const_mul c))
    filter_upwards [b.support] with s hs using le s hs
  rw [integral_add (b.pint.const_mul _) (b.qint.const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left b.fast ha)
    (mul_le_mul_of_nonneg_left b.slow hc))

/-- A weighted maximum with a nonnegative floor. -/
theorem weighted {T : ℝ} (ht : 0 ≤ T) (f q : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (pos : ∀ t ∈ Icc 0 T, 0 < q t) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Icc 0 T, f s ≤ M*q s) ∧
      (∀ B ≥ 0, (∀ s ∈ Icc 0 T, f s ≤ B*q s) → M ≤ B) := by
  obtain ⟨t,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr ht) (hf.div hq fun s hs => (pos s hs).ne')
  refine ⟨max 0 (f t/q t),le_max_left _ _,fun s hs => ?_,fun B hb H => ?_⟩
  · exact (div_le_iff₀ (pos s hs)).mp (le_trans (hmax hs) (le_max_right _ _))
  exact max_le hb ((div_le_iff₀ (pos t hm)).mpr (H t hm))


/-- On a small patch p is the fast exponential and q the slow one.
K is the mean-subtracted heat kernel with the small volume factor
included. H is the mean propagator with the factor h included. -/
structure Small (u w m p q : ℝ → ℝ) (r h δ ε D η : ℝ) extends Local u r where
  hn : 0 ≤ h
  hu : h ≤ 1
  dn : 0 ≤ δ
  tiny : 5*δ < r
  en : 0 ≤ ε
  es : ε ≤ 1/2
  Dn : 0 ≤ D
  nn : 0 ≤ η
  small : 2*D*ε + D*η ≤ 1/2
  pp : ∀ s ≥ 0, 0 ≤ p s ∧ p s ≤ 1
  qp : ∀ s ≥ 0, 0 < q s ∧ q s ≤ 1
  total : ∀ s ≥ 0, live s → u s ≤ m s+w s
  pc : Continuous p
  qc : Continuous q
  wc : ∀ T, live T → ContinuousOn w (Icc 0 T)
  mc : ∀ T, live T → ContinuousOn m (Icc 0 T)
  K : ℝ → Measure ℝ
  H : ℝ → Measure ℝ
  heat : ∀ t ≥ 0, Bound (K t) p q t (ε*p t) (ε*q t)
  mean : ∀ t ≥ 0, Bound (H t) p q t (h*q t) (D*q t)
  fast : ∀ t ≥ 0, live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
    Integrable (fun s => m s+w s) (K t) ∧
    w t ≤ δ/2*p t + ∫ s, m s+w s ∂K t
  slow : ∀ t ≥ 0, live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
    Integrable (fun s => w s+η*m s) (H t) ∧
    m t ≤ ∫ s, w s+η*m s ∂H t

variable {u w m p q : ℝ → ℝ} {r h δ ε D η : ℝ}

theorem Small.estimate (S : Small u w m p q r h δ ε D η)
    (T : ℝ) (ht : 0 ≤ T) (hl : S.live T) (safe : ∀ s ∈ Icc 0 T, u s ≤ r) :
    m T ≤ h*(2*δ*q T) ∧ w T ≤ δ*p T+h*(4*ε*δ*q T) := by
  have qp (s) (hs : s ∈ Icc 0 T) := (S.qp s hs.1).1
  obtain ⟨M,hm,Mbound,Mleast⟩ := weighted ht m q (S.mc T hl) S.qc.continuousOn qp
  obtain ⟨W,hw,Wbound,Wleast⟩ := weighted ht (fun s => w s-δ*p s) q
    ((S.wc T hl).sub (continuous_const.mul S.pc).continuousOn) S.qc.continuousOn qp
  have wb (s) (hs : s ∈ Icc 0 T) : w s ≤ δ*p s+W*q s := by linarith only [Wbound s hs]
  have hδ := S.dn
  have he := S.en
  have hd := S.Dn
  have hh := S.hn
  have hn := S.nn
  have fast : W ≤ ε*(W+M) := by
    apply Wleast _ (by positivity)
    intro t ht'
    obtain ⟨fi,fw⟩ := S.fast t ht'.1 (S.earlier T hl t ht')
      (fun s hs => safe s (Icc_subset_Icc_right ht'.2 hs))
    have H := (S.heat t ht'.1).apply fi hδ (add_nonneg hw hm) (by
      intro s hs
      have sub := Icc_subset_Icc_right ht'.2 hs
      linarith only [wb s sub,Mbound s sub])
    have absorb := mul_le_mul_of_nonneg_left S.es (mul_nonneg hδ (S.pp t ht'.1).1)
    linarith only [H,fw,absorb]
  have slow : M ≤ h*δ+D*W+D*η*M := by
    apply Mleast _ (by positivity)
    intro t ht'
    obtain ⟨fi,fm⟩ := S.slow t ht'.1 (S.earlier T hl t ht')
      (fun s hs => safe s (Icc_subset_Icc_right ht'.2 hs))
    have H := (S.mean t ht'.1).apply fi hδ (add_nonneg hw (mul_nonneg hn hm)) (by
      intro s hs
      have sub := Icc_subset_Icc_right ht'.2 hs
      linarith only [wb s sub,mul_le_mul_of_nonneg_left (Mbound s sub) hn])
    linarith only [H,fm]
  exact Response.envelopes hm hd he S.es S.small fast slow (S.qp T ht).1.le
    (Mbound T ⟨ht,le_rfl⟩) (wb T ⟨ht,le_rfl⟩)


/-- Global small-patch control with constants independent of the
terminal time. -/
theorem Small.globalBounds (S : Small u w m p q r h δ ε D η) :
    ∀ T ≥ 0, S.live T ∧ u T ≤ 5*δ ∧
      m T ≤ h*(2*δ*q T) ∧ w T ≤ δ*p T+h*(4*ε*δ*q T) := by
  have bound (T) (ht : 0 ≤ T) (hl : S.live T) (safe : ∀ s ∈ Icc 0 T, u s ≤ r) :
      u T ≤ 5*δ := by
    obtain ⟨a,b⟩ := S.estimate T ht hl safe
    have hp := (S.pp T ht).2
    obtain ⟨hq,hq'⟩ := S.qp T ht
    have hd := S.dn
    have he := S.en
    have hh := S.hn
    have x : h*(2*δ*q T) ≤ 1*(2*δ*1) := by gcongr; exact S.hu
    have y : h*(4*ε*δ*q T) ≤ 1*(4*(1/2)*δ*1) := by
      gcongr
      · exact S.hu
      · exact S.es
    linarith only [S.total T ht hl,a,b,x,y,mul_le_mul_of_nonneg_left hp hd]
  intro T ht
  obtain ⟨hl,safe⟩ := S.toLocal.global (fun t ht' hl hs =>
    (bound t ht' hl hs).trans_lt S.tiny) T ht
  exact ⟨hl,bound T ht hl safe,S.estimate T ht hl safe⟩


/-- The same heat estimate controls the difference from the unforced
transient once the mean bound is known. -/
theorem Small.freeError (S : Small u w m p q r h δ ε D η)
    (z : ℝ → ℝ) (duhamel : ∀ t ≥ 0, S.live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
      z t ≤ ∫ s, m s+w s ∂S.K t) (t : ℝ) (ht : 0 ≤ t) :
    z t ≤ ε*δ*(p t+4*h*q t) := by
  have safe (s : ℝ) (hs : s ∈ Icc 0 t) := (S.globalBounds s hs.1).2.1.trans S.tiny.le
  have hl := (S.globalBounds t ht).1
  have hi := (S.fast t ht hl safe).1
  have hd := S.dn
  have hh := S.hn
  apply (duhamel t ht hl safe).trans
  apply le_trans ((S.heat t ht).apply hi hd (show 0 ≤ 4*h*δ by positivity) ?_)
  · exact le_of_eq (by ring)
  intro s hs
  obtain ⟨_,_,hm,hw⟩ := S.globalBounds s hs.1
  have hq := (S.qp s hs.1).1
  have red := mul_le_mul_of_nonneg_left S.es (show 0 ≤ 4*h*δ*q s by positivity)
  linarith only [hm,hw,red]

/-- For macroscopic patches q is the exponential obtained from the
linear spectral floor. The nonlinear convolution on the small ball has
weighted mass at most one half. -/
theorem macroscopic (L : Local u r) (K : ℝ → Measure ℝ)
    (hd : 0 ≤ δ) (tiny : δ < r)
    (qc : Continuous q) (qp : ∀ t ≥ 0, 0 < q t ∧ q t ≤ 1)
    (kernel : ∀ t ≥ 0, Bound (K t) q q t (q t/2) (q t/2))
    (duhamel : ∀ t ≥ 0, L.live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
      Integrable u (K t) ∧ u t ≤ δ/2*q t + ∫ s, u s ∂K t) :
    ∀ T ≥ 0, L.live T ∧ u T ≤ δ*q T := by
  have bound (T) (ht : 0 ≤ T) (hl : L.live T) (safe : ∀ s ∈ Icc 0 T, u s ≤ r) :
      u T ≤ δ*q T := by
    obtain ⟨M,hm,b,mn⟩ := weighted ht u q (L.cont T hl) qc.continuousOn
      (fun s hs => (qp s hs.1).1)
    have red : M ≤ δ/2+M/2 := by
      apply mn _ (by positivity)
      intro t ht'
      obtain ⟨hi,hu⟩ := duhamel t ht'.1 (L.earlier T hl t ht')
        (fun s hs => safe s (Icc_subset_Icc_right ht'.2 hs))
      have H := (kernel t ht'.1).apply hi hm (le_refl (0:ℝ)) (by
        intro s hs
        simpa only [zero_mul,add_zero] using b s (Icc_subset_Icc_right ht'.2 hs))
      linarith only [hu,H]
    exact (b T ⟨ht,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [red]) (qp T ht).1.le)
  intro T ht
  obtain ⟨hl,hs⟩ := L.global (fun s hn hl hs => ((bound s hn hl hs).trans
    (mul_le_of_le_one_right hd (qp s hn).2)).trans_lt tiny) T ht
  exact ⟨hl,bound T ht hl hs⟩


/-- The smooth nonlinear forcing defect can now be dominated by the
sum of the two integrable weights p and h q. -/
theorem Small.defect (S : Small u w m p q r h δ ε D η)
    (z : ℝ → ℝ) (duhamel : ∀ t ≥ 0, S.live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
      z t ≤ ∫ s, m s+w s ∂S.K t) (t : ℝ) (ht : 0 ≤ t)
    (d A : ℝ) (ha : 0 ≤ A) (hm : 0 ≤ m t) (hd : δ ≤ 1)
    (smooth : d ≤ A*(z t+m t*(m t+δ*p t))) :
    d ≤ (4*A)*(ε+h)*(p t+h*q t) := by
  have hδ := S.dn
  have hh := S.hn
  have he := S.en
  have hp := (S.pp t ht).1
  obtain ⟨hq,hq'⟩ := S.qp t ht
  have mu : m t ≤ 2*(h*q t) := by
    have b := (S.globalBounds t ht).2.2.1
    linarith only [b,mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*h*q t by positivity)]
  have ml : m t ≤ 2*h := by
    linarith only [mu,mul_le_mul_of_nonneg_left hq' hh]
  have mm : m t+δ*p t ≤ 2*(p t+h*q t) := by
    linarith only [mu,mul_le_mul_of_nonneg_right hd hp,hp]
  have zt : z t ≤ 4*ε*(p t+h*q t) := by
    have a := (S.freeError z duhamel t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right he hd) (by positivity))
    linarith only [a,mul_nonneg he hp]
  have H := mul_le_mul ml mm (by positivity) (by positivity)
  apply smooth.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add zt H) ha).trans_eq (by ring)


/-- Integrated error in the mean Duhamel formula. The rate vanishes
uniformly in the observation time as ε and h tend to zero. -/
theorem Small.forcing {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Small u w m p q r h δ ε D η)
    (z : ℝ → ℝ) (duhamel : ∀ t ≥ 0, S.live t → (∀ s ∈ Icc 0 t, u s ≤ r) →
      z t ≤ ∫ s, m s+w s ∂S.K t)
    (ρ : Measure ℝ) (supp : ∀ᵐ t ∂ρ, 0 ≤ t)
    (A : ℝ) (ha : 0 ≤ A) (hm : ∀ t ≥ 0, 0 ≤ m t) (hd : δ ≤ 1)
    (pi : Integrable p ρ) (qi : Integrable (fun t => h*q t) ρ)
    (pm : (∫ t, p t ∂ρ) ≤ 4*A) (qm : (∫ t, h*q t ∂ρ) ≤ 4*A)
    (f g : ℝ → Y) (fi : Integrable f ρ) (gi : Integrable g ρ)
    (smooth : ∀ᵐ t ∂ρ, ‖f t-g t‖ ≤ A*(z t+m t*(m t+δ*p t))) :
    ‖h • (∫ s, f s ∂ρ) - h • (∫ s, g s ∂ρ)‖ ≤ h * (4*A*(ε+h)*(4*A+4*A)) := by
  apply Response.forcingEstimate pi qi pm qm S.hn S.en (by positivity) fi gi
  filter_upwards [supp,smooth] with t ht he
  exact S.defect z duhamel t ht _ _ ha (hm t ht) hd he

end SpatialMemory.Strength.Multi.Bootstrap
end
