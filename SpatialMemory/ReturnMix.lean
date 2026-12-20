module
public import SpatialMemory.Strengthened
public import SpatialMemory.Pinsker

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Filter Topology Real Cells
noncomputable section
variable {P S F Ω : Type*} [Fintype P] [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Cells P S} {s : F → Sample Ω P S}

/-- Small-set form of the Vitali argument. Only an upper envelope is
needed, and the bad set need not be measurable. -/
theorem vitaliUpper {e H : Ω → ℝ} {B ε δ : ℝ}
    (he : Integrable e μ) (hh : Integrable H μ)
    (hp : 0 < ε) (hB : 0 ≤ B) (hu : ∀ x, e x ≤ 2*H x+B)
    (ui : ∀ A, MeasurableSet A → μ.real A < δ → (∫ x in A, H x ∂μ) < ε/4)
    (vol : μ.real {x | ε < e x} < min δ (ε/2/(B+1))) :
    (∫ x, e x ∂μ) < 2*ε := by
  let A := toMeasurable μ {x | ε < e x}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have ha : μ.real A < min δ (ε/2/(B+1)) := by
    simpa [A,measureReal_def] using vol
  obtain ⟨ha',ha''⟩ := lt_min_iff.mp ha
  have hi := integral_mono he ((integrable_const ε).add
    (((hh.const_mul 2).add (integrable_const B)).indicator hA))
    (show e ≤ (fun _ => ε) + A.indicator (fun x => 2*H x+B) from by
      intro x
      by_cases hx : x ∈ A
      · simpa [hx] using (hu x).trans (le_add_of_nonneg_left hp.le)
      have h : e x ≤ ε := not_lt.mp fun h' => hx (subset_toMeasurable μ {x | ε < e x} h')
      simpa [hx] using h)
  rw [integral_add' (integrable_const ε) (((hh.const_mul 2).add (integrable_const B)).indicator hA),
    integral_const,probReal_univ,one_smul,integral_indicator hA,
    integral_add' ((hh.const_mul 2).integrableOn (s := A)) (integrable_const B),integral_const_mul,
    setIntegral_const,smul_eq_mul] at hi
  have h := (lt_div_iff₀ (by positivity : 0 < B+1)).mp ha''
  linarith only [hi,h,ui A hA ha',measureReal_nonneg (μ := μ) (s := A)]

/-- Two opposite Fenchel tests dominate the adjusted gap uniformly in
the target, without requiring an upper bound for either profile. -/
theorem defectEnvelope {r : S → ℝ} (hr : ∀ i, 0 < r i) (w : S → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u q : S → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ q i) →
      entropy r u - entropy r q - w ⬝ᵥ (u-q) ≤ 2*entropy r u+B := by
  let c := fun v : S → ℝ => ∑ i, (r i*exp (v i)-r i)
  refine ⟨max (c w+c (-w)) 0,le_max_right _ _,?_⟩
  intro u q hu hq
  apply (charge_excess (w := w) hr hq (by simp)).trans
  have h := excess_nonneg hr hu (-w)
  change 0 ≤ entropy r u - (-w) ⬝ᵥ u + c (-w) at h
  rw [neg_dotProduct] at h
  change entropy r u - w ⬝ᵥ u + c w ≤ _
  linarith only [h,le_max_left (c w+c (-w)) 0]

/-- The unbounded slice hypotheses. A single compact set for all values
has been replaced by uniform spatial integrability of reference entropy. -/
structure VitaliCollection (μ : Measure Ω) (N : Cells P S) (s : F → Sample Ω P S) : Prop where
  nonnegative : ∀ f x i, 0 ≤ (s f).value x i
  entropy_int : ∀ f, Integrable (fun x => entropy N.ref ((s f).value x)) μ
  ui : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f A, MeasurableSet A → μ.real A < δ →
    (∫ x in A, entropy N.ref ((s f).value x) ∂μ) < ε
  centers : ∃ K : Set (S → ℝ), IsCompact K ∧ ∀ f, (s f).center ∈ K
  positive : ∀ f x i, 0 ≤ (s f).target x i
  compatible : ∀ f x, ∀ k ∈ N.localLaw ((s f).cell x),
    k ⬝ᵥ ((s f).value x - (s f).target x) = 0
  integrable : ∀ f, Integrable (N.gap (s f)) μ
  pairing : ∀ f w, Integrable ((s f).pair w) μ
  tight : ∀ η : ℝ, 0 < η → ∃ K : Set (S → ℝ), IsCompact K ∧
    (∀ v ∈ K, ∀ i, 0 < v i) ∧ ∀ δ : ℝ, 0 < δ → ∃ d : ℝ, 0 < d ∧
      ∀ f, (s f).cost < d →
        μ.real {x | (s f).value x ∉ K ∨
          δ ≤ N.loss ((s f).cell x) (s f).center ((s f).value x)} < η

omit [Fintype P] in
/-- A non-realizable common mobile center cannot arise with small cost
if each retained type keeps a fixed positive volume. -/
theorem VitaliCollection.exclude (h : VitaliCollection μ N s) {C : Set P} {m : S → ℝ}
    (hm : ¬ N.Admissible C m) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, dist (s f).center m < d →
      (∀ p ∈ C, r ≤ (s f).mass μ p) → (s f).cost < d → False := by
  obtain ⟨K,hK,hp,ht⟩ := h.tight r hr
  obtain ⟨p,hpc,z,hz,hz'⟩ := N.separate hm hK hp
  obtain ⟨δ,hδ,hs⟩ := ht _ (half_pos hz)
  refine ⟨min (z/2) δ,lt_min (half_pos hz) hδ,?_⟩
  intro f hd hmass hc
  have hu := hs f (lt_min_iff.mp hc).2
  apply hu.not_ge
  refine (hmass p hpc).trans (measureReal_mono ?_)
  intro x hx
  change (s f).cell x = p at hx
  refine or_iff_not_imp_left.mpr ?_
  intro hv
  have hl := hz' _ (not_not.mp hv)
  rw [← hx] at hl
  exact le_of_not_gt fun hlow => by
    linarith [N.shift ((s f).cell x) m (s f).center ((s f).value x),
      (lt_min_iff.mp hd).1]

theorem VitaliCollection.control (h : VitaliCollection μ N s) {C : Set P} {m : S → ℝ}
    (hm : N.Admissible C m) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, dist (s f).center m < d →
      N.small μ C d (s f) → (∫ x, N.gap (s f) x ∂μ) < ε := by
  classical
  obtain ⟨w,hw,hzero⟩ := N.lift_from_center hm
  let e := fun f x => N.gap (s f) x - (s f).pair w x
  obtain ⟨B,hB,hcap⟩ := jointBound
    (fun p B => ∀ f x, (s f).cell x = p → e f x ≤ 2*entropy N.ref ((s f).value x)+B)
    (fun _ _ _ hl h f x hx => (h f x hx).trans (add_le_add le_rfl hl)) (by
      intro p
      obtain ⟨B,hB,hcap⟩ := defectEnvelope N.positive (w p)
      refine ⟨B,hB,fun f x hx => ?_⟩
      unfold e gap Sample.pair
      rw [hx]
      exact hcap _ _ (h.nonnegative f x) (h.positive f x))
  obtain ⟨δ,hδ,hui⟩ := h.ui (ε/4/4) (by positivity)
  let η := min δ (ε/4/2/(B+1)) / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hp,ht⟩ := h.tight η hη
  obtain ⟨L,hL,hbound⟩ := jointBound
    (fun p L => p ∈ C → ∀ f x, (s f).cell x = p → (s f).value x ∈ K →
      e f x ≤ ε/8 + L * N.loss p m ((s f).value x))
    (fun p l l' hle H hc f x hx hv => (H hc f x hx hv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (N.nonneg _ _ _)))) (by
      intro p
      by_cases hc : p ∈ C
      · obtain ⟨L,hL,hl⟩ := compact_defect (b := w p) N.positive hK hp (N.localLaw p)
          (N.cont p m) (fun _ _ => N.nonneg _ _ _) (fun v hv => hzero p hc v (hp v hv))
          (show 0 < ε/8 by positivity)
        refine ⟨L,hL,fun _ f x hx hv => ?_⟩
        unfold e gap Sample.pair
        rw [← hx] at hl ⊢
        exact hl _ hv _ (h.positive f x) (h.compatible f x)
      · exact ⟨0,le_rfl,fun h => False.elim (hc h)⟩)
  let z := ε/16/(L+1)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨a,ha,hsmall⟩ := ht z hz
  let b := ε/2/(‖w‖+1)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min (min η a) (min z b),lt_min (lt_min hη ha) (lt_min hz hb),?_⟩
  intro f hd hs
  have hbad := hsmall f (hs.2.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have ho := hs.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hn := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hi : (∫ x, e f x ∂μ) < 2 * (ε/4) := by
    apply vitaliUpper ((h.integrable f).sub (h.pairing f w)) (h.entropy_int f)
      (by positivity : 0 < ε/4) hB (fun x => hcap _ f x rfl) (hui f)
    have hvol := (measureReal_union_le _ _).trans_lt (add_lt_add ho hbad)
    rw [show η + η = min δ (ε/4/2/(B+1)) by unfold η; ring] at hvol
    refine lt_of_le_of_lt (measureReal_mono ?_) hvol
    intro x hx
    by_contra hx'
    obtain ⟨hc,hk,hl⟩ := (not_or.mp hx').imp_right (fun h => not_or.mp h)
    have he' := hbound _ (not_not.mp hc) f x rfl (not_not.mp hk)
    have ht' := N.shift ((s f).cell x) m (s f).center ((s f).value x)
    have hlt := not_le.mp hl
    have hz' : z * (L+1) = ε/16 := div_mul_cancel₀ _ (by positivity)
    have hsum : N.loss ((s f).cell x) m ((s f).value x) ≤ 2*z := by linarith
    change ε/4 < e f x at hx
    linarith [mul_le_mul_of_nonneg_left hsum hL]
  have hpair := small.pair_bound N hs hw
  have hq : |∫ x, (s f).pair w x ∂μ| < ε/2 := by
    apply hpair.trans_le
    rw [← le_div_iff₀ (by positivity : 0 < ‖w‖ + 1)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  unfold e at hi
  rw [integral_sub (h.integrable f) (h.pairing f w)] at hi
  linarith [(abs_lt.mp hq).2]


/-- A single smallness tolerance works on a whole stratum, without
choosing a convergent sequence of target fields. -/
theorem VitaliCollection.test (h : VitaliCollection μ N s) (C : Set P) {r ε : ℝ}
    (hr : 0 < r) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, (∀ p ∈ C, r ≤ (s f).mass μ p) →
      N.small μ C d (s f) → (∫ x, N.gap (s f) x ∂μ) < ε := by
  obtain ⟨K,hK,hc⟩ := h.centers
  refine compact_test hK (fun f => (s f).center) hc
    (fun d f => (∀ p ∈ C, r ≤ (s f).mass μ p) ∧ N.small μ C d (s f))
    (fun _ _ hl _ H => ⟨H.1,small.mono N hl H.2⟩)
    (fun f => (∫ x, N.gap (s f) x ∂μ) < ε) ?_ |>.imp fun d H =>
      ⟨H.1,fun f hp hs => H.2 f ⟨hp,hs⟩⟩
  intro m _
  by_cases hm : N.Admissible C m
  · obtain ⟨d,hd,H⟩ := h.control hm he
    exact ⟨d,hd,fun f hdist hs => H f hdist hs.2⟩
  · obtain ⟨d,hd,H⟩ := h.exclude hm hr
    exact ⟨d,hd,fun f hdist hs => False.elim (H f hdist hs.1 hs.2.2.1)⟩

/-- The early-slice reduction. A charge on omitted types can leak over long
times. First select a finite time horizon using the retained volume scale
and the entropy budget. Only then send the omitted volume to zero. -/
theorem vitaliSlices {V : Type*} {mass : F → P → ℝ}
    {allowed : Set P → Set V} {Q : F → ℝ → Set P → V → ℝ} {H D : F → ℝ → ℝ}
    (hn : ∀ f p, 0 ≤ mass f p) (hs : ∀ f, ∑ p, mass f p = 1)
    (budget : Budget H D) (hem : Emerging mass allowed Q)
    (leak : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ f t, t ∈ Icc 0 T →
      ∀ C, omitted mass C f < L → ∀ v ∈ allowed C, |Q f t C v - Q f 0 C v| < ε)
    (small : ∀ C : Set P, C.Nonempty → ∀ r ε : ℝ, 0 < r → 0 < ε →
      ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ f t, a ≤ t → (∀ p ∈ C, r ≤ mass f p) →
        omitted mass C f < d → D f t < d →
        (∀ v ∈ allowed C, |Q f t C v| < d) → H f t < ε) : Attracted H := by
  unfold Attracted
  by_contra! h
  obtain ⟨ε,he,hfail⟩ := h
  have hbad (n : ℕ) := hfail ((n:ℝ)+1) (by positivity)
  choose f t ht hgap using hbad
  obtain ⟨φ,C,r,hφ,hC,hr,hm,ho⟩ := mass_subsequence hn hs f
  obtain ⟨a,d,ha,hd,Hs⟩ := small C hC r ε hr he
  obtain ⟨T,hT,hslice⟩ := budget.slice ha hd
  have hT0 := ha.trans_le hT
  obtain ⟨L,hL,hl⟩ := leak T hT0 _ (half_pos hd)
  obtain ⟨δ,hδ,hq⟩ := hem C hC (d/2) (half_pos hd)
  have hlate : ∀ᶠ n in atTop, T ≤ (φ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop T)
  obtain ⟨n,hrn,htn,hod,hoδ,hoL⟩ := (hm.and (hlate.and
    ((ho.eventually (gt_mem_nhds hd)).and ((ho.eventually (gt_mem_nhds hδ)).and
    (ho.eventually (gt_mem_nhds hL)))))).exists
  obtain ⟨s,hst,hsd⟩ := hslice (f (φ n))
  have hs0 := ha.le.trans hst.1
  have hq' (v : V) (hv : v ∈ allowed C) : |Q (f (φ n)) s C v| < d := by
    have hh := hl (f (φ n)) s ⟨hs0,hst.2⟩ C hoL v hv
    have hb := hq (f (φ n)) hoδ v hv
    rw [abs_lt] at hb hh ⊢
    constructor <;> linarith only [hb.1,hb.2,hh.1,hh.2]
  have hs' := Hs (f (φ n)) s hst.1 hrn hod hsd hq'
  have htime : s ≤ t (φ n) := by linarith [hst.2,ht (φ n)]
  exact hs'.not_ge ((hgap (φ n)).trans
    (budget.decreasing _ hs0 (hs0.trans htime) htime))


variable {s : F → ℝ → Sample Ω P S}

/-- On each finite window the total drift is small as soon as the
omitted volume is small. No linear dependence on that volume is needed. -/
def SmallLeaks (μ : Measure Ω) (N : Cells P S) (s : F → ℝ → Sample Ω P S) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ f t, t ∈ Icc 0 T →
    ∀ C, omitted (masses μ s) C f < d → ∀ w ∈ N.Allowed C,
      |Cells.charge μ s f t C w - Cells.charge μ s f 0 C w| < ε

/-- The charge criterion suffices. The slice is taken inside a fixed
time window chosen before controlling the omitted volume. -/
theorem vitaliSufficient {a : ℝ} (ha : 0 < a)
    (hcol : VitaliCollection μ N (fun z : F × Ici a => s z.1 z.2))
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (budget : Budget (fun f t => ∫ x, N.gap (s f t) x ∂μ) (fun f t => (s f t).cost))
    (leak : SmallLeaks μ N s) (hem : Emerging (masses μ s) N.Allowed (Cells.charge μ s)) :
    Attracted (fun f t => ∫ x, N.gap (s f t) x ∂μ) := by
  have hsum (f : F) : ∑ p, masses μ s f p = 1 := by
    have h := volume_sum μ (s f 0).cell (hm f) ∅
    simpa [omitted,masses,Sample.mass] using h.symm
  refine vitaliSlices (fun _ _ => measureReal_nonneg) hsum budget hem leak ?_
  intro C _ r ε hr he
  obtain ⟨d,hd,H⟩ := hcol.test C hr he
  refine ⟨a,d,ha,hd,?_⟩
  intro f t ht hret ho hD hQ
  apply H (f,⟨t,ht⟩)
  · simpa [Sample.mass,hc,masses] using hret
  · refine ⟨?_,hD,hQ⟩
    change μ.real {x | (s f t).cell x ∉ C} < d
    rw [hc, volume_sum μ _ (hm f) C]
    exact ho


omit [IsProbabilityMeasure μ] in
theorem vitaliNecessary (att : Attracted (l1 μ s)) (leak : SmallLeaks μ N s)
    (hi : ∀ f t, 0 < t → ∀ i, Integrable (fun x => (s f t).value x i) μ ∧
        Integrable (fun x => (s f t).target x i) μ) :
    Emerging (masses μ s) N.Allowed (Cells.charge μ s) := by
  intro C _ ε he
  obtain ⟨T,hT,Ht⟩ := att _ (half_pos he)
  obtain ⟨d,hd,hl⟩ := leak T hT _ (half_pos he)
  refine ⟨d,hd,?_⟩
  intro f hf v hv
  have h1 := (charge_le_l1 (hi f T hT) hv).trans_lt (Ht f T le_rfl)
  have h2 := hl f T ⟨hT.le,le_rfl⟩ C hf v hv
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

/-- Charge equivalence for uniformly integrable reference entropy.
The target needs only an integrated mass bound. The budget and
compatibility identity remain explicit, as for the boxed criterion. -/
theorem vitaliEquivalence {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hcol : VitaliCollection μ N (fun z : F × Ici a => s z.1 z.2))
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (budget : Budget (fun f t => ∫ x, N.gap (s f t) x ∂μ) (fun f t => (s f t).cost))
    (leak : SmallLeaks μ N s)
    (identity : ∀ f t, 0 < t →
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ (s f t).value x i ∧ 0 < (s f t).target x i) ∧
      (∀ i, Integrable (fun x => (s f t).value x i) μ ∧
        Integrable (fun x => (s f t).target x i) μ) ∧
      Integrable (fun x => entropy ((s f t).target x) ((s f t).value x)) μ ∧
      (∫ x, entropy ((s f t).target x) ((s f t).value x) ∂μ) =
        (∫ x, N.gap (s f t) x ∂μ) ∧
      (∫ x, ∑ i, (s f t).target x i ∂μ) ≤ M) :
    Emerging (masses μ s) N.Allowed (Cells.charge μ s) ↔
      Attracted (fun f t => ∫ x, N.gap (s f t) x ∂μ) ∧ Attracted (l1 μ s) := by
  constructor
  · intro hem
    have h := vitaliSufficient ha hcol hm hc budget leak hem
    refine ⟨h,l1_of_attraction hM h ?_⟩
    intro f t ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := identity f t ht
    exact ⟨h₁,h₂,h₃,h₄.le,h₅⟩
  exact fun h => vitaliNecessary h.2 leak (fun f t ht => (identity f t ht).2.1)

omit [IsProbabilityMeasure μ] in
/-- A uniform small-set bound on the charge accumulated during any
subinterval of a unit window extends to each fixed finite time horizon. -/
theorem smallLeaksOfUnit
    (unit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f a t, 0 ≤ a → t ∈ Icc a (a+1) →
      ∀ C, omitted (masses μ s) C f < δ → ∀ w ∈ N.Allowed C,
        |Cells.charge μ s f t C w - Cells.charge μ s f a C w| ≤ ε) :
    SmallLeaks μ N s := by
  intro T hT ε he
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hn' : (0:ℝ) < n := hT.trans hn
  let b := ε/(n+1)
  obtain ⟨δ,hδ,hu⟩ := unit b (by unfold b; positivity)
  refine ⟨δ,hδ,?_⟩
  intro f t ht C ho w hw
  let q := fun a => Cells.charge μ s f a C w
  have h (k : ℕ) : ∀ a ∈ Icc (0:ℝ) k, |q a-q 0| ≤ k*b := by
    induction k with
    | zero =>
      intro a ha
      have hz : a = 0 := le_antisymm (by simpa using ha.2) ha.1
      simp [hz]
    | succ k ih =>
      intro a ha
      have hs : a ≤ (k:ℝ)+1 := by simpa using ha.2
      have hp : 0 ≤ (k:ℝ) := by positivity
      have h1 := ih (min a k) ⟨le_min ha.1 hp,min_le_right _ _⟩
      have h2 : |q a - q (min a k)| ≤ b :=
        hu f _ a (le_min ha.1 hp) ⟨min_le_left _ _,by
          rcases le_total a (k:ℝ) with u|u
          · rw [min_eq_left u]; linarith
          rwa [min_eq_right u]⟩ C ho w hw
      push_cast
      exact (abs_sub_le _ (q (min a k)) _).trans
        ((add_le_add h2 h1).trans_eq (by ring))
  apply (h n t ⟨ht.1,ht.2.trans hn.le⟩).trans_lt
  unfold b
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < n+1)]
  linarith

end
end SpatialMemory.Strength
