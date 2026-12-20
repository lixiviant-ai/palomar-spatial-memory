module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Set Topology
namespace SpatialMemory.Catalyst

noncomputable section

/-- Exact catalyst concentration for a seed x and growth rate γ. -/
def logistic (γ t x : ℝ) : ℝ := x / (x + (1 - x) * Real.exp (-γ * t))

theorem denom_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (γ t : ℝ) :
    0 < x + (1-x) * Real.exp (-γ*t) := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]; simpa using Real.exp_pos (-(γ*t))
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le)

theorem logistic_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (γ t : ℝ) :
    logistic γ t x ∈ Icc (0 : ℝ) 1 := by
  have hd := denom_pos hx γ t
  exact ⟨div_nonneg hx.1 hd.le, (div_le_one hd).mpr
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le))⟩

theorem logistic_solves {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (γ t : ℝ) :
    HasDerivAt (fun s => logistic γ s x)
      (γ * logistic γ t x * (1 - logistic γ t x)) t := by
  have h := (hasDerivAt_const t x).div ((hasDerivAt_const t x).add
    (((hasDerivAt_id' t).const_mul (-γ)).exp.const_mul (1-x))) (denom_pos hx γ t).ne'
  unfold logistic
  convert h using 1
  have hd := (denom_pos hx γ t).ne'
  simp only [Pi.add_apply]
  rw [mul_div_assoc' γ x, one_sub_div hd, div_mul_div_comm, ← sq]
  congr 1
  ring

@[simp] theorem initial (γ x : ℝ) : logistic γ 0 x = x := by
  simp [logistic]

theorem support {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (γ t : ℝ) :
    0 < logistic γ t x ↔ 0 < x := by
  unfold logistic
  rw [lt_div_iff₀ (denom_pos hx γ t), zero_mul]

theorem logistic_limit {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    Tendsto (fun t => logistic γ t x) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hγ)
  have h' : Tendsto (fun t : ℝ => Real.exp (-γ*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_comm] using h
  have hd : Tendsto (fun t : ℝ => x + (1-x)*Real.exp (-γ*t)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (h'.const_mul (1-x))
  simpa only [div_self hx.ne'] using! (tendsto_const_nhds (x := x)).div hd hx.ne'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Finite moment convergence with no lower bound on the positive seeds. -/
theorem moment_limit {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    {c : Ω → ℝ} (hc : Measurable c) (box : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => ∫ x, |logistic γ t (c x) -
      {z | 0 < c z}.indicator (fun _ => (1:ℝ)) x| ^ p ∂μ) atTop (𝓝 0) := by
  have hs : MeasurableSet {z | 0 < c z} := measurableSet_lt measurable_const hc
  let F := fun t x => |logistic γ t (c x) -
    {z | 0 < c z}.indicator (fun _ => (1:ℝ)) x| ^ p
  have hm (t : ℝ) : Measurable (F t) := by
    unfold F logistic
    exact ((hc.div (hc.add ((measurable_const.sub hc).mul measurable_const))).sub
      (measurable_const.indicator hs)).abs.pow_const _
  have hb (t : ℝ) (x : Ω) : ‖F t x‖ ≤ (1:ℝ) := by
    have hh := logistic_bounds (box x) γ t
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    apply Real.rpow_le_one (abs_nonneg _) _ hp.le
    apply abs_le.mpr
    by_cases h : 0 < c x
    · rw [indicator_of_mem (show x ∈ {z | 0 < c z} from h)]
      constructor <;> linarith [hh.1,hh.2]
    · rw [indicator_of_notMem (show x ∉ {z | 0 < c z} from h)]
      constructor <;> linarith [hh.1,hh.2]
  have hl (x : Ω) : Tendsto (fun t => F t x) atTop (𝓝 0) := by
    by_cases h : 0 < c x
    · simpa [F,h,Real.zero_rpow hp.ne'] using
        (((logistic_limit hγ h).sub_const 1).abs.rpow_const (Or.inr hp.le))
    · have hz := le_antisymm (not_lt.mp h) (box x).1
      simp [F,hz,logistic,Real.zero_rpow hp.ne']
  simpa [F] using tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all μ (hb t)) (integrable_const _)
    (ae_of_all μ hl)

/-- A tiny seed still has deficit at least one half up to its assigned deadline. -/
theorem half {γ t T : ℝ} (hg : 0 < γ) (hT : 0 ≤ T) (ht : t ≤ T) :
    logistic γ t (Real.exp (-γ*T)/2) ≤ 1/2 := by
  have he := Real.exp_pos (-γ*T)
  have hu : Real.exp (-γ*T) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) hT)
  have hb : Real.exp (-γ*T)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [logistic, div_le_iff₀ (denom_pos hb γ t)]
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hg.le))
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - Real.exp (-γ*T)/2 by linarith),
    mul_le_of_le_one_right he.le hu]

omit [IsFiniteMeasure μ] in
/-- A positive measurable region can be split without prescribing volumes. -/
theorem split [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] [NullSingletonClass μ] {A : Set Ω}
    (ha : MeasurableSet A) (hp : 0 < μ A) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ 0 < μ (A \ B) := by
  let ν := μ.restrict A
  have hn : ν.support.Nontrivial := by
    by_contra! h
    have hz := measure_union_null (h.measure_zero ν) (Measure.measure_compl_support (μ := ν))
    rw [union_compl_self] at hz
    have : ν univ = μ A := by simp [ν]
    exact hp.ne' (this.symm.trans hz)
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  obtain ⟨U,V,ho,hov,hxu,hyv,hd⟩ := t2_separation hxy
  have hu := (Measure.mem_support_iff_forall x).mp hx U (ho.mem_nhds hxu)
  have hv := (Measure.mem_support_iff_forall y).mp hy V (hov.mem_nhds hyv)
  rw [show ν = μ.restrict A from rfl, Measure.restrict_apply ho.measurableSet] at hu
  rw [show ν = μ.restrict A from rfl, Measure.restrict_apply hov.measurableSet] at hv
  refine ⟨U ∩ A, inter_subset_right, ho.measurableSet.inter ha, hu, hv.trans_le (measure_mono ?_)⟩
  exact fun _ ht => ⟨ht.2, fun hu' => disjoint_left.mp hd hu'.1 ht.1⟩

omit [IsFiniteMeasure μ] in
/-- Infinitely many independent places at which to delay filling. -/
theorem patches [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] [NullSingletonClass μ] {A : Set Ω}
    (ha : MeasurableSet A) (hp : 0 < μ A) :
    ∃ P : ℕ → Set Ω, Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ n, P n ⊆ A ∧ MeasurableSet (P n) ∧ 0 < μ (P n) := by
  let R := {s : Set Ω // MeasurableSet s ∧ 0 < μ s}
  have h (s : R) : ∃ t : R, t.val ⊆ s.val ∧ 0 < μ (s.val \ t.val) := by
    obtain ⟨t,ht,hm,hp',h'⟩ := split s.property.1 s.property.2
    exact ⟨⟨t,hm,hp'⟩,ht,h'⟩
  choose f hf using h
  let S : ℕ → R := Nat.rec ⟨A,ha,hp⟩ (fun _ s => f s)
  have step (n : ℕ) : (S (n+1)).val ⊆ (S n).val ∧ 0 < μ ((S n).val \ (S (n+1)).val) :=
    hf (S n)
  have mono : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le fun n => (step n).1
  let P := fun n => (S n).val \ (S (n+1)).val
  have dis (i j : ℕ) (hij : i < j) : Disjoint (P i) (P j) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (mono hij hy.1)
  refine ⟨P, fun i j hij => ?_, fun n => ⟨?_, (S n).property.1.diff (S (n+1)).property.1,
    (step n).2⟩⟩
  · exact (lt_or_gt_of_ne hij).elim (dis i j) (fun h' => (dis j i h').symm)
  · exact fun _ hx => mono (Nat.zero_le n) hx.1


/-- The same profile is used at every observation time. -/
theorem seed {P : ℕ → Set Ω} {E G : Set Ω} (he : MeasurableSet E) (hg : G ⊆ E)
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hm : ∀ n, MeasurableSet (P n)) (hs : ∀ n, P n ⊆ E \ G)
    {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ioc (0 : ℝ) 1) :
    ∃ c : Ω → ℝ, Measurable c ∧ (∀ x, c x ∈ Icc (0:ℝ) 1) ∧
      {x | 0 < c x} = E ∧ (∀ x ∈ G, c x = 1) ∧ ∀ n, ∀ x ∈ P n, c x = u n := by
  let A := E \ ⋃ n, P n
  let c := fun x => A.indicator (fun _ => (1:ℝ)) x +
    ∑' n, (P n).indicator (fun _ => u n) x
  have hm' : Measurable c := (measurable_const.indicator (he.diff (MeasurableSet.iUnion hm))).add
    (Measurable.tsum fun n => measurable_const.indicator (hm n))
  have onP (n : ℕ) (x : Ω) (hx : x ∈ P n) : c x = u n := by
    have hn : x ∉ A := fun h => h.2 (mem_iUnion.mpr ⟨n,hx⟩)
    unfold c
    rw [indicator_of_notMem hn, zero_add, tsum_eq_single n, indicator_of_mem hx]
    exact fun i hi => indicator_of_notMem (fun h => disjoint_left.mp (hd hi) h hx) _
  have off (x : Ω) (hx : x ∉ ⋃ n, P n) : c x = E.indicator (fun _ => (1:ℝ)) x := by
    have hn (n : ℕ) : x ∉ P n := fun h => hx (mem_iUnion.mpr ⟨n,h⟩)
    unfold c
    have hz (n : ℕ) : (P n).indicator (fun _ => u n) x = 0 := indicator_of_notMem (hn n) _
    simp only [hz,tsum_zero,add_zero]
    by_cases he' : x ∈ E
    · rw [indicator_of_mem (show x ∈ A from ⟨he',hx⟩),indicator_of_mem he']
    · rw [indicator_of_notMem (show x ∉ A from fun h => he' h.1),indicator_of_notMem he']
  refine ⟨c,hm',?_,?_,?_,onP⟩
  · intro x
    by_cases h : x ∈ ⋃ n, P n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      rw [onP n x hn]
      exact ⟨(hu n).1.le,(hu n).2⟩
    · rw [off x h]
      by_cases h' : x ∈ E <;> simp [h']
  · ext x
    change 0 < c x ↔ x ∈ E
    by_cases h : x ∈ ⋃ n, P n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      rw [onP n x hn]
      exact iff_of_true (hu n).1 (hs n hn).1
    · rw [off x h]
      by_cases h' : x ∈ E <;> simp [h']
  · intro x hx
    have hn : x ∉ ⋃ n, P n := by
      intro h
      obtain ⟨n,h'⟩ := mem_iUnion.mp h
      exact (hs n h').2 hx
    rw [off x hn, indicator_of_mem (hg hx)]

/-- Each error tolerance controls a whole tail of real times, even for
nonmonotone comparison rates. No estimated decay rate is imposed on patch sizes. -/
theorem diagonal {R : ℝ → ℝ} (hR : ∀ t : ℝ, 0 < R t)
    (hr : Tendsto R atTop (𝓝 0)) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
      ∀ L : ℝ → ℝ, (∀ n t, t ≤ T n → w n ≤ L t) →
      Tendsto (fun t => L t / R t) atTop atTop := by
  have hs (n : ℕ) : ∃ t : ℝ, ∀ s ≥ t, R s < w n / (n + 1 : ℝ) :=
    eventually_atTop.1 (hr.eventually (gt_mem_nhds (div_pos (hw n) (by positivity))))
  choose A ha using hs
  let B := fun n : ℕ => max (n:ℝ) (A n)
  refine ⟨fun n => B (n+1), fun n => (by positivity : (0:ℝ) ≤ ((n+1:ℕ):ℝ)).trans
    (le_max_left _ _), ?_⟩
  intro L hL
  apply tendsto_atTop.2
  intro b
  obtain ⟨m,hm⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (B m)] with t ht
  have hex : ∃ j : ℕ, t < B (m+j+1) := by
    obtain ⟨j,hj⟩ := exists_nat_gt t
    exact ⟨j, hj.trans_le ((Nat.cast_le.mpr (by omega : j ≤ m+j+1)).trans (le_max_left _ _))⟩
  let j := Nat.find hex
  have last : B (m+j) ≤ t := by
    by_cases hz : j = 0
    · simpa [hz] using ht
    · have h := not_lt.mp (Nat.find_min hex (show j-1 < Nat.find hex from Nat.sub_lt
        (Nat.pos_of_ne_zero hz) Nat.one_pos))
      rwa [show m+(j-1)+1 = m+j by omega] at h
  have hlt := ha (m+j) t ((le_max_right _ _).trans last)
  have hv := (lt_div_iff₀ (by positivity : 0 < ((m+j : ℕ):ℝ)+1)).mp hlt
  apply (le_div_iff₀ (hR t)).mpr
  have hl := hL (m+j) t (Nat.find_spec hex).le
  rw [mul_comm] at hv
  exact (mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) j)] :
    b ≤ ((m+j : ℕ):ℝ)+1) (hR t).le).trans (hv.le.trans hl)

/-- Every proposed positive rate tending to zero is beaten at all sufficiently
late real times by one measurable profile, with support and core fixed in advance. -/
theorem arbitrarily_slow [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] [NullSingletonClass μ] {E G : Set Ω}
    (he : MeasurableSet E) (hg : MeasurableSet G) (hge : G ⊆ E)
    (hvol : 0 < μ (E \ G)) {γ : ℝ} (hγ : 0 < γ)
    {R : ℝ → ℝ} (hR : ∀ t : ℝ, 0 < R t) (hr : Tendsto R atTop (𝓝 0)) :
    ∃ c : Ω → ℝ, Measurable c ∧ (∀ x, c x ∈ Icc (0:ℝ) 1) ∧
      {x | 0 < c x} = E ∧ (∀ x ∈ G, c x = 1) ∧
      Tendsto (fun t => (∫ x, |logistic γ t (c x) - E.indicator (fun _ => (1:ℝ)) x| ∂μ)
        / R t) atTop atTop := by
  obtain ⟨P,hd,hp⟩ := patches (he.diff hg) hvol
  have hw (n : ℕ) : 0 < μ.real (P n) * (1/2 : ℝ) :=
    mul_pos (ENNReal.toReal_pos (hp n).2.2.ne' (measure_ne_top μ _)) (by norm_num)
  obtain ⟨T,ht,hlim⟩ := diagonal hR hr hw
  have hu (n : ℕ) : Real.exp (-γ*T n)/2 ∈ Ioc (0:ℝ) 1 := by
    have hu := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hγ.le) (ht n))
    exact ⟨by positivity, by linarith⟩
  obtain ⟨c,hc,box,supp,core,hval⟩ := seed he hge hd (fun n => (hp n).2.1)
    (fun n => (hp n).1) hu
  refine ⟨c,hc,box,supp,core,hlim _ ?_⟩
  intro n t htime
  let f := fun x => logistic γ t (c x)
  have hfm : Measurable f :=
    hc.div (hc.add ((measurable_const.sub hc).mul measurable_const))
  have hfi : Integrable f μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono' hfm.aestronglyMeasurable
      (ae_of_all μ fun x => ?_)
    exact (Real.norm_of_nonneg (logistic_bounds (box x) γ t).1).le.trans
      (logistic_bounds (box x) γ t).2
  have hm := (hp n).2.1
  have hn : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator he
  have hlow : (∫ x, (P n).indicator (fun _ => (1/2:ℝ)) x ∂μ) = μ.real (P n) * (1/2:ℝ) := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
  rw [← hlow]
  refine integral_mono ((integrable_const _).indicator hm) (hfi.sub hn).abs ?_
  intro x
  change (P n).indicator (fun _ => (1/2:ℝ)) x ≤
    |logistic γ t (c x) - E.indicator (fun _ => (1:ℝ)) x|
  by_cases hx : x ∈ P n
  · rw [indicator_of_mem hx, indicator_of_mem ((hp n).1 hx).1, hval n x hx]
    exact le_trans (by linarith [half hγ (ht n) htime]) (neg_le_abs _)
  · rw [indicator_of_notMem hx]
    exact abs_nonneg _

end
end SpatialMemory.Catalyst
