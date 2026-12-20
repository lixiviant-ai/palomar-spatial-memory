module

public import SpatialMemory.Defect
public import SpatialMemory.Temporal

@[expose] public section

namespace SpatialMemory
open Set MeasureTheory Filter Topology Real
noncomputable section
variable {P S F Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniformize a small-error test by compactness of the possible centers.
Only one center, fixed in advance, has to be treated in the local test. -/
theorem compact_test {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (c : F → X) (hc : ∀ f, c f ∈ K) (small : ℝ → F → Prop)
    (mono : ∀ a b, a ≤ b → ∀ f, small a f → small b f)
    (ok : F → Prop)
    (localTest : ∀ m ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ f, dist (c f) m < d → small d f → ok f) :
    ∃ d : ℝ, 0 < d ∧ ∀ f, small d f → ok f := by
  by_contra! h
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hs (n : ℕ) := h (r n) (by unfold r; positivity)
  choose f hf hbad using hs
  obtain ⟨m,hm,φ,hφ,ht⟩ := hK.tendsto_subseq (fun n => hc (f n))
  obtain ⟨d,hd,H⟩ := localTest m hm
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn,hn'⟩ := ((Metric.tendsto_nhds.mp ht d hd).and
    ((hr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hd))).exists
  exact hbad _ (H (f (φ n)) hn (mono _ _ hn'.le _ (hf _)))

/-- Entropy control by two regions. The exceptionally small complement
can depend on the preparation, time, and desired accuracy. -/
theorem integrate_defect {e : Ω → ℝ} (hi : Integrable e μ)
    {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε)
    (cap : ∀ x, e x ≤ B) (rare : μ.real {x | ε < e x} < ε / (B+1)) :
    (∫ x, e x ∂μ) < 2 * ε := by
  let A := toMeasurable μ {x | ε < e x}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hv : μ.real A < ε / (B+1) := by simpa [A, Measure.real] using rare
  let f := A.indicator (fun _ => B+1)
  have hf : Integrable f μ := (integrable_const _).indicator hA
  have hu : e ≤ fun x => ε + f x := by
    intro x
    change e x ≤ ε + f x
    unfold f
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]; linarith [cap x]
    · rw [indicator_of_notMem h,add_zero]
      exact not_lt.mp fun h' => h (subset_toMeasurable μ {x | ε < e x} h')
  have h := integral_mono hi ((integrable_const ε).add hf) hu
  change (∫ x, e x ∂μ) ≤ ∫ x, ε + f x ∂μ at h
  rw [integral_add (integrable_const ε) hf,integral_const,probReal_univ,one_smul] at h
  have eq : (∫ x, f x ∂μ) = μ.real A * (B+1) := by
    unfold f
    rw [integral_indicator hA,setIntegral_const,smul_eq_mul]
  linarith [(lt_div_iff₀ (by linarith : 0 < B+1)).mp hv]

/-- A finite family of cell types, with a common mobile coordinate list.
The local charge space consists of weights annihilating the reaction
increments. The residual vanishes at locally balanced states with the
prescribed mobile concentrations. -/
structure Cells (P S : Type*) [Fintype S] where
  ref : S → ℝ
  positive : ∀ i, 0 < ref i
  mobile : Set S
  laws : P → Submodule ℝ (S → ℝ)
  loss : P → (S → ℝ) → (S → ℝ) → ℝ
  cont : ∀ p m, Continuous (loss p m)
  nonneg : ∀ p m v, 0 ≤ loss p m v
  exactLaw : ∀ p m v, (∀ i, 0 < v i) → loss p m v = 0 →
    (fun i => log (v i / ref i)) ∈ laws p ∧ ∀ i ∈ mobile, v i = m i
  shift : ∀ p m n v, loss p m v ≤ loss p n v + dist n m

namespace Cells
variable (N : Cells P S)

def localLaw (p : P) : Submodule ℝ (S → ℝ) where
  carrier := {w | w ∈ N.laws p ∧ ∀ i ∈ N.mobile, w i = 0}
  zero_mem' := ⟨(N.laws p).zero_mem,fun _ _ => rfl⟩
  add_mem' := fun h k => ⟨(N.laws p).add_mem h.1 k.1,fun i hi => by
    simp [h.2 i hi,k.2 i hi]⟩
  smul_mem' := fun c _ h => ⟨(N.laws p).smul_mem c h.1,fun i hi => by simp [h.2 i hi]⟩

/-- A lift is required to be a reaction invariant only on retained types. -/
def Lift (C : Set P) (w : P → S → ℝ) : Prop :=
  (∀ p ∈ C, w p ∈ N.laws p) ∧
  (∀ p q, ∀ i ∈ N.mobile, w p i = w q i) ∧
  (∀ p ∉ C, ∀ i ∉ N.mobile, w p i = 0)

open Classical in
def logLift (C : Set P) (m : S → ℝ) (v : P → S → ℝ) (p : P) (i : S) : ℝ :=
  if p ∈ C then log (v p i / N.ref i)
  else if i ∈ N.mobile then log (m i / N.ref i) else 0

/-- A center is admissible if every retained cell can realize it with
strictly positive active concentrations and zero local loss. -/
def Admissible (C : Set P) (m : S → ℝ) : Prop :=
  ∀ p ∈ C, ∃ v : S → ℝ, (∀ i, 0 < v i) ∧ N.loss p m v = 0

theorem lift_from_center {C : Set P} {m : S → ℝ} (h : N.Admissible C m) :
    ∃ w, N.Lift C w ∧ ∀ p ∈ C, ∀ v : S → ℝ, (∀ i, 0 < v i) → N.loss p m v = 0 →
      (fun i => log (v i / N.ref i)) - w p ∈ N.localLaw p := by
  classical
  have ha (p : P) : ∃ v : S → ℝ, p ∈ C → (∀ i, 0 < v i) ∧ N.loss p m v = 0 := by
    by_cases hp : p ∈ C
    · obtain ⟨v,hv⟩ := h p hp
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  choose v hv using ha
  let w := N.logLift C m v
  have hl (p : P) (hp : p ∈ C) := N.exactLaw p m _ (hv p hp).1 (hv p hp).2
  have hi (p : P) (i : S) (hi : i ∈ N.mobile) : w p i = log (m i / N.ref i) := by
    by_cases hp : p ∈ C
    · simp [w,logLift,hp,(hl p hp).2 i hi]
    · simp [w,logLift,hp,hi]
  have hw (p : P) (hp : p ∈ C) : w p ∈ N.laws p := by
    have eq : w p = fun i => log (v p i / N.ref i) := by ext; simp [w,logLift,hp]
    exact eq.symm ▸ (hl p hp).1
  refine ⟨w,⟨hw,fun p q i h => (hi p i h).trans (hi q i h).symm,?_⟩,?_⟩
  · intro p hp i h
    simp [w,logLift,hp,h]
  · intro p hp u hu hz
    have he := N.exactLaw p m u hu hz
    refine ⟨(N.laws p).sub_mem he.1 (hw p hp),?_⟩
    intro i h
    rw [Pi.sub_apply,hi p i h,he.2 i h,sub_self]

/-- If a center cannot be realized then one cell pays a strictly
positive residual throughout each fixed compact positive box. -/
theorem separate {C : Set P} {m : S → ℝ} (h : ¬ N.Admissible C m)
    {K : Set (S → ℝ)} (hc : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i) :
    ∃ p ∈ C, ∃ d : ℝ, 0 < d ∧ ∀ v ∈ K, d ≤ N.loss p m v := by
  unfold Admissible at h
  push Not at h
  obtain ⟨p,hp',hbad⟩ := h
  refine ⟨p,hp',?_⟩
  by_cases hn : K.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hn (N.cont p m).continuousOn
    exact ⟨_,lt_of_le_of_ne (N.nonneg p m v) (Ne.symm (hbad v (hp v hv))),fun _ hx => hmin hx⟩
  · exact ⟨1,one_pos,fun v hv => False.elim (hn ⟨v,hv⟩)⟩

variable [Fintype P]
/-- One profile and a target on a fixed probability vessel. -/
structure Sample (Ω P S : Type*) where
  cell : Ω → P
  value : Ω → S → ℝ
  target : Ω → S → ℝ
  center : S → ℝ
  cost : ℝ



def Sample.mass (μ : Measure Ω) (s : Sample Ω P S) (p : P) :=
  μ.real {x | s.cell x = p}

def Sample.pair (s : Sample Ω P S) (w : P → S → ℝ) (x : Ω) :=
  w (s.cell x) ⬝ᵥ (s.value x - s.target x)

def gap (s : Sample Ω P S) (x : Ω) :=
  entropy N.ref (s.value x) - entropy N.ref (s.target x)

def Allowed (C : Set P) : Set (P → S → ℝ) := {w | N.Lift C w ∧ ‖w‖ ≤ 1}

def small (μ : Measure Ω) (C : Set P) (d : ℝ) (s : Sample Ω P S) : Prop :=
  μ.real {x | s.cell x ∉ C} < d ∧ s.cost < d ∧
    ∀ w ∈ N.Allowed C, |∫ x, s.pair w x ∂μ| < d

omit [IsProbabilityMeasure μ] in
theorem small.mono {C : Set P} {s : Sample Ω P S} {d e : ℝ} (hd : d ≤ e)
    (h : N.small μ C d s) : N.small μ C e s :=
  ⟨h.1.trans_le hd,h.2.1.trans_le hd,fun w hw => (h.2.2 w hw).trans_le hd⟩

omit [IsProbabilityMeasure μ] in
theorem small.pair_bound {C : Set P} {s : Sample Ω P S} {d : ℝ}
    (h : N.small μ C d s) {w : P → S → ℝ} (hw : N.Lift C w) :
    |∫ x, s.pair w x ∂μ| < d * (‖w‖+1) := by
  let a := ‖w‖ + 1
  have ha : 0 < a := by unfold a; positivity
  have hv : a⁻¹ • w ∈ N.Allowed C := by
    refine ⟨⟨fun p hp => (N.laws p).smul_mem _ (hw.1 p hp),?_,?_⟩,?_⟩
    · intro p q i hi
      simp [hw.2.1 p q i hi]
    · intro p hp i hi
      simp [hw.2.2 p hp i hi]
    · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_one]
      exact le_add_of_nonneg_right one_pos.le
  have hb := h.2.2 _ hv
  have eq : s.pair (a⁻¹ • w) = fun x => a⁻¹ * s.pair w x := by
    ext x
    unfold Sample.pair
    rw [Pi.smul_apply,smul_dotProduct,smul_eq_mul]
  rw [eq,integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha] at hb
  exact hb.trans_eq (mul_comm _ _)

/-- The uniform box, compatibility and concentration hypotheses used in
the static part of the argument. All errors are tested on actual sites. -/
structure Collection (μ : Measure Ω) (N : Cells P S) (s : F → Sample Ω P S) : Prop where
  bounded : ∃ K : Set (S → ℝ), IsCompact K ∧ ∀ f x, (s f).value x ∈ K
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

end Cells



end
end SpatialMemory
