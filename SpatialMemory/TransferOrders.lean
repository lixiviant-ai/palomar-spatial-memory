module

public import SpatialMemory.Persistence

@[expose] public section

namespace SpatialMemory.Transfer

open MeasureTheory Set
noncomputable section

variable {Ω V F : Type} [MeasurableSpace Ω] [Fintype V]

/-- Active sites with order at least N. -/
def above (n : V → ℕ) (A : F → Ω → Set V) (N : ℕ) (f : F) (x : Ω) :=
  {i ∈ A f x | N ≤ n i}

/-- Concentration equivalent of the common activity threshold. -/
def level (r : V → ℝ) (n : V → ℕ) (z : ℝ) (i : V) : ℝ :=
  r i * z ^ ((n i : ℝ)⁻¹)

/-- Pointwise weighted concentration deficit, omitting inactive species. -/
def shortfall (r : V → ℝ) (n : V → ℕ) (z : ℝ) (I : Set V) (u : V → ℝ) : ℝ := by
  classical
  exact ∑ i, if i ∈ I then max 0 (level r n z i - u i) / (n i:ℝ) else 0

/-- Integrated deficit of the active species. -/
def budget (μ : Measure Ω) (r : V → ℝ) (n : V → ℕ) (z : ℝ)
    (A : Ω → Set V) (u : Ω → V → ℝ) :=
  ∫ x, shortfall r n z (A x) (u x) ∂μ

omit [Fintype V] in
private theorem level_bound {n : V → ℕ} {r : V → ℝ} {b z : ℝ} (hb : 0 < b)
    (hz : 0 < z) (i : V) (h : z ≤ b ^ n i)
    (hi : 0 < n i) (hr : 0 ≤ r i) : level r n z i ≤ r i * b := by
  unfold level
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hz.le h (by positivity)).trans
    (Real.pow_rpow_inv_natCast hb.le hi.ne').le) hr

private theorem shortfall_nonneg (r : V → ℝ) (n : V → ℕ) (z : ℝ) (I : Set V) (u : V → ℝ) :
    0 ≤ shortfall r n z I u := by
  classical
  unfold shortfall
  exact Finset.sum_nonneg fun i _ => by split <;> positivity

private theorem start_bound {n : V → ℕ} {r : V → ℝ} {z : ℝ} {N : ℕ}
    {I : Set V} {u : V → ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i) (hu : ∀ i, 0 ≤ u i)
    (hh : ∀ i ∈ I, N < n i → level r n z i ≤ u i) :
    shortfall r n z I u ≤ (∑ i, r i) * z ^ ((N : ℝ)⁻¹) := by
  classical
  unfold shortfall
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hpos := hr i
  split
  next hi =>
    apply div_le_of_le_mul₀ (by positivity) (by positivity)
    apply max_le (by positivity)
    by_cases h : n i ≤ N
    · have hm := Real.rpow_le_rpow_of_exponent_ge hz hz'
        (one_div_le_one_div_of_le (show 0 < (n i:ℝ) by exact_mod_cast hn i)
          (Nat.cast_le.mpr h))
      simp only [one_div] at hm
      exact (sub_le_self _ (hu i)).trans ((mul_le_mul_of_nonneg_left hm hpos.le).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn i)))
    · exact (sub_nonpos.mpr (hh i hi (lt_of_not_ge h))).trans (by positivity)
  next => positivity

private theorem end_bound {n : V → ℕ} {r : V → ℝ} {z : ℝ} {N : ℕ}
    {I : Set V} {u : V → ℝ} {a : ℝ} (hz : 0 < z)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, a * n i ≤ r i) {i : V} (hi : i ∈ I) (he : n i = N)
    (hu : u i < a * z ^ ((N : ℝ)⁻¹) / 2) (ha : 0 < a) :
    a * z ^ ((N : ℝ)⁻¹) / 2 ≤ shortfall r n z I u := by
  classical
  unfold shortfall
  apply le_trans _ (Finset.single_le_sum (fun j _ => by split <;> positivity) (Finset.mem_univ i))
  rw [ite_eq_left hi, le_div_iff₀ (by exact_mod_cast hn i : 0 < (n i:ℝ))]
  apply le_trans _ (le_max_right _ _)
  unfold level
  subst N
  have ht := Real.rpow_pos_of_pos hz ((n i:ℝ)⁻¹)
  have h1 : (1:ℝ) ≤ n i := by exact_mod_cast hn i
  linarith [mul_le_mul_of_nonneg_right (hr i) ht.le,
    mul_le_mul_of_nonneg_right h1 (mul_pos ha ht).le]

private theorem choose_scale [Nonempty V] {n : V → ℕ} {r : V → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ ∀ i, level r n z i ≤ δ := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => (δ/r i)^n i) Finset.univ_nonempty
  have hh := hr j
  let z := min ((δ/r j)^n j) (1/2)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z,hz,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro i
  have hi := hr i
  have hle : z ≤ (δ/r i)^n i := (min_le_left _ _).trans (hj i (Finset.mem_univ _))
  exact (level_bound (div_pos hd hi) hz i hle (hn i) hi.le).trans (by rw [mul_div_cancel₀ _ hi.ne'])


variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : F → Ω → Set V}
  {u : F → ℝ → Ω → V → ℝ} {n : V → ℕ} {r : V → ℝ}

/-- Spatial integrability and time comparison for all activity deficits. -/
def DeficitComparison (μ : Measure Ω) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) (r : V → ℝ) : Prop :=
  ∀ f z, 0 < z → z < 1 →
    (∀ t, 0 < t → Integrable (fun x => shortfall r n z (A f x) (u f t x)) μ) ∧
    AntitoneOn (fun t => budget μ r n z (A f) (u f t)) (Ioi 0)

private theorem bound_start {N : ℕ} {f : F} {t z b : ℝ}
    (ht : 0 < t) (hz : 0 < z) (hz' : z < 1)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i) (hu : ∀ x i, 0 ≤ u f t x i)
    (hdef : DeficitComparison μ A u n r)
    (hb : ∀ i, level r n z i ≤ b)
    (hh : ∀ x i, i ∈ A f x → N < n i → level r n z i ≤ u f t x i) :
    budget μ r n z (A f) (u f t) ≤
      μ.real {x | ∃ i ∈ A f x, u f t x i < b} * ((∑ i, r i) * z ^ ((N : ℝ)⁻¹)) := by
  classical
  let B := {x | ∃ i ∈ A f x, u f t x i < b}
  let C := toMeasurable μ B
  have hm := measurableSet_toMeasurable μ B
  let k := (∑ i, r i) * z ^ ((N : ℝ)⁻¹)
  have hi := (hdef f z hz hz').1 t ht
  have hj := (integrable_const (μ := μ) k).indicator hm
  have h : budget μ r n z (A f) (u f t) ≤ ∫ x, C.indicator (fun _ => k) x ∂μ := by
    apply integral_mono hi hj
    intro x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      exact start_bound hz hz'.le hn hr (hu x) (hh x)
    rw [indicator_of_notMem hx]
    unfold shortfall
    apply Finset.sum_nonpos
    intro i _
    split
    next hi' =>
      have hu' : b ≤ u f t x i := le_of_not_gt fun hbad =>
        hx (subset_toMeasurable μ B (show x ∈ B from ⟨i,hi',hbad⟩))
      simp [max_eq_left (sub_nonpos.mpr ((hb i).trans hu'))]
    next => exact le_rfl
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at h
  simpa only [Measure.real,measure_toMeasurable] using h
/-- Species active somewhere whose order exceeds N while order N is present. -/
def upperMobile (A : F → Ω → Set V) (n : V → ℕ) (N : ℕ) (f : F) : Set V :=
  {i | N < n i ∧ (∃ x, i ∈ A f x) ∧ ∃ y j, j ∈ A f y ∧ n j = N}

/-- The higher orders are mobile. Their concentrations at any site after one
unit of time dominate a fixed positive multiple of the preceding mean. -/
def HigherHeat (μ : Measure Ω) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ N f i, i ∈ upperMobile A n N f →
    (∀ x, i ∈ A f x) ∧ ∀ t, 0 < t →
      Integrable (fun x => u f t x i) μ ∧
      ∀ x, κ * (∫ y, u f t y i ∂μ) ≤ u f (t+1) x i

private theorem descend [Nonempty V] {N : ℕ}
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i)
    (hdef : DeficitComparison μ A u n r) (heat : HigherHeat μ A u n)
    (ha : Act μ A u) (ht : Tail μ (above n A (N+1)) u) :
    Tail μ (above n A N) u := by
  classical
  obtain ⟨κ,hκ,hheat⟩ := heat
  obtain ⟨t,m,ht₀,hm,hmean⟩ := ht.persistent (M := upperMobile A n N)
    (fun f x i hi => ⟨(hheat N f i hi).1 x,hi.1⟩)
    (fun f s h i hi => ((hheat N f i hi).2 s h).1) hu
  obtain ⟨t₀,ht₁,hwin⟩ := ht
  let T := max t t₀
  have hT : 0 < T := ht₀.trans_le (le_max_left _ _)
  have hT' : 0 < T+1 := by positivity
  refine ⟨T+1,hT',?_⟩
  intro ε he
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => r i / (n i:ℝ))
    Finset.univ_nonempty
  let a := r j / (n j:ℝ)
  let R := ∑ i, r i
  have ha' : 0 < a := div_pos (hr j) (by exact_mod_cast hn j)
  have hR : 0 < R := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have har (i : V) : a * (n i:ℝ) ≤ r i :=
    (le_div_iff₀ (by exact_mod_cast hn i : 0 < (n i:ℝ))).mp (hj i (Finset.mem_univ _))
  obtain ⟨b,hb,hact⟩ := ha (T+1) (T+2) hT' (by linarith)
    (ε * a / (4*R)) (by positivity)
  obtain ⟨z,hz,hz',hl⟩ := choose_scale (lt_min hb (mul_pos hκ hm)) hn hr
  let d := a * z ^ ((N:ℝ)⁻¹) / 2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨c,hc,hh⟩ := hwin (ε/2) (half_pos he)
  refine ⟨min d c, lt_min hd hc, ?_⟩
  intro f s hs
  change T+1 ≤ s at hs
  let B := {x | ∃ i ∈ above n A (N+1) f x, u f s x i < c}
  let C := {x | ∃ i ∈ A f x, n i = N ∧ u f s x i < d}
  have hB : μ.real B < ε/2 := hh f s (show t₀ ≤ s from
    (le_max_right t t₀).trans (by change T ≤ s; linarith))
  have hC : μ.real C < ε/2 := by
    by_cases hem : C.Nonempty
    case neg => rw [Set.not_nonempty_iff_eq_empty.mp hem,measureReal_empty]; exact half_pos he
    obtain ⟨x,i,hi,heq,_⟩ := hem
    have hfloor (y : Ω) (k : V) (hk : k ∈ A f y) (hnk : N < n k) :
        level r n z k ≤ u f (T+1) y k := by
      have hupp : k ∈ upperMobile A n N f := ⟨hnk,⟨y,hk⟩,x,i,hi,heq⟩
      exact (hl k).trans ((min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left (hmean f T (le_max_left _ _) k hupp) hκ.le).trans
        (((hheat N f k hupp).2 T hT).2 y)))
    have hi' := bound_start hT' hz hz' hn hr (hu f _ hT') hdef
      (fun k => (hl k).trans (min_le_left _ _)) hfloor
    obtain ⟨hint,hmono⟩ := hdef f z hz hz'
    have hss : 0 < s := hT'.trans_le hs
    have hlow := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun y => shortfall_nonneg r n z (A f y) (u f s y))
      (hint s hss) d
    have hsub : C ⊆ {y | d ≤ shortfall r n z (A f y) (u f s y)} := by
      rintro y ⟨k,hk,heq',hs'⟩
      exact end_bound hz hn har hk heq' hs' ha'
    apply lt_of_mul_lt_mul_left _ hd.le
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hd.le).trans
      (hlow.trans ((hmono hT' hss hs).trans hi'))) ?_
    have hvol := hact f (T+1) ⟨le_rfl,by linarith⟩
    have hvol' := (lt_div_iff₀ (by positivity : 0 < 4 * R)).mp hvol
    unfold R at hvol'
    unfold d
    linarith only [mul_lt_mul_of_pos_right hvol' (Real.rpow_pos_of_pos hz ((N:ℝ)⁻¹))]
  have hsub : {x | ∃ i ∈ above n A N f x, u f s x i < min d c} ⊆ B ∪ C := by
    rintro x ⟨i,⟨hi,hni⟩,hl'⟩
    rcases hni.eq_or_lt with h | h
    · exact Or.inr ⟨i,hi,h.symm,(lt_min_iff.mp hl').1⟩
    · exact Or.inl ⟨i,⟨hi,h⟩,(lt_min_iff.mp hl').2⟩
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans (measureReal_union_le _ _)) (by linarith)

/-- Descending through all orders, including varying supports and varying
lowest orders, requires a heat estimate only above the lowest active order. -/
theorem tail_of_comparison [Nonempty V] (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i)
    (hdef : DeficitComparison μ A u n r) (heat : HigherHeat μ A u n)
    (ha : Act μ A u) : Tail μ A u := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  have htop : Tail μ (above n A (n j+1)) u := by
    refine ⟨1,one_pos,fun ε he => ⟨1,one_pos,?_⟩⟩
    intro f t _
    have heq : {x | ∃ i ∈ above n A (n j+1) f x, u f t x i < 1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨i,hi,_⟩
      exact (Nat.not_succ_le_self _) (hi.2.trans (hj i (Finset.mem_univ _)))
    rw [heq,measureReal_empty]
    exact he
  have hdesc (N : ℕ) (h : Tail μ (above n A N) u) : Tail μ A u := by
    induction N with
    | zero =>
      have hz : above n A 0 = A := by ext f x i; simp [above]
      rwa [hz] at h
    | succ N ih => exact ih (descend hn hr hu hdef heat ha h)
  exact hdesc _ htop

end
end SpatialMemory.Transfer

