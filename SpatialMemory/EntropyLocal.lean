module

public import SpatialMemory.SelectionReaction

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Filter Topology Selection
noncomputable section
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]

/-- Squared root-monomial mismatch with the reference edge weight. -/
def edgeD (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ) (u : S → ℝ) (e : E) :=
  k e * mono r (α e) * (√(mono (u/r) (α e)) - √(mono (u/r) (β e)))^2

/-- Local dissipation with Gᵢ = dᵢ |∇uᵢ|². -/
def diss (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ) (u G : S → ℝ) :=
  (∑ i, G i / u i) + ∑ e, edgeD α β r k u e

/-- Relative entropy integrated over the vessel. -/
def totalH (μ : Measure Ω) (q : F → Ω → S → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (f : F) (t : ℝ) := ∫ x, entropy (q f x) (u f t x) ∂μ

/-- Spatial dissipation for the family of preparations. -/
def totalD (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (k : F → Ω → E → ℝ) (u G : F → ℝ → Ω → S → ℝ) (f : F) (t : ℝ) :=
  ∫ x, diss α β r (k f x) (u f t x) (G f t x) ∂μ

/-- Common positive regularization in normalized concentrations. -/
def shift (r u : S → ℝ) (δ : ℝ) := fun i => u i + δ*r i

/-- Right side, with sign reversed, of the regularized entropy chain rule. -/
def production (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ)
    (u G : S → ℝ) (δ : ℝ) :=
  (∑ i, G i / shift r u δ i) -
    ∑ i, reaction α β k u i * log (shift r u δ i / r i)

variable {r u G : S → ℝ} {α β : E → S → ℕ} {k : E → ℝ}

theorem root_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b)^2 ≤ a * log (a/b) - a + b := by
  have h := log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hb.le, log_sqrt ha.le] at h
  have h1 : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun v => v * √b) (sq_sqrt ha.le)]
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a _ 1, h1] at h2
  rw [log_div ha.ne' hb.ne',sub_sq,sq_sqrt ha.le,sq_sqrt hb.le]
  linarith

theorem mono_positive (hu : ∀ i, 0 < u i) (a : S → ℕ) : 0 < mono u a :=
  Finset.prod_pos fun i _ => pow_pos (hu i) _

theorem mono_scale (hr : ∀ i, 0 < r i) (u : S → ℝ) (a : S → ℕ) :
    mono u a = mono r a * mono (u/r) a := by
  unfold mono
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.div_apply,← mul_pow,mul_div_cancel₀ _ (hr i).ne']

theorem mono_log (hu : ∀ i, 0 < u i) (a : S → ℕ) :
    log (mono u a) = ∑ i, (a i : ℝ) * log (u i) := by
  rw [mono,Real.log_prod (fun i _ => (pow_pos (hu i) _).ne')]
  simp [log_pow]

theorem source_pair (hr : ∀ i, 0 < r i) (α β : E → S → ℕ) (k : E → ℝ)
    (u v : S → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, reaction α β k u i * log (v i/r i)) =
      ∑ e, k e * mono r (α e) * (mono (u/r) (α e) *
        (log (mono (v/r) (β e)) - log (mono (v/r) (α e)))) := by
  unfold reaction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hvr : ∀ i, 0 < (v/r) i := fun i => div_pos (hv i) (hr i)
  rw [mono_log hvr,mono_log hvr,mono_scale hr u,← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.div_apply]
  ring

theorem diss_nonneg (hr : ∀ i, 0 < r i) (hk : ∀ e, 0 ≤ k e)
    (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ G i) (α β : E → S → ℕ) :
    0 ≤ diss α β r k u G :=
  add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (hg i) (hu i))
    (Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hk e) (mono_positive hr _).le) (sq_nonneg _))

theorem diss_le (hr : ∀ i, 0 < r i) (hk : ∀ e, 0 ≤ k e)
    (hu : ∀ i, 0 < u i) (hb : Balance α β k r) (G : S → ℝ) :
    diss α β r k u G ≤ production α β r k u G 0 := by
  have hv : ∀ i, 0 < (u/r) i := fun i => div_pos (hu i) (hr i)
  have hbal := hb (mono (u/r))
  have hsh : shift r u 0 = u := by ext; simp [shift]
  unfold diss production
  rw [hsh,source_pair hr α β k u u hu]
  have h : (∑ e, edgeD α β r k u e) ≤
      ∑ e, k e * mono r (α e) * (mono (u/r) (β e) - mono (u/r) (α e) -
      mono (u/r) (α e) * (log (mono (u/r) (β e)) - log (mono (u/r) (α e)))) := by
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hk e) (mono_positive hr _).le)
    have hh := root_bound (mono_positive hv (α e)) (mono_positive hv (β e))
    rw [log_div (mono_positive hv _).ne' (mono_positive hv _).ne'] at hh
    linarith
  simp only [mul_sub,Finset.sum_sub_distrib] at h ⊢
  linarith

theorem production_lower (hr : ∀ i, 0 < r i) (hu : ∀ i, 0 ≤ u i)
    (hg : ∀ i, 0 ≤ G i) (α β : E → S → ℕ) {U B δ : ℝ}
    (hk : ∀ e, 0 ≤ k e) (hB : ∀ e, k e ≤ B) (hU : ∀ i, u i ≤ U)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    -(∑ e, B * mono r (α e) * mono ((fun _ => U : S → ℝ) / r + 1) (β e)) ≤
      production α β r k u G δ := by
  let v := shift r u δ
  have hv (i : S) : 0 < v i := add_pos_of_nonneg_of_pos (hu i) (mul_pos hd (hr i))
  have hvr : ∀ i, 0 < (v/r) i := fun i => div_pos (hv i) (hr i)
  unfold production
  rw [source_pair hr α β k u v hv]
  have hpos : 0 ≤ ∑ i, G i / v i := Finset.sum_nonneg fun i _ => div_nonneg (hg i) (hv i).le
  refine le_trans ?_ (sub_le_sub hpos le_rfl)
  rw [zero_sub,neg_le_neg_iff]
  apply Finset.sum_le_sum
  intro e _
  have hae := mono_positive hvr (α e)
  have hbe := mono_positive hvr (β e)
  have h0 (i) : 0 ≤ (u/r) i := div_nonneg (hu i) (hr i).le
  have h1 : 0 ≤ mono (u/r) (α e) :=
    Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _
  have h2 : mono (u/r) (α e) ≤ mono (v/r) (α e) := by
    apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h0 i) _)
    intro i _
    exact pow_le_pow_left₀ (h0 i) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_pos hd (hr i)).le) (hr i).le) _
  have h3 : mono (v/r) (β e) ≤ mono ((fun _ => U : S → ℝ) / r + 1) (β e) := by
    apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hvr i).le _)
    intro i _
    apply pow_le_pow_left₀ (hvr i).le
    simp only [v,shift,Pi.div_apply,Pi.add_apply,Pi.one_apply,add_div,
      mul_div_cancel_right₀ _ (hr i).ne']
    exact add_le_add (div_le_div_of_nonneg_right (hU i) (hr i).le) hd'
  have hh := log_le_sub_one_of_pos (div_pos hbe hae)
  rw [log_div hbe.ne' hae.ne'] at hh
  have hl := mul_le_mul_of_nonneg_left hh h1
  have ht := mul_le_mul_of_nonneg_right h2 (div_pos hbe hae).le
  rw [mul_div_cancel₀ _ hae.ne'] at ht
  exact (mul_le_mul_of_nonneg_left (by linarith : mono (u/r) (α e) *
    (log (mono (v/r) (β e)) - log (mono (v/r) (α e))) ≤ mono (v/r) (β e))
      (mul_nonneg (hk e) (mono_positive hr _).le)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (hB e) (mono_positive hr _).le) h3
      hbe.le (mul_nonneg ((hk e).trans (hB e)) (mono_positive hr _).le))

theorem production_continuous (hr : ∀ i, 0 < r i) (hu : ∀ i, 0 < u i)
    (α β : E → S → ℕ) (k : E → ℝ) (G : S → ℝ) :
    ContinuousAt (production α β r k u G) 0 := by
  have hz (i : S) : shift r u 0 i ≠ 0 := by simpa [shift] using (hu i).ne'
  have hq (i : S) : shift r u 0 i / r i ≠ 0 := div_ne_zero (hz i) (hr i).ne'
  have hs (i : S) : Continuous (fun t => shift r u t i) := by unfold shift; fun_prop
  unfold production
  fun_prop (disch := first | exact hz _ | exact hq _)

end
end SpatialMemory

