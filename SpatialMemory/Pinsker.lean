module

public import SpatialMemory.Timeline

@[expose] public section

namespace SpatialMemory.Cells
open MeasureTheory Filter
noncomputable section

/-- Testing the entropy at two opposite tilts costs only target mass. -/
theorem two_tilts {q u a : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a * |u - q| ≤ (u * Real.log (u/q) - u + q) + a^2 * q := by
  have aux (b : ℝ) (hb : |b| ≤ 1) :
      b * (u - q) ≤ (u * Real.log (u/q) - u + q) + b^2 * q := by
    have h := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hb)) hq.le
    linarith [scalar_fenchel hq hu b]
  rcases le_total q u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux a (by rwa [abs_of_nonneg ha])
  · rw [abs_of_nonpos (sub_nonpos.mpr h), mul_neg, ← neg_mul]
    simpa only [neg_sq] using aux (-a) (by rwa [abs_neg,abs_of_nonneg ha])

variable {P S F Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    {s : F → ℝ → Sample Ω P S}

def l1 (μ : Measure Ω) (s : F → ℝ → Sample Ω P S) (f : F) (t : ℝ) : ℝ :=
  ∫ x, ∑ i, |(s f t).value x i - (s f t).target x i| ∂μ

/-- The mass bound is integrated, so the targets need no uniform pointwise ceiling. -/
theorem l1_of_attraction {H : F → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (att : Attracted H)
    (h : ∀ f t, 0 < t →
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ (s f t).value x i ∧ 0 < (s f t).target x i) ∧
      (∀ i, Integrable (fun x => (s f t).value x i) μ ∧
        Integrable (fun x => (s f t).target x i) μ) ∧
      Integrable (fun x => entropy ((s f t).target x) ((s f t).value x)) μ ∧
      (∫ x, entropy ((s f t).target x) ((s f t).value x) ∂μ) ≤ H f t ∧
      (∫ x, ∑ i, (s f t).target x i ∂μ) ≤ M) : Attracted (l1 μ s) := by
  intro ε hε
  let a := min 1 (ε / 2 / (M+1))
  have ha : 0 < a := lt_min zero_lt_one (div_pos (half_pos hε) (by linarith))
  have ha' : a * (M+1) ≤ ε / 2 := (le_div_iff₀ (by linarith : 0 < M+1)).mp (min_le_right _ _)
  obtain ⟨T,hT,hatt⟩ := att (a * (ε/2)) (mul_pos ha (half_pos hε))
  refine ⟨T,hT,?_⟩
  intro f t ht
  obtain ⟨hp,hi,he,hh,hm⟩ := h f t (hT.trans_le ht)
  have hq : Integrable (fun x => ∑ i, (s f t).target x i) μ :=
    integrable_finsetSum _ fun i _ => (hi i).2
  have hl : Integrable (fun x => ∑ i, |(s f t).value x i - (s f t).target x i|) μ :=
    integrable_finsetSum _ fun i _ => ((hi i).1.sub (hi i).2).abs
  apply lt_of_mul_lt_mul_left _ ha.le
  unfold l1
  rw [← integral_const_mul]
  refine lt_of_le_of_lt (integral_mono_ae (hl.const_mul a) (he.add (hq.const_mul (a^2))) ?_) ?_
  · filter_upwards [hp] with x hx
    simp only [Pi.add_apply, entropy, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => two_tilts (hx i).2 (hx i).1 ha.le (min_le_left _ _)
  · simp only [Pi.add_apply]
    rw [integral_add he (hq.const_mul (a^2)), integral_const_mul]
    have h1 := hh.trans_lt (hatt f t ht)
    have h2 := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
    have h3 := mul_le_mul_of_nonneg_left ha' ha.le
    linarith [sq_nonneg a]

variable [Fintype P] {N : Cells P S}

theorem charge_le_l1 {f : F} {t : ℝ}
    (hi : ∀ i, Integrable (fun x => (s f t).value x i) μ ∧
        Integrable (fun x => (s f t).target x i) μ)
    {C : Set P} {w : P → S → ℝ} (hw : w ∈ N.Allowed C) :
    |charge μ s f t C w| ≤ l1 μ s f t := by
  apply abs_integral_le_integral_abs.trans
  refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    (integrable_finsetSum _ fun i _ => ((hi i).1.sub (hi i).2).abs) (.of_forall ?_)
  intro x
  unfold Sample.pair dotProduct
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hw' : |w ((s f t).cell x) i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_le_pi_norm w _).trans hw.2)
  rw [abs_mul, Pi.sub_apply]
  exact mul_le_of_le_one_left (abs_nonneg _) hw'

theorem emerging_of_l1 (att : Attracted (l1 μ s)) (leak : Leaks μ N s)
    (hi : ∀ f t, 0 < t → ∀ i, Integrable (fun x => (s f t).value x i) μ ∧
        Integrable (fun x => (s f t).target x i) μ) :
    Emerging (masses μ s) N.Allowed (charge μ s) := by
  apply emerging_of_attraction att _ leak
  intro ε he
  exact ⟨ε,he,fun f t ht h _ _ hw => (charge_le_l1 (hi f t ht) hw).trans_lt h⟩

end
end SpatialMemory.Cells
