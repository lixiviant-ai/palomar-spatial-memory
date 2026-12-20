module

public import SpatialMemory.NecessitySelection

@[expose] public section

namespace SpatialMemory.Necessity

open MeasureTheory Set

noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]

/-- Upper envelope for normalized fluxes on a common box of side U ≥ 1. -/
def envelope (α β : E → S → ℕ) (U K : ℝ) :=
  ∑ e, ∑ i, (β e i : ℝ) * K * ∏ j, U ^ α e j

/-- Gross production of inventory in a local set, counting only enabled edges. -/
def gross (α β : E → S → ℕ) (k : Ω → E → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (D : F → Ω → Set E) (f : F) (t : ℝ) (x : Ω) (Z : Set S) : ℝ := by
  classical
  exact ∑ e, ∑ i, if e ∈ D f x ∧ i ∈ Z then produced α β k u f t x e i else 0

private theorem input_le {U : ℝ} {v : S → ℝ} (hU : 1 ≤ U) (hv : ∀ j, v j ∈ Icc (0:ℝ) U)
    (a : S → ℕ) {j : S} (hj : 0 < a j) :
    (∏ i, v i ^ a i) ≤ (∏ i, U ^ a i) * v j := by
  classical
  have hU' : 0 ≤ U := zero_le_one.trans hU
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ (fun i => U ^ a i) (Finset.mem_univ j), mul_assoc]
  apply mul_le_mul _ _ (pow_nonneg (hv j).1 _)
    (Finset.prod_nonneg (fun _ _ => pow_nonneg hU' _))
  · exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hv i).1 _)
      (fun i _ => pow_le_pow_left₀ (hv i).1 (hv i).2 _)
  · have he : a j = (a j - 1) + 1 := by omega
    calc
      _ = v j ^ (a j - 1) * v j := by rw [← pow_succ,← he]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (hv j).1 (hv j).2 _).trans
          (pow_le_pow_right₀ hU (Nat.sub_le _ _))) (hv j).1

variable {α β : E → S → ℕ} {k : Ω → E → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {D : F → Ω → Set E} {A : F → Ω → Set S}

omit [MeasurableSpace Ω] in
theorem gross_le {U K : ℝ} (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K)
    (f : F) (t : ℝ) (x : Ω) (hu : ∀ i, u f t x i ∈ Icc (0:ℝ) U)
    (Z : Set S) (d : ℝ) (hd : 0 ≤ d)
    (hZ : Siphon (inputs α) (inputs β) (tagAt A D u 0 f x) Z ∨ 1 ≤ d) :
    gross α β k u D f t x Z ≤ envelope α β U K * (stock (u f t x) Z + d) := by
  classical
  have hU' : 0 ≤ U := zero_le_one.trans hU
  have hzero : 0 ≤ stock (u f t x) Z :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun j _ => (hu j).1) _
  unfold gross envelope
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h₀ : 0 ≤ (β e i:ℝ) * K * ∏ j, U ^ α e j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (Finset.prod_nonneg fun j _ => pow_nonneg hU' _)
  split
  next h =>
    by_cases hi : β e i = 0
    · simp [produced, hi]
    unfold produced
    rw [mul_assoc ((β e i:ℝ) * K)]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hk x e).2 (Nat.cast_nonneg _)) _
      (Finset.prod_nonneg fun j _ => pow_nonneg (hu j).1 _) (mul_nonneg (Nat.cast_nonneg _) hK)
    rcases hZ with hZ|hZ
    · obtain ⟨j,hj,hjZ⟩ := hZ.2.2 e h.1 i (Nat.pos_of_ne_zero hi) h.2
      have hle : u f t x j ≤ stock (u f t x) Z := by
        have hh := Finset.single_le_sum (f := fun l => Z.indicator (u f t x) l)
          (fun l _ => indicator_nonneg (fun a _ => (hu a).1) l) (Finset.mem_univ j)
        rwa [indicator_of_mem hjZ] at hh
      exact (input_le hU hu (α e) hj).trans (mul_le_mul_of_nonneg_left
        (hle.trans (le_add_of_nonneg_right hd)) (Finset.prod_nonneg fun j _ => pow_nonneg hU' _))
    · exact (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hu j).1 _)
        (fun j _ => pow_le_pow_left₀ (hu j).1 (hu j).2 (α e j))).trans
        (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => pow_nonneg hU' _)
          (hZ.trans (le_add_of_nonneg_left hzero)))
  next => exact mul_nonneg h₀ (add_nonneg hzero hd)

/-- Integrated inventory with spatially varying local weights. -/
def total (μ : Measure Ω) (u : F → ℝ → Ω → S → ℝ) (f : F)
    (Z : Ω → Set S) (t : ℝ) := ∫ x, stock (u f t x) (Z x) ∂μ

/-- Weak mass upper test. A spatially constant mobile part kills the diffusion
term. Dropping all consumption leaves just gross production on the right. -/
def MassTest (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (D : F → Ω → Set E) (M : F → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ f (Z : Ω → Set S), (∀ I, MeasurableSet {x | Z x = I}) →
    (∃ J, ∀ x, Z x ∩ M f = J) →
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => stock (u f t x) (Z x)) μ) ∧
    ContinuousOn (total μ u f Z) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, Integrable (fun x => gross α β k u D f t x (Z x)) μ ∧
      ∃ v, HasDerivAt (total μ u f Z) v t ∧
        v ≤ ∫ x, gross α β k u D f t x (Z x) ∂μ

private theorem gronwall {H : ℝ → ℝ} {C b : ℝ}
    (hc : ContinuousOn H (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v, HasDerivAt H v t ∧ v ≤ C * (H t + b)) :
    H 1 + b ≤ Real.exp C * (H 0 + b) := by
  let g := fun t => Real.exp (-C*t) * (H t + b)
  have hg (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨v,hv,h⟩ := hd t ht
    have hf : HasDerivAt g (Real.exp (-C*t) * (-C) * (H t + b) + Real.exp (-C*t) * v) t := by
      simpa [g,Pi.mul_def] using (((hasDerivAt_id' t).const_mul (-C)).exp.mul (hv.add_const b))
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.deriv]
    linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-C*t)).le]
  have hm : AntitoneOn g (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (ContinuousOn.mul (by fun_prop) (hc.add continuousOn_const))
      (fun t ht => (hg t ht).1.differentiableWithinAt) (fun t ht => (hg t ht).2)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [g,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos C)] using h

variable {μ : Measure Ω} {M : F → Set S} {U K : ℝ}

/-- Under a stock test, a siphon inventory plus a static penalty grows
at most exponentially to time one. The penalty may cover sites at which
there is no minimizing siphon for the required mobile part. -/
theorem transport (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K)
    (hu : ∀ f t, t ∈ Icc (0:ℝ) 1 → ∀ x i, u f t x i ∈ Icc (0:ℝ) U)
    (h : MassTest μ α β k D M u) (f : F)
    (Z : Ω → Set S) (hm : ∀ I, MeasurableSet {x | Z x = I})
    (hmob : ∃ J, ∀ x, Z x ∩ M f = J)
    (d : Ω → ℝ) (hi : Integrable d μ) (hd : ∀ x, 0 ≤ d x)
    (hz : ∀ x, Siphon (inputs α) (inputs β) (tagAt A D u 0 f x) (Z x) ∨
      Z x = ∅ ∨ 1 ≤ d x) :
    total μ u f Z 1 + (∫ x, d x ∂μ) ≤
      Real.exp (envelope α β U K) * (total μ u f Z 0 + ∫ x, d x ∂μ) := by
  obtain ⟨hint,hc,hder⟩ := h f Z hm hmob
  refine gronwall hc ?_
  intro t ht
  obtain ⟨hg,v,hv,hv'⟩ := hder t ht
  refine ⟨v,hv,hv'.trans ?_⟩
  have h₁ := hint t (Ioo_subset_Icc_self ht)
  unfold total
  rw [← integral_add h₁ hi, ← integral_const_mul]
  refine integral_mono hg ((h₁.add hi).const_mul _) ?_
  intro x
  dsimp only
  rcases hz x with hs|he|hp
  · exact gross_le hU hK hk f t x (hu f t (Ioo_subset_Icc_self ht) x) _ _ (hd x) (.inl hs)
  · have hnon : 0 ≤ envelope α β U K :=
      Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK)
          (Finset.prod_nonneg fun j _ => pow_nonneg (zero_le_one.trans hU) _)
    simpa [he,gross,stock] using mul_nonneg hnon (hd x)
  · exact gross_le (A := A) hU hK hk f t x (hu f t (Ioo_subset_Icc_self ht) x) _ _ (hd x) (.inr hp)

end
end SpatialMemory.Necessity

