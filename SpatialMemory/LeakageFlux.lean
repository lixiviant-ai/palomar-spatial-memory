module

public import SpatialMemory.Timeline
public import SpatialMemory.SelectionReaction

@[expose] public section

namespace SpatialMemory.Cells

open Selection MeasureTheory Set
noncomputable section

variable {Ω P S E F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Cells P S}
  {s : F → ℝ → Sample Ω P S} {α β : E → S → ℕ} {k : F → Ω → E → ℝ}

/-- A simultaneous bound on charge fluxes for unit sup-norm weights. -/
def speed (α β : E → S → ℕ) (U K : ℝ) : ℝ :=
  ∑ e, K * (∏ j, U ^ α e j) * ∑ i, |(β e i:ℝ) - α e i|

private theorem point_bound {U K : ℝ} (_hU : 0 ≤ U) (hK : 0 ≤ K)
    {k₀ : E → ℝ} {v b : S → ℝ} (hk : ∀ e, k₀ e ∈ Icc (0:ℝ) K)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) U) (hb : ∀ i, |b i| ≤ 1) :
    |b ⬝ᵥ reaction α β k₀ v| ≤ speed α β U K := by
  unfold dotProduct reaction speed
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hm : mono v (α e) ≤ ∏ j, U ^ α e j :=
    Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hv j).1 _)
      (fun j _ => pow_le_pow_left₀ (hv j).1 (hv j).2 _)
  have hn : 0 ≤ mono v (α e) := Finset.prod_nonneg fun j _ => pow_nonneg (hv j).1 _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hk e).1 hn)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hk e).2 hm hn hK) (abs_nonneg _)

private theorem point_zero {D : Set E} {k₀ : E → ℝ} {v b : S → ℝ}
    (hk : ∀ e, k₀ e ≠ 0 → e ∈ D)
    (hb : ∀ e ∈ D, (∑ i, (α e i:ℝ)*b i) = ∑ i, (β e i:ℝ)*b i) :
    b ⬝ᵥ reaction α β k₀ v = 0 := by
  unfold dotProduct reaction
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : k₀ e = 0
  · simp [h]
  calc
    _ = k₀ e * mono v (α e) * ((∑ i, (β e i:ℝ)*b i) - ∑ i, (α e i:ℝ)*b i) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [hb e (hk e h),sub_self,mul_zero]

/-- Weak reaction balance tested against a vector with constant mobile
coordinates. The evolving concentration is paired after subtraction of
its time-independent target. Require integrable charge slices and test
the same flux for spatial and temporal integrability before accumulation. -/
def ChargeTest (μ : Measure Ω) (mobile : Set S) (s : F → ℝ → Sample Ω P S)
    (α β : E → S → ℕ) (k : F → Ω → E → ℝ) : Prop :=
  ∀ f t, 0 ≤ t → ∀ w : P → S → ℝ, (∀ p q, ∀ i ∈ mobile, w p i = w q i) →
    let flux := fun (a : ℝ) (x : Ω) =>
      w ((s f a).cell x) ⬝ᵥ reaction α β (k f x) ((s f a).value x)
    Integrable ((s f t).pair w) μ ∧
    (∀ᵐ a ∂volume.restrict (Icc 0 t), Integrable (flux a) μ) ∧
    IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Icc 0 t) volume ∧
    (∫ x, (s f t).pair w x ∂μ) - (∫ x, (s f 0).pair w x ∂μ) =
      ∫ a in Icc 0 t, ∫ x, flux a x ∂μ

/-- The directional flux is supported on the union of omitted cells. -/
theorem leakage_bound {U K t : ℝ} {D : P → Set E} (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hlaw : ∀ p, ∀ b ∈ N.laws p, ∀ e ∈ D p,
      (∑ i, (α e i : ℝ)*b i) = ∑ i, (β e i : ℝ)*b i)
    (hk : ∀ f x e, k f x e ∈ Icc (0:ℝ) K)
    (he : ∀ f x e, k f x e ≠ 0 → e ∈ D ((s f 0).cell x))
    (hu : ∀ f t, 0 ≤ t → ∀ x i, (s f t).value x i ∈ Icc (0:ℝ) U)
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (h : ChargeTest μ N.mobile s α β k) (f : F) (ht : 0 ≤ t)
    (C : Set P) (w : P → S → ℝ) (hw : w ∈ N.Allowed C) :
    |charge μ s f t C w - charge μ s f 0 C w| ≤ t * speed α β U K * omitted (masses μ s) C f := by
  let B := {x | (s f 0).cell x ∉ C}
  have hmB : MeasurableSet B := by
    have hb : B = ⋃ p : {p // p ∉ C}, {x | (s f 0).cell x = p.val} := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨⟨(s f 0).cell x,hx⟩,rfl⟩, fun hx => by
        obtain ⟨p,hp⟩ := mem_iUnion.mp hx
        exact fun hC => p.property ((show (s f 0).cell x = p.val from hp) ▸ hC)⟩
    rw [hb]
    exact MeasurableSet.iUnion fun p => hm _ _
  have hmass : μ.real B = omitted (masses μ s) C f := volume_sum μ _ (hm f) C
  let H := speed α β U K
  have hnorm (p : P) (i : S) : |w p i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (w p) i).trans ((norm_le_pi_norm w p).trans hw.2)
  unfold charge
  obtain ⟨_,hspace,htime,hbal⟩ := h f t ht w hw.1.2.1
  rw [hbal, ← hmass]
  apply abs_integral_le_integral_abs.trans
  let g := fun _ : ℝ => μ.real B * H
  have hg : IntegrableOn g (Icc 0 t) volume := by
    exact integrableOn_const (by simp)
  refine (integral_mono_ae htime.integrable.abs hg ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hspace] with a ha hi
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_ae hi.abs
      ((integrable_const H).indicator hmB) ?_).trans ?_
    · apply Filter.Eventually.of_forall
      intro x
      simp only [hc]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        exact point_bound hU hK (hk f x) (hu f a ha.1 x) (hnorm _)
      · rw [indicator_of_notMem hx,point_zero (he f x)
          (hlaw _ _ (hw.1.1 _ (not_not.mp hx))),abs_zero]
    · simp [g,integral_indicator hmB]
  · simp [g,H,Real.volume_real_Icc_of_le ht,mul_assoc,mul_comm]

/-- Uniform control on any fixed time window, simultaneously for all
retained sets and all normalized compatible lifts. -/
theorem leaks_of_mass {U K : ℝ} {D : P → Set E} (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hlaw : ∀ p, ∀ b ∈ N.laws p, ∀ e ∈ D p,
      (∑ i, (α e i : ℝ)*b i) = ∑ i, (β e i : ℝ)*b i)
    (hk : ∀ f x e, k f x e ∈ Icc (0:ℝ) K)
    (he : ∀ f x e, k f x e ≠ 0 → e ∈ D ((s f 0).cell x))
    (hu : ∀ f t, 0 ≤ t → ∀ x i, (s f t).value x i ∈ Icc (0:ℝ) U)
    (hm : ∀ f p, MeasurableSet {x | (s f 0).cell x = p})
    (hc : ∀ f t, (s f t).cell = (s f 0).cell)
    (h : ChargeTest μ N.mobile s α β k) :
    Leaks μ N s := by
  intro T hT
  refine ⟨T * (|speed α β U K| + 1), by positivity,?_⟩
  intro f t ht C w hw
  refine (leakage_bound hU hK hlaw hk he hu hm hc h f ht.1 C w hw).trans ?_
  have ho : 0 ≤ omitted (masses μ s) C f := by
    change 0 ≤ omitted (fun _ : Unit => fun p => μ.real {x | (s f 0).cell x = p}) C ()
    rw [← volume_sum μ _ (hm f) C]
    exact measureReal_nonneg
  apply mul_le_mul_of_nonneg_right _ ho
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    ht.1).trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))

end
end SpatialMemory.Cells

