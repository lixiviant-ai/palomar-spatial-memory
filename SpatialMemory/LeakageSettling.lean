module

public import SpatialMemory.LeakageFlux

@[expose] public section

namespace SpatialMemory.Cells

open Selection MeasureTheory Set
noncomputable section

variable {Ω P S E F : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
  {μ : Measure Ω} {N : Cells P S}
  {s : F → ℝ → Sample Ω P S} {α β : E → S → ℕ} {k : F → Ω → E → ℝ}

/-- Euclidean length of a vector of species values. -/
def length (v : S → ℝ) := Real.sqrt (∑ i, v i ^ 2)

/-- Sitewise supremum of the absolute directional source over a concentration box. -/
def capacity (α β : E → S → ℕ) (k : E → ℝ) (w : S → ℝ) (box : Set (S → ℝ)) :=
  sSup ((fun v => |w ⬝ᵥ reaction α β k v|) '' box)

theorem le_capacity {k₀ : E → ℝ} {w v : S → ℝ} {box : Set (S → ℝ)}
    (hc : IsCompact box) (hv : v ∈ box) :
    |w ⬝ᵥ reaction α β k₀ v| ≤ capacity α β k₀ w box := by
  have h : Continuous (fun z => |w ⬝ᵥ reaction α β k₀ z|) := by
    unfold dotProduct reaction mono
    fun_prop
  exact le_csSup (hc.image h).bddAbove (mem_image_of_mem _ hv)

private theorem length_pair (w v : S → ℝ) :
    |w ⬝ᵥ v| ≤ length w * length v := by
  unfold length dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |w i|) (fun i => |v i|)

/-- Directional leakage budget at a selected preparation, integrated only
over cells where the tested weight can fail to annihilate the increments. -/
def directional (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (tag : Ω → P) (C : Set P) (w : P → S → ℝ) (box : Ω → Set (S → ℝ)) :=
  ∫ x in {x | tag x ∉ C}, capacity α β (k x) (w (tag x)) (box x) ∂μ

/-- The settling-time obstruction of Section 3.1. The integral estimate is
valid also for zero directional budget. No normalization of the lift is required. -/
theorem directional_bound {t ε L : ℝ} (f : F) (ht : 0 ≤ t)
    (C : Set P) (w : P → S → ℝ) (hw : N.Lift C w)
    (box : Ω → Set (S → ℝ)) (hbox : ∀ x, IsCompact (box x))
    (hu : ∀ a ∈ Icc 0 t, ∀ x, (s f a).value x ∈ box x)
    (hm : MeasurableSet {x | (s f 0).cell x ∉ C})
    (hc : ∀ a, (s f a).cell = (s f 0).cell)
    (h : ChargeTest μ N.mobile s α β k)
    (hlaw : ∀ x, (s f 0).cell x ∈ C → ∀ e, k f x e ≠ 0 →
      (∑ i, (α e i:ℝ)*w ((s f 0).cell x) i) = ∑ i, (β e i:ℝ)*w ((s f 0).cell x) i)
    (hi : IntegrableOn (fun x => capacity α β (k f x) (w ((s f 0).cell x)) (box x))
      {x | (s f 0).cell x ∉ C} μ)
    (hL : 0 ≤ L) (hl : ∀ x, length (w ((s f 0).cell x)) ≤ L)
    (herr : Integrable (fun x => length ((s f t).value x - (s f t).target x)) μ)
    (hε : (∫ x, length ((s f t).value x - (s f t).target x) ∂μ) ≤ ε) :
    let J := directional μ α β (k f) (s f 0).cell C w box
    |charge μ s f 0 C w| ≤ L*ε + t*J ∧
      (0 < J → max 0 (|charge μ s f 0 C w| - L*ε) / J ≤ t) := by
  let J := directional μ α β (k f) (s f 0).cell C w box
  have hclose : |charge μ s f t C w| ≤ L*ε := by
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (herr.const_mul L) ?_).trans ?_
    · apply Filter.Eventually.of_forall
      intro x
      unfold Sample.pair
      rw [hc]
      exact (length_pair _ _).trans (mul_le_mul_of_nonneg_right (hl x) (Real.sqrt_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hε hL
  have hdir : |charge μ s f t C w - charge μ s f 0 C w| ≤ t*J := by
    unfold charge
    rw [(h f t ht w hw.2.1).2.2.2]
    apply abs_integral_le_integral_abs.trans
    have hj : IntegrableOn (fun _ => J) (Icc 0 t) volume := integrableOn_const (by simp)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hj ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      apply abs_integral_le_integral_abs.trans
      unfold J directional
      rw [← integral_indicator hm]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hi.integrable_indicator hm) ?_
      apply Filter.Eventually.of_forall
      intro x
      simp only [hc]
      by_cases hx : (s f 0).cell x ∈ C
      · rw [indicator_of_notMem (show x ∉ {x | (s f 0).cell x ∉ C} from not_not.mpr hx)]
        apply le_of_eq
        rw [abs_eq_zero]
        unfold dotProduct reaction
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro e _
        by_cases h₀ : k f x e = 0
        · simp [h₀]
        have h₁ := hlaw x hx e h₀
        let v := (s f a).value x
        let b := w ((s f 0).cell x)
        calc
          _ = k f x e * mono v (α e) * ((∑ i, (β e i:ℝ)*b i) - ∑ i, (α e i:ℝ)*b i) := by
            rw [← Finset.sum_sub_distrib,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            unfold b v
            ring
          _ = 0 := by unfold b; rw [h₁,sub_self,mul_zero]
      · rw [indicator_of_mem (show x ∈ {x | (s f 0).cell x ∉ C} from hx)]
        exact le_capacity (hbox x) (hu a ha x)
    · simp [Real.volume_real_Icc_of_le ht]
  have hlower : |charge μ s f 0 C w| ≤ L * ε + t * J := by
    have he := abs_sub_abs_le_abs_sub (charge μ s f 0 C w) (charge μ s f t C w)
    rw [abs_sub_comm] at hdir
    linarith
  exact ⟨hlower, fun hJ => (div_le_iff₀ hJ).mpr
    (max_le (mul_nonneg ht hJ.le) (by linarith))⟩

end
end SpatialMemory.Cells

