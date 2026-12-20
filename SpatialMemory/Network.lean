module
public import SpatialMemory.Static
public import SpatialMemory.EntropyLocal

@[expose] public section
namespace SpatialMemory
open Real Set MeasureTheory Selection
noncomputable section
variable {S E P : Type*} [Fintype S] [Fintype E]

def lawsOf (α β : E → S → ℕ) (D : Set E) : Submodule ℝ (S → ℝ) where
  carrier := {w | ∀ e ∈ D, (∑ i, (α e i : ℝ)*w i) = ∑ i, (β e i : ℝ)*w i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e he
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx e he,hy e he]
  smul_mem' := by
    intro c x hx e he
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hx e he]

def flag (D : Set E) : E → ℝ := D.indicator (fun _ => 1)

def network (α β : E → S → ℕ) (r : S → ℝ) (hr : ∀ i, 0 < r i)
    (enabled : P → Set E) (mobile : Set S) : Cells P S where
  ref := r
  positive := hr
  mobile := mobile
  laws := fun p => lawsOf α β (enabled p)
  loss := fun p m v => ‖mobile.indicator v - m‖ + ∑ e, edgeD α β r (flag (enabled p)) v e
  cont := by
    intro p m
    have h : Continuous (fun v : S → ℝ => mobile.indicator v) := by
      apply continuous_pi
      intro i
      by_cases hi : i ∈ mobile
      · simp only [indicator_of_mem hi]; exact continuous_apply _
      · simp only [indicator_of_notMem hi]; exact continuous_const
    apply Continuous.add ((h.sub continuous_const).norm)
    unfold edgeD mono
    simp only [Pi.div_apply, div_eq_mul_inv]
    fun_prop
  nonneg := by
    intro p m v
    exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) e)
        (mono_positive hr _).le) (sq_nonneg _))
  exactLaw := by
    intro p m v hv hz
    have hn (e : E) (_ : e ∈ Finset.univ) : 0 ≤ edgeD α β r (flag (enabled p)) v e :=
      mul_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) e)
        (mono_positive hr _).le) (sq_nonneg _)
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _)
      (Finset.sum_nonneg hn)).mp hz
    constructor
    · intro e he
      have eq := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h₂ e (Finset.mem_univ e)
      rw [edgeD,flag,indicator_of_mem he,one_mul] at eq
      have hv' (i : S) : 0 < (v/r) i := div_pos (hv i) (hr i)
      have h := sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp eq).resolve_left (mono_positive hr _).ne'))
      have l := congrArg Real.log ((Real.sqrt_inj (mono_positive hv' _).le
        (mono_positive hv' _).le).mp h)
      rw [mono_log hv',mono_log hv'] at l
      exact l
    · intro i hi
      rw [← sub_eq_zero.mp (norm_eq_zero.mp h₁),indicator_of_mem hi]
  shift := by
    intro p m n v
    rw [dist_eq_norm]
    have h := dist_triangle (mobile.indicator v) n m
    simp only [dist_eq_norm] at h
    linarith

end
end SpatialMemory
