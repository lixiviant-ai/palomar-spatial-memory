module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-! Local constrained exponential tilting.
The coercivity, finite minimization and directional derivative arguments
are adapted from SpatialRelaxation.Equilibrium (Apache-2.0). -/

@[expose] public section

open Real Set
namespace SpatialMemory.Selection
noncomputable section

private noncomputable def offset (q m : ℝ) := |2*m*(1-log (2*m/q))|

/-- A supporting tangent at log(2m/q) controls large positive
coordinates. The affine term alone controls negative coordinates. -/
theorem dualBound (q m x : ℝ) (hq : 0 < q) (hm : 0 < m) :
    m * |x| ≤ q * exp x - m*x + |2*m*(1-log (2*m/q))| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    have a := add_one_le_exp (x - log (2*m/q))
    rw [exp_sub, exp_log (by positivity : 0 < 2*m/q), div_div_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 2*m)] at a
    linarith only [a, neg_le_abs (2*m*(1-log (2*m/q)))]
  · rw [abs_of_nonpos h]
    linarith [mul_pos hq (exp_pos x), abs_nonneg (2*m*(1-log (2*m/q)))]

variable {S : Type*} [Fintype S]

noncomputable def dualEnergy (q m w : S → ℝ) := ∑ i, (q i * exp (w i) - m i * w i)

variable (K : Submodule ℝ (S → ℝ))


theorem dualMinimum (q m : S → ℝ) (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) :
    ∃ w, w ∈ K ∧ ∀ v, v ∈ K → dualEnergy q m w ≤ dualEnergy q m v := by
  let H := dualEnergy q m 0 + ∑ i, offset (q i) (m i)
  let box := Icc (fun i => -(H / m i)) (fun i => H / m i)
  have sub (v : S → ℝ) (h : dualEnergy q m v ≤ dualEnergy q m 0) : v ∈ box := by
    have bd (i : S) : |v i| ≤ H / m i := by
      rw [le_div_iff₀ (hm i), mul_comm]
      have nn (j : S) (_ : j ∈ Finset.univ) := mul_nonneg (hm j).le (abs_nonneg (v j))
      have hi := Finset.single_le_sum nn (Finset.mem_univ i)
      have sum := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => dualBound (q j) (m j) (v j) (hq j) (hm j))
      rw [Finset.sum_add_distrib] at sum
      exact hi.trans (sum.trans (add_le_add h le_rfl))
    exact ⟨fun i => (abs_le.mp (bd i)).1, fun i => (abs_le.mp (bd i)).2⟩
  have closed : IsClosed {v | v ∈ K} := K.closed_of_finiteDimensional
  have cmp : IsCompact (box ∩ {v | v ∈ K}) := isCompact_Icc.inter_right closed
  have zero : 0 ∈ K := K.zero_mem
  have hc : Continuous (dualEnergy q m) := by unfold dualEnergy; fun_prop
  obtain ⟨w,hw,low⟩ := cmp.exists_isMinOn ⟨0,sub 0 le_rfl,zero⟩ hc.continuousOn
  refine ⟨w,hw.2,?_⟩
  intro v hv
  rcases le_total (dualEnergy q m v) (dualEnergy q m 0) with l|l
  · exact low ⟨sub v l,hv⟩
  · exact (low ⟨sub 0 le_rfl,zero⟩).trans l
noncomputable def tilt (q w : S → ℝ) := fun i => q i * exp (w i)


theorem dualClass (q m w : S → ℝ) (hw : w ∈ K)
    (low : ∀ v, v ∈ K → dualEnergy q m w ≤ dualEnergy q m v) :
    ∀ h ∈ K, h ⬝ᵥ (tilt q w - m) = 0 := by
  intro h hh
  let path := fun t : ℝ => fun i => w i + t * h i
  have inv (t : ℝ) : path t ∈ K := K.add_mem hw (K.smul_mem t hh)
  have min : IsLocalMin (fun t => dualEnergy q m (path t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have z : path 0 = w := by ext; simp [path]
    change dualEnergy q m (path 0) ≤ dualEnergy q m (path t)
    rw [z]
    exact low _ (inv t)
  have d (i : S) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => q i * exp (path t i) - m i * path t i)
        (h i * (tilt q w i - m i)) 0 := by
    have a : HasDerivAt (fun t => path t i) (h i) 0 := by
      simpa [path] using! (((hasDerivAt_id' (0:ℝ)).mul_const (h i)).const_add (w i))
    convert! (a.exp.const_mul (q i)).sub (a.const_mul (m i)) using 1
    simp only [tilt, path, zero_mul, add_zero]
    ring
  exact (HasDerivAt.fun_sum d).deriv.symm.trans min.deriv_eq_zero

theorem dualUnique {q m w z : S → ℝ} (hq : ∀ i, 0 < q i)
    (hw : w ∈ K) (hz : z ∈ K)
    (h1 : ∀ h ∈ K, h ⬝ᵥ (tilt q w - m) = 0)
    (h2 : ∀ h ∈ K, h ⬝ᵥ (tilt q z - m) = 0) : w = z := by
  have he := congrArg₂ (fun x y : ℝ => x - y)
    (h1 _ (K.sub_mem hw hz)) (h2 _ (K.sub_mem hw hz))
  simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, sub_zero] at he
  have mono (i : S) (h : w i ≠ z i) :
      0 < (w i-z i)*(tilt q w i-m i) - (w i-z i)*(tilt q z i-m i) := by
    rw [← mul_sub,sub_sub_sub_cancel_right]
    unfold tilt
    rcases h.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (mul_lt_mul_of_pos_left (exp_strictMono h) (hq i)))
    exact mul_pos (sub_pos.mpr h)
      (sub_pos.mpr (mul_lt_mul_of_pos_left (exp_strictMono h) (hq i)))
  ext i
  by_contra hi
  exact (Finset.sum_pos' (fun j _ => by
    rcases eq_or_ne (w j) (z j) with e | e
    · simp [e]
    · exact (mono j e).le) ⟨i,Finset.mem_univ _,mono i hi⟩).ne' he

def selected (q m : S → ℝ) : S → ℝ :=
  open Classical in
  if h : (∀ i, 0 < q i) ∧ ∀ i, 0 < m i then
    (dualMinimum K q m h.1 h.2).choose else 0

theorem selected_spec {q m : S → ℝ} (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) :
    selected K q m ∈ K ∧
    (∀ v ∈ K, dualEnergy q m (selected K q m) ≤ dualEnergy q m v) ∧
    (∀ h ∈ K, h ⬝ᵥ (tilt q (selected K q m) - m) = 0) := by
  have hw : selected K q m ∈ K ∧
      ∀ v ∈ K, dualEnergy q m (selected K q m) ≤ dualEnergy q m v := by
    rw [selected, dite_eq_left ⟨hq,hm⟩]
    exact (dualMinimum K q m hq hm).choose_spec
  exact ⟨hw.1,hw.2,dualClass K q m _ hw.1 hw.2⟩

end
end SpatialMemory.Selection
