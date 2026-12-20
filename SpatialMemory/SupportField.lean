module

public import SpatialMemory.Strengthened
public import SpatialMemory.SelectionReaction

@[expose] public section

namespace SpatialMemory.Strength
open MeasureTheory Set Filter Topology
noncomputable section

open SpatialMemory.Selection

variable {V E : Type} [Fintype V] [Fintype E]

/-- If a monomial uses a member of the siphon, remove one factor at that
coordinate. An upper box of size at least one bounds all remaining powers. -/
lemma siphonMono (S : Finset V) (α : V → ℕ) {v : V → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hv : ∀ i, v i ∈ Icc 0 B)
    (hi : ∃ i ∈ S, 0 < α i) :
    mono v α ≤ (∏ j, B ^ α j)*(∑ j ∈ S, v j) := by
  classical
  obtain ⟨i,hi,ha⟩ := hi
  have hb := zero_lt_one.trans_le hB
  have h0 (j) := (hv j).1
  have h1 : v i^α i ≤ B^α i * (∑ j ∈ S, v j) := by
    calc
      _ = v i^(α i-1)*v i := by rw [← pow_succ,Nat.sub_add_cancel ha]
      _ ≤ B^(α i-1)*v i := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h0 i) (hv i).2 _) (h0 i)
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hB (Nat.sub_le _ _))
        (Finset.single_le_sum (fun j _ => h0 j) hi) (h0 i) (by positivity)
  unfold mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => B ^ α j) (Finset.mem_univ i),
    mul_right_comm (B ^ α i)]
  exact mul_le_mul h1 (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (h0 j) _)
    (fun j _ => pow_le_pow_left₀ (h0 j) (hv j).2 _))
    (Finset.prod_nonneg (fun j _ => pow_nonneg (h0 j) _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => h0 j)))

/-- Local memory for an arbitrary finite network, at any site where the
immobile equations hold. Zero-rate edges may be omitted from the siphon test. -/
theorem siphonSupport (S : Finset V) (α β : E → V → ℕ) (k : E → ℝ)
    (v : ℝ → V → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (siphon : ∀ e, k e ≠ 0 → (∃ i ∈ S, 0 < β e i) → ∃ i ∈ S, 0 < α e i)
    (box : ∀ t > 0, ∀ i, v t i ∈ Icc 0 B)
    (cont : ∀ i ∈ S, ContinuousOn (fun t => v t i) (Ici 0))
    (ode : ∀ t > 0, ∀ i ∈ S, HasDerivAt (fun r => v r i) (reaction α β k (v t) i) t)
    (t : ℝ) (ht : 0 ≤ t) :
    0 < ∑ i ∈ S, v t i ↔ 0 < ∑ i ∈ S, v 0 i := by
  let C := fun (i : V) (e : E) => |k e| * (∏ j, B^α e j)*|(β e i : ℝ)-α e i|
  refine supportIff (u := fun r => ∑ i ∈ S, v r i) (K := ∑ i ∈ S, ∑ e, C i e)
    (continuousOn_finsetSum S cont) ?_ t ht
  intro r hr
  refine ⟨∑ i ∈ S, reaction α β k (v r) i,?_,?_⟩
  · exact HasDerivAt.fun_sum (fun i hi => ode r hr i hi)
  rw [neg_mul,← abs_le,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  unfold reaction
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e _
  have hb := zero_lt_one.trans_le hB
  have hs := Finset.sum_nonneg (s := S) (fun j _ => (box r hr j).1)
  have hc : 0 ≤ C i e := by unfold C; positivity
  by_cases he : k e = 0
  · simp only [he,zero_mul,abs_zero]
    exact mul_nonneg hc hs
  by_cases h : (β e i : ℝ) = α e i
  · rw [h,sub_self,mul_zero,abs_zero]
    exact mul_nonneg hc hs
  have use : ∃ j ∈ S, 0 < α e j := by
    by_cases hi' : 0 < α e i
    · exact ⟨i,hi,hi'⟩
    have hn : β e i ≠ α e i := fun h' => h (by rw [h'])
    exact siphon e he ⟨i,hi,by omega⟩
  have hm : 0 ≤ mono (v r) (α e) :=
    Finset.prod_nonneg fun j _ => pow_nonneg (box r hr j).1 _
  rw [abs_mul,abs_mul,abs_of_nonneg hm]
  unfold C
  rw [mul_right_comm (|k e| * ∏ j, B^α e j),mul_assoc |k e| (∏ j, B^α e j)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (siphonMono S (α e) hB (box r hr) use) (abs_nonneg _))
    (abs_nonneg _)

/-- In the segregated preparation the scarce resident z is b or c,
depending on the half of the vessel. The heat comparison accepts any
continuous spatial majorant of the source. -/
theorem encounterDelay {Ω : Type} (a b c z : ℝ → Ω → ℝ)
    (A Z : ℝ → ℝ) (ξ : ℝ)
    (box : ∀ t ≥ 0, ∀ x, a t x ∈ Icc 0 1 ∧ b t x ∈ Icc 0 1 ∧ c t x ∈ Icc 0 1)
    (pick : ∀ t ≥ 0, ∀ x, z t x = b t x ∨ z t x = c t x)
    (init : ∀ x, z 0 x = ξ)
    (cont : ∀ x, ContinuousOn (fun t => z t x) (Ici 0))
    (ode : ∀ t > 0, ∀ x, HasDerivAt (fun s => z s x) (a t x*(1-z t x)) t)
    (major : ∀ t ≥ 0, ∀ x, a t x ≤ A t ∧ z t x ≤ Z t)
    (least : ∀ t ≥ 0, ∀ M : ℝ, (∀ x, z t x ≤ M) → Z t ≤ M)
    (ca : Continuous A) (cz : Continuous Z)
    (heat : ∀ F : ℝ → ℝ, Continuous F →
      (∀ t ≥ 0, ∀ x, b t x*c t x*(1-a t x) ≤ F t) →
      ∀ t ≥ 0, A t ≤ ∫ s in (0:ℝ)..t, F s)
    (t : ℝ) (ht : 0 ≤ t) : A t + Z t ≤ ξ*Real.exp t := by
  have cmp := heat Z cz (fun r hr x => by
    obtain ⟨ha,hb,hc⟩ := box r hr x
    refine le_trans ?_ (major r hr x).2
    refine (mul_le_of_le_one_right (mul_nonneg hb.1 hc.1) (sub_le_self _ ha.1)).trans ?_
    rcases pick r hr x with h|h
    · rw [h]; exact mul_le_of_le_one_right hb.1 hc.2
    rw [h]; exact mul_le_of_le_one_left hc.1 hb.2)
  let I := fun r : ℝ => ∫ s in (0:ℝ)..r, A s
  let J := fun r : ℝ => ∫ s in (0:ℝ)..r, Z s
  have di (r : ℝ) : HasDerivAt I (A r) r :=
    intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable _ _)
      ca.stronglyMeasurable.stronglyMeasurableAtFilter ca.continuousAt
  have dj (r : ℝ) : HasDerivAt J (Z r) r :=
    intervalIntegral.integral_hasDerivAt_right (cz.intervalIntegrable _ _)
      cz.stronglyMeasurable.stronglyMeasurableAtFilter cz.continuousAt
  have ci : Continuous I := continuous_iff_continuousAt.mpr fun r => (di r).continuousAt
  have cj : Continuous J := continuous_iff_continuousAt.mpr fun r => (dj r).continuousAt
  have bound (r : ℝ) (hr : 0 ≤ r) : Z r ≤ ξ+I r := by
    apply least r hr
    intro x
    have h : AntitoneOn (fun s => z s x-I s) (Ici (0:ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) ((cont x).sub ci.continuousOn)
      · rw [interior_Ici]
        exact fun s hs => ((ode s hs x).sub (di s)).differentiableAt.differentiableWithinAt
      rw [interior_Ici]
      intro s hs
      rw [((ode s hs x).sub (di s)).deriv]
      have h0 : 0 ≤ z s x := by
        obtain ⟨_,b0,c0⟩ := box s (le_of_lt hs) x
        rcases pick s (le_of_lt hs) x with e|e
        · rw [e]; exact b0.1
        rw [e]; exact c0.1
      exact sub_nonpos.mpr ((mul_le_of_le_one_right (box s (le_of_lt hs) x).1.1
        (sub_le_self _ h0)).trans (major s (le_of_lt hs) x).1)
    have q := h (show (0:ℝ) ∈ Ici 0 from le_rfl) hr hr
    have i0 : I 0 = 0 := by simp [I]
    linarith only [q,i0,init x]
  let W := fun r => ξ+I r+J r
  have dw (r : ℝ) : HasDerivAt W (A r+Z r) r := ((di r).const_add ξ).add (dj r)
  have cw : Continuous W := by unfold W; fun_prop
  have up (r : ℝ) (hr : 0 ≤ r) : A r+Z r ≤ W r := by
    rw [add_comm]
    exact add_le_add (bound r hr) (cmp r hr)
  have h : AntitoneOn (fun r => Real.exp (-r)*W r) (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop)
    · rw [interior_Ici]
      exact fun r _ => (((hasDerivAt_id' r).neg.exp).mul (dw r)).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro r hr
    refine le_trans (((hasDerivAt_id' r).neg.exp).mul (dw r)).deriv.le ?_
    change Real.exp (-r)*(-1)*W r + Real.exp (-r)*(A r+Z r) ≤ 0
    linarith only [mul_le_mul_of_nonneg_left (up r (le_of_lt hr)) (Real.exp_pos (-r)).le]
  have h' := h (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  have w0 : W 0 = ξ := by simp [W,I,J]
  change Real.exp (-t)*W t ≤ Real.exp (-0)*W 0 at h'
  rw [w0,neg_zero,Real.exp_zero,one_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h'
  exact (up t ht).trans (h'.trans_eq (mul_comm _ _))

end
end SpatialMemory.Strength