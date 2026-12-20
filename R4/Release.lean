module
public import R4.Clock
public import R4.Resident
public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4
open Set Real
noncomputable section

theorem release {A t x : ℝ} {b y c : Field} (hA : 0 < A) (hs : A ≤ 1/10^30)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    (box : ∀ r ∈ Icc 0 t, b r x ∈ Icc 0 (2*A/(clock A r)^3) ∧ 0 ≤ c r x ∧ 0 ≤ y r x)
    (init : c 0 x = A^2*x^3 ∧ y 0 x = 0) (cc : Cont t c) (cy : Cont t y)
    (dc : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => c r x) (-(A^2*x^4)*(c s x - b s x^4)) s)
    (dy : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => y r x) (2*1000*c s x*(b s x-y s x^2)) s) :
    ((clock A t*x)^4 ≤ 2 → x^3/9 ≤ c t x/A^2) ∧
      1000*(c t x/A^2)*y t x^2 + 4*A^2*x^4*(c t x/A^2) ≤ A/(10*(clock A t)^7) := by
  have H : 1 ≤ clock A t := clock_one ht
  have hi : StrictMonoOn (unclock A) (Ici 1) := by
    intro a ha d _ had
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (pow_lt_pow_left₀ had (le_trans zero_le_one ha) (by decide : 4 ≠ 0)) 1)
      (sq_pos_of_pos hA)
  have h1 : unclock A 1 = 0 := by simp [unclock]
  have h2 : unclock A (clock A t) = t := unclock_clock hA ht
  have hc : MapsTo (unclock A) (Icc 1 (clock A t)) (Icc 0 t) := by
    intro s h
    exact ⟨h1.symm.trans_le (hi.monotoneOn le_rfl h.1 h.1),
      (hi.monotoneOn h.1 H h.2).trans_eq h2⟩
  have ho : MapsTo (unclock A) (Ioo 1 (clock A t)) (Ioo 0 t) := by
    intro s h
    exact ⟨h1.symm.trans_lt (hi le_rfl h.1.le h.1), (hi h.1.le H h.2).trans_eq h2⟩
  have du (s : ℝ) : HasDerivAt (unclock A) (4*s^3/A^2) s := by
    convert ((((hasDerivAt_id' s).pow 4).sub_const 1).div_const (A^2)) using 1
    <;> first | rfl | ring
  have cont (v : Field) (hv : Cont t v) :
      ContinuousOn (fun s => v (unclock A s) x) (Icc 1 (clock A t)) :=
    hv.comp (f := fun s => (unclock A s,x)) (by unfold unclock; fun_prop)
      (fun _ h => ⟨hc h,hx⟩)
  have p := resident hA hs hx H (B := fun s => b (unclock A s) x)
    (z := fun s => c (unclock A s) x / A^2) (Y := fun s => y (unclock A s) x)
    (by
      intro s h
      obtain ⟨hb,hc',hy⟩ := box _ (hc h)
      rw [clock_unclock hA h.1] at hb
      exact ⟨hb,div_nonneg hc' (sq_nonneg _),hy⟩)
    (by
      simp only [h1,init.1,init.2,and_true]
      field_simp)
    ((cont c cc).div_const _) (cont y cy)
    (by
      intro s h
      convert ((dc _ (ho h)).comp s (du s)).div_const (A^2) using 1
      <;> first | rfl | (field_simp; ring))
    (by
      intro s h
      convert (dy _ (ho h)).comp s (du s) using 1
      <;> first | rfl | (field_simp; ring))
  simpa only [h2] using p

end
end SpatialMemory.R4
