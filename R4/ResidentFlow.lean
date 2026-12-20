module

public import R4.FlowForce
public import R4.KineticsTime
public import R4.KineticsResident

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology
noncomputable section

/-- The resident integral equations keep both concentrations inside their
boxes, activate every interior site, and imply the unclipped local ODEs. -/
theorem resident_flow {A : ℝ} {b y c : Field} (hA : 0 < A) (ha : A ≤ 1)
    (hb : OnStrip b) (hy : OnStrip y) (hc : OnStrip c)
    (hbox : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ∈ Ioc (0:ℝ) 1)
    (hycum : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0:ℝ) 1,
      y t x = cum (fun s v => FY A v (b s v) (y s v) (c s v)) t x)
    (hccum : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0:ℝ) 1,
      c t x = A^2*x^3 + cum (fun s v => FC A v (b s v) (y s v) (c s v)) t x) :
    (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, y t x ∈ Icc (0:ℝ) 1 ∧ c t x ∈ Icc (0:ℝ) 1) ∧
    (∀ t > 0, ∀ x ∈ Ioc (0:ℝ) 1, 0 < y t x ∧ 0 < c t x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, y 0 x = 0 ∧ c 0 x = A^2*x^3) ∧
    ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun r => y r x) (2000*c t x*(b t x-y t x^2)) t ∧
      HasDerivAt (fun r => c r x) (A^2*x^4*(b t x^4-c t x)) t := by
  let q := fun s v => FY A v (b s v) (y s v) (c s v)
  let r := fun s v => FC A v (b s v) (y s v) (c s v)
  have hq : OnStrip q := by
    unfold OnStrip at hb hy hc ⊢
    unfold q FY clip Function.uncurry
    unfold Function.uncurry at hb hy hc
    fun_prop
  have hr : OnStrip r := by
    unfold OnStrip at hb hy hc ⊢
    unfold r FC clip Function.uncurry
    unfold Function.uncurry at hb hy hc
    fun_prop
  have init (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : y 0 x = 0 ∧ c 0 x = A^2*x^3 := by
    simp [hycum 0 le_rfl x hx,hccum 0 le_rfl x hx,cum]
  have dy (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => y s x) (q t x) t := by
    apply (cum_deriv hq ht hx).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact hycum s hs x hx
  have dc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => c s x) (r t x) t := by
    apply ((cum_deriv hr ht hx).const_add (A^2*x^3)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact hccum s hs x hx
  have bounds (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      y t x ∈ Icc (0:ℝ) 1 ∧ c t x ∈ Icc (0:ℝ) 1 :=
    resident_box (b := fun s => b s x) (T := t) hA ha hx
      ((time_slice hy hx).mono Icc_subset_Ici_self) ((time_slice hc hx).mono Icc_subset_Ici_self)
      (init x hx).1 (init x hx).2 (fun s hs => dy x hx s hs.1) (fun s hs => dc x hx s hs.1)
      t ⟨ht,le_rfl⟩
  refine ⟨bounds,?_,init,?_⟩
  · intro t ht x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    exact resident_pos (b := fun s => b s x) (T := t) hA ha hx'
      ((time_slice hy hx').mono Icc_subset_Ici_self) ((time_slice hc hx').mono Icc_subset_Ici_self)
      (init x hx').1 (init x hx').2 (fun s hs => dy x hx' s hs.1) (fun s hs => dc x hx' s hs.1)
      hx.1 (fun s hs => (hbox s hs.1.le x hx').1) t ⟨ht,le_rfl⟩
  · intro t ht x hx
    have hb' := hbox t ht.le x hx
    obtain ⟨hy',hc'⟩ := bounds t ht.le x hx
    have h₁ := dy x hx t ht
    have h₂ := dc x hx t ht
    have hid := clip_id (show b t x ∈ Icc (0:ℝ) 1 from ⟨hb'.1.le,hb'.2⟩)
    rw [show q t x = 2000*c t x*(b t x-y t x^2) by
      unfold q FY
      rw [hid,clip_id hy',clip_id hc']
      ring] at h₁
    rw [show r t x = A^2*x^4*(b t x^4-c t x) by
      unfold r FC
      rw [hid,clip_id hc']
      ring] at h₂
    exact ⟨h₁,h₂⟩

end
end SpatialMemory.R4
