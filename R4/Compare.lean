module
public import R4.Max
public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

variable {T : ℝ} {u v f g : Field}

/-- Upper comparison surface. The normal derivative may point outwards. -/
structure Test (T : ℝ) (u f : Field) : Prop where
  cont : Cont T u
  equation : ∀ t ∈ Ioc (0:ℝ) T, ∃ p q : ℝ → ℝ,
    p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => u s x) (q x + f t x) t ∧
    HasDerivAt (u t) (p x) x ∧ HasDerivAt p (q x) x

theorem Test.at_max (hu : Heat T u f) (hv : Test T v g)
    {t x : ℝ} (ht : t ∈ Ioc (0:ℝ) T) (hx : x ∈ Icc (0:ℝ) 1)
    (hm : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc (0:ℝ) 1, u s y - v s y ≤ u t x - v t x) :
    g t x ≤ f t x := by
  obtain ⟨p,q,l,r,h⟩ := hu.equation t ht
  obtain ⟨P,Q,L,R,H⟩ := hv.equation t ht
  have ht' := left_max ht.1 (fun s hs => hm s hs x hx) ((h x hx).1.sub (H x hx).1)
  have hx' := curvature (f := fun y => u t y - v t y) (g := fun y => p y - P y)
    hx (hm t ⟨ht.1.le,le_rfl⟩) (fun y hy => (h y hy).2.1.sub (H y hy).2.1)
    ((h x hx).2.2.sub (H x hx).2.2) (by linarith) (by linarith)
  linarith

theorem Heat.diff (hu : Heat T u f) (hv : Heat T v g) :
    Heat T (fun t x => u t x - v t x) (fun t x => f t x - g t x) := by
  refine ⟨hu.cont.sub hv.cont,fun x hx => by rw [hu.initial x hx,hv.initial x hx,sub_zero],?_⟩
  intro t ht
  obtain ⟨p,q,l,r,h⟩ := hu.equation t ht
  obtain ⟨P,Q,L,R,H⟩ := hv.equation t ht
  refine ⟨fun x => p x - P x,fun x => q x - Q x,by simp [l,L],by simp [r,R],?_⟩
  intro x hx
  refine ⟨?_,(h x hx).2.1.sub (H x hx).2.1,(h x hx).2.2.sub (H x hx).2.2⟩
  rw [show q x - Q x + (f t x - g t x) = (q x + f t x) - (Q x + g t x) by ring]
  exact (h x hx).1.sub (H x hx).1

theorem uniform_test {a d : ℝ → ℝ} (hc : ContinuousOn a (Icc 0 T))
    (h : ∀ t ∈ Ioc 0 T, HasDerivAt a (d t) t) :
    Test T (fun t _ => a t) (fun t _ => d t) := by
  refine ⟨hc.comp continuous_fst.continuousOn (fun _ hz => hz.1),?_⟩
  intro t ht
  refine ⟨fun _ => 0,fun _ => 0,le_rfl,le_rfl,fun x _ => ⟨?_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩⟩
  rw [zero_add]
  exact h t ht

theorem Heat.above (hu : Heat T u f) {a d : ℝ → ℝ} (hc : ContinuousOn a (Icc 0 T))
    (h : ∀ t ∈ Ioc 0 T, HasDerivAt a (d t) t) (h₀ : 0 ≤ a 0)
    (hf : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (0:ℝ) 1, f t x < d t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u t x ≤ a t := by
  by_contra! hh
  have H := uniform_test hc h
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t,x),ht,hx⟩ (hu.cont.sub H.cont)
  have hs' : 0 < s := by
    have z : u t x - a t ≤ u s y - a s := hm (show (t,x) ∈ slab T from ⟨ht,hx⟩)
    apply lt_of_le_of_ne hs.1
    intro e
    change 0 = s at e
    rw [← e,hu.initial y hy] at z
    linarith
  exact (hf s ⟨hs',hs.2⟩ y hy).not_ge (Test.at_max hu H ⟨hs',hs.2⟩ hy
    (fun r hr z hz => hm (show (r,z) ∈ slab T from ⟨⟨hr.1,hr.2.trans hs.2⟩,hz⟩)))

theorem Heat.stability (hu : Heat T u f) (hv : Heat T v g) {D : ℝ} (_hd : 0 ≤ D)
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |f t x - g t x| ≤ D)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |u t x - v t x| ≤ D*t := by
  have he (δ : ℝ) (hp : 0 < δ) : |u t x - v t x| ≤ (D+δ)*t := by
    have H (s) (_ : s ∈ Ioc (0:ℝ) T) : HasDerivAt (fun r => (D+δ)*r) (D+δ) s := by
      simpa using (hasDerivAt_id' s).const_mul (D+δ)
    rw [abs_sub_le_iff]
    constructor
    · exact (hu.diff hv).above (by fun_prop) H (by simp) (fun s hs y hy => by
        have hh := (abs_le.mp (h s ⟨hs.1.le,hs.2⟩ y hy)).2
        linarith) t ht x hx
    · exact (hv.diff hu).above (by fun_prop) H (by simp) (fun s hs y hy => by
        have hh := (abs_le.mp (h s ⟨hs.1.le,hs.2⟩ y hy)).1
        linarith) t ht x hx
  have hc : Continuous (fun δ => (D+δ)*t) := by fun_prop
  simpa using ge_of_tendsto ((hc.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono he)

end
end SpatialMemory.R4
