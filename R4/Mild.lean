module
public import R4.Compare

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

variable {T : ℝ} {u v f g : Field}

theorem Mild.mono (h : Mild T u f) {S : ℝ} (hs : S ≤ T) : Mild S u f := by
  have H : slab S ⊆ slab T := fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans hs⟩,hz.2⟩
  refine ⟨h.1.mono H,h.2.1.mono H,?_⟩
  intro δ hd
  obtain ⟨w,k,hw,he⟩ := h.2.2 δ hd
  exact ⟨w,k,⟨hw.cont.mono H,hw.initial,fun t ht => hw.equation t ⟨ht.1,ht.2.trans hs⟩⟩,
    fun t ht => he t ⟨ht.1,ht.2.trans hs⟩⟩

theorem Mild.diff (hu : Mild T u f) (hv : Mild T v g) :
    Mild T (fun t x => u t x - v t x) (fun t x => f t x - g t x) := by
  refine ⟨hu.1.sub hv.1,hu.2.1.sub hv.2.1,?_⟩
  intro δ hd
  obtain ⟨w,k,hw,he⟩ := hu.2.2 _ (half_pos hd)
  obtain ⟨z,l,hz,ha⟩ := hv.2.2 _ (half_pos hd)
  refine ⟨_,_,hw.diff hz,?_⟩
  intro t ht x hx
  obtain ⟨b,c⟩ := he t ht x hx
  obtain ⟨d,e⟩ := ha t ht x hx
  rw [abs_le] at b c d e
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem zero_mild (T : ℝ) : Mild T (fun _ _ => 0) (fun _ _ => 0) := by
  have hc : Cont T (fun _ _ => 0) := continuousOn_const
  refine ⟨hc,hc,fun δ hd => ⟨fun _ _ => 0,fun _ _ => 0,⟨hc,fun _ _ => rfl,?_⟩,?_⟩⟩
  · intro t _
    exact ⟨fun _ => 0,fun _ => 0,rfl,rfl,fun x _ =>
      ⟨by simpa using (hasDerivAt_const t (0:ℝ)),hasDerivAt_const _ _,hasDerivAt_const _ _⟩⟩
  · simp [hd.le]

theorem Mild.initial (h : Mild T u f) (hT : 0 ≤ T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    u 0 x = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨w,k,hw,he⟩ := h.2.2 _ (half_pos hp)
  have ha := (he 0 ⟨le_rfl,hT⟩ x hx).1
  rw [hw.initial x hx,zero_sub,abs_neg] at ha
  linarith

/-- The upper comparison property passes to uniform graph limits.
The strict inequality is needed only where the solution meets or exceeds the test. -/
theorem Mild.below (hu : Mild T u f) (hv : Test T v g) (hg : Cont T g)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, 0 < v 0 x)
    (h : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (0:ℝ) 1, v t x ≤ u t x → f t x < g t x)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u t x < v t x := by
  by_contra! bad
  have hT := ht.1.trans ht.2
  let e (z : ℝ × ℝ) := min (u z.1 z.2 - v z.1 z.2) (f z.1 z.2 - g z.1 z.2)
  have he : ContinuousOn e (slab T) := (hu.1.sub hv.cont).inf (hu.2.1.sub hg)
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t,x),ht,hx⟩ he
  have hn : e (a,b) < 0 := by
    change min (u a b - v a b) (f a b - g a b) < 0
    rcases lt_or_ge (u a b) (v a b) with hl|hl
    · exact (min_le_left _ _).trans_lt (sub_neg.mpr hl)
    have ha' : 0 < a := by
      change a ∈ Icc (0:ℝ) T at ha
      apply lt_of_le_of_ne ha.1
      intro H
      subst a
      rw [hu.initial hT hb] at hl
      exact (hi b hb).not_ge hl
    exact (min_le_right _ _).trans_lt (sub_neg.mpr (h a ⟨ha',ha.2⟩ b hb hl))
  have c₀ : ContinuousOn (v 0) (Icc (0:ℝ) 1) :=
    hv.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨⟨le_rfl,hT⟩,hz⟩)
  obtain ⟨p,hp,hp'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) c₀
  let δ := min (-e (a,b) / 3) (v 0 p / 2)
  have hd : 0 < δ := lt_min (by linarith) (half_pos (hi p hp))
  obtain ⟨w,k,hw,hk⟩ := hu.2.2 δ hd
  obtain ⟨⟨s,y⟩,⟨hs,hy⟩,hm'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t,x),ht,hx⟩ (hw.cont.sub hv.cont)
  have H : w t x - v t x ≤ w s y - v s y := hm' (show (t,x) ∈ slab T from ⟨ht,hx⟩)
  have J := (abs_le.mp (hk t ht x hx).1).1
  have K := (abs_le.mp (hk s hs y hy).1).2
  have m : min (u s y - v s y) (f s y - g s y) ≤ e (a,b) :=
    hm (show (s,y) ∈ slab T from ⟨hs,hy⟩)
  have heq : e (a,b) ≤ -3*δ := by linarith [show δ ≤ -e (a,b)/3 from min_le_left _ _]
  change s ∈ Icc (0:ℝ) T at hs
  rcases hs.1.eq_or_lt with h0|h0
  · subst s
    rw [hw.initial y hy] at H
    have hi' : v 0 p ≤ v 0 y := hp' hy
    linarith [show δ ≤ v 0 p/2 from min_le_right _ _]
  have hkg := Test.at_max hw hv ⟨h0,hs.2⟩ hy
    (fun r hr z hz => hm' (show (r,z) ∈ slab T from ⟨⟨hr.1,hr.2.trans hs.2⟩,hz⟩))
  have hF := (abs_le.mp (hk s hs y hy).2).2
  rcases min_le_iff.mp m with h₁|h₁ <;> linarith

end
end SpatialMemory.R4
