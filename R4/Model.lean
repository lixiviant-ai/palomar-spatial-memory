module

public import SpatialMemory.Activation

@[expose] public section

namespace SpatialMemory.R4

open MeasureTheory Set
noncomputable section

/-- The reflecting interval, with endpoints negligible for sampling. -/
def vessel : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure vessel := by
  constructor
  simp [vessel, Real.volume_Icc]

/-- One preparation, with mobile B and immobile Y and C. -/
def fields (b y c : ℝ → ℝ → ℝ) (_ : Unit) (t x : ℝ) : Fin 3 → ℝ := ![b t x, y t x, c t x]

def active (_ : Unit) (_ : ℝ) : Set (Fin 3) := univ

def moving (_ : Unit) : Set (Fin 3) := {0}

private theorem interior_floor {a d z : ℝ} (ha : 0 < a) (had : a < d)
    (hz : 0 < z) (hz' : z ≤ 1) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1))
    (hp : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioc (0:ℝ) 1, 0 < f t x) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc a d, ∀ x ∈ Icc z 1, m ≤ f t x := by
  have hi : (Icc a d ×ˢ Icc z 1) ⊆ (Ici 0 ×ˢ Icc 0 1) := fun _ h =>
    ⟨ha.le.trans h.1.1,hz.le.trans h.2.1,h.2.2⟩
  obtain ⟨p,hs,hl⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Icc a d ×ˢ Icc z 1).Nonempty from
      ⟨(a,z),⟨le_rfl,had.le⟩,le_rfl,hz'⟩) (hf.mono hi)
  exact ⟨f p.1 p.2,hp p.1 (ha.trans_le hs.1.1) p.2 ⟨hz.trans_le hs.2.1,hs.2.2⟩,
    fun t ht x hx => hl (show (t,x) ∈ Icc a d ×ˢ Icc z 1 from ⟨ht,hx⟩)⟩

/-- Positivity away from the endpoint gives common finite-window thresholds.
Uniformly small late mobile profiles violate every proposed persistence floor. -/
theorem fails {b y c : ℝ → ℝ → ℝ}
    (hb : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Icc 0 1))
    (hy : ContinuousOn (Function.uncurry y) (Ici 0 ×ˢ Icc 0 1))
    (hc : ContinuousOn (Function.uncurry c) (Ici 0 ×ˢ Icc 0 1))
    (hp : ∀ t : ℝ, 0 < t → ∀ x ∈ Ioc (0:ℝ) 1, 0 < b t x ∧ 0 < y t x ∧ 0 < c t x)
    (hd : ∀ a η : ℝ, 0 < a → 0 < η → ∃ t ≥ a, ∀ x ∈ Icc (0:ℝ) 1, b t x ≤ η) :
    Act vessel active (fields b y c) ∧ ¬ Pers vessel moving (fields b y c) := by
  constructor
  · intro a d ha had ε he
    let z := min (ε/2) 1
    have hz : 0 < z := lt_min (half_pos he) one_pos
    have hz' : z ≤ 1 := min_le_right _ _
    obtain ⟨u,hu,hu'⟩ := interior_floor ha had hz hz' hb (fun t ht x hx => (hp t ht x hx).1)
    obtain ⟨v,hv,hv'⟩ := interior_floor ha had hz hz' hy (fun t ht x hx => (hp t ht x hx).2.1)
    obtain ⟨w,hw,hw'⟩ := interior_floor ha had hz hz' hc (fun t ht x hx => (hp t ht x hx).2.2)
    let m := min u (min v w)
    refine ⟨m,lt_min hu (lt_min hv hw),?_⟩
    intro f t ht
    let B := {x | ∃ i ∈ active f x, fields b y c f t x i < m}
    have hsub : B ∩ Icc 0 1 ⊆ Icc 0 z := by
      rintro x ⟨⟨i,_,hi⟩,hx⟩
      refine ⟨hx.1,?_⟩
      by_contra! h
      have hzx : x ∈ Icc z 1 := ⟨h.le,hx.2⟩
      apply hi.not_ge
      fin_cases i
      · exact (min_le_left _ _).trans (hu' t ht x hzx)
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hv' t ht x hzx))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hw' t ht x hzx))
    change vessel.real B < ε
    unfold vessel Measure.real
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact (measureReal_mono (μ := volume) hsub (by simp)).trans_lt (by
      rw [Real.volume_real_Icc_of_le hz.le,sub_zero]
      exact (min_le_left _ _).trans_lt (half_lt_self he))
  · rintro ⟨a,m,ha,hm,h⟩
    obtain ⟨t,ht,hb'⟩ := hd a (m/2) ha (half_pos hm)
    have hm' : m ≤ ∫ x, b t x ∂vessel := h () t ht 0 rfl
    have hc' : ContinuousOn (b t) (Icc 0 1) :=
      hb.comp (f := fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨ha.le.trans ht,hx⟩)
    have hi : Integrable (b t) vessel := hc'.integrableOn_compact isCompact_Icc
    have hh : (∫ x, b t x ∂vessel) ≤ ∫ _x, m/2 ∂vessel := by
      refine integral_mono_ae hi (integrable_const _) ?_
      exact (ae_restrict_mem measurableSet_Icc).mono hb'
    exact (half_lt_self hm).not_ge (hm'.trans (by simpa using hh))

end
end SpatialMemory.R4
