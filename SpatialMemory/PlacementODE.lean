module

public import SpatialMemory.PlacementSegment

@[expose] public section
namespace SpatialMemory.Placement
open Real Set Finset
noncomputable section

variable {N : ℕ} {β h t : ℝ}

/-- Positive piecewise Neumann eigenmode. Consecutive segments share their
logarithmic derivative. Their independent positive normalizations can therefore
be chosen to match both value and derivative at each interface. -/
def Layout.PositiveMode (L : Layout N h) (β t : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, b 0 = 0 ∧
    (∀ i < N, Segment (-t) (L.gap i) (b i) (a i) ∧
      Segment (β-t) (L.length i) (a i) (b (i+1))) ∧
    Segment (-t) L.tail (b N) 0

theorem Layout.Mode.positive {L : Layout N h} (hm : L.Mode β t) :
    L.PositiveMode β t := by
  obtain ⟨ht,w,hw,he⟩ := hm
  let s := √t
  let p := √(β-t)
  have hs := sqrt_pos.mpr ht.1
  have hq : -t = -(s^2) := by rw [show s^2 = t from sq_sqrt ht.1.le]
  have hp : β-t = p^2 := (sq_sqrt (sub_nonneg.mpr ht.2.le)).symm
  refine ⟨fun i => rho p (w.a i), fun i => rho p (w.b i),by simp [w.init,rho],?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := hw i hi
    rw [hq,hp]
    refine ⟨gap_segment hs (L.nonneg i hi).2 ?_,?_⟩
    · rw [angle_rho,angle_rho]; exact h2
    · have h3 := patch_segment (L.nonneg i hi).1 p (w.a i)
      rwa [show w.a i+L.length i = w.b (i+1) by linarith] at h3
  · rw [hq]
    apply gap_segment hs L.right
    rw [angle_rho,show angle (√t) 0 = 0 by simp [angle],sub_zero]
    exact he

theorem Layout.PositiveMode.compare {L : Layout N h} {γ u : ℝ}
    (h1 : L.PositiveMode β t) (h2 : L.PositiveMode γ u) (hg : -t ≤ -u)
    (hp : β-t ≤ γ-u) : (-t < -u → 1-h = 0) ∧ (β-t < γ-u → h = 0) := by
  obtain ⟨a,b,h0,hp1,ht1⟩ := h1
  obtain ⟨c,d,hd,hp2,ht2⟩ := h2
  have hf (i) (hi : i ≤ N) : b i ≤ d i := by
    induction i with
    | zero => rw [h0,hd]
    | succ j ih =>
      exact ((hp1 j hi).2.compare (hp2 j hi).2 hp).1
        (((hp1 j hi).1.compare (hp2 j hi).1 hg).1 (ih (by omega)))
  have hb (i) (hi : i ≤ N) : d i ≤ b i := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_of_not_gt (fun e => lt_irrefl _ ((ht1.compare ht2 hg).2.1 e))
    | of_succ j hj ih =>
      apply le_of_not_gt
      intro e
      have h := ((hp1 j hj).1.compare (hp2 j hj).1 hg).2.1 e
      exact ih.not_gt (((hp1 j hj).2.compare (hp2 j hj).2 hp).2.1 h)
  constructor
  · intro e
    rw [← L.gaps, sum_eq_zero, zero_add]
    · exact le_antisymm (le_of_not_gt fun hl =>
        lt_irrefl _ ((ht1.compare ht2 hg).2.2 (hf N le_rfl) e hl)) L.right
    · intro i hi
      have hi' := mem_range.mp hi
      apply le_antisymm _ (L.nonneg i hi').2
      apply le_of_not_gt
      intro hl
      have h := ((hp1 i hi').1.compare (hp2 i hi').1 hg).2.2 (hf i hi'.le) e hl
      exact (hb (i+1) hi').not_gt (((hp1 i hi').2.compare (hp2 i hi').2 hp).2.1 h)
  · intro e
    rw [← L.patches]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    apply le_antisymm _ (L.nonneg i hi').1
    apply le_of_not_gt
    intro hl
    have h := ((hp1 i hi').1.compare (hp2 i hi').1 hg).1 (hf i hi'.le)
    exact (hb (i+1) hi').not_gt (((hp1 i hi').2.compare (hp2 i hi').2 hp).2.2 h e hl)

theorem Layout.flat (L : Layout N h) : L.PositiveMode 0 0 := by
  refine ⟨fun _ => 0,fun _ => 0,rfl,?_,?_⟩
  · intro i hi
    exact ⟨by simpa using exp_segment (L.nonneg i hi).2 0,
      by simpa using exp_segment (L.nonneg i hi).1 0⟩
  · simpa using exp_segment L.right 0

theorem Layout.PositiveMode.interval {L : Layout N h} (hm : L.PositiveMode β t)
    (hb : 0 < β) (hh : 0 < h) (hu : h < 1) : t ∈ Ioo 0 β := by
  constructor
  · by_contra! e
    exact hh.ne' ((L.flat.compare hm (by linarith) (by linarith)).2 (by linarith))
  · by_contra! e
    exact (sub_pos.mpr hu).ne' ((hm.compare L.flat (by linarith) (by linarith)).1 (by linarith))

theorem Layout.PositiveMode.unique {L : Layout N h} {u : ℝ} (hm : L.PositiveMode β t)
    (hu : L.PositiveMode β u) (hh : 0 < h) : t = u := by
  rcases lt_trichotomy t u with hlt | he | hgt
  · exact (hh.ne' ((hu.compare hm (by linarith) (by linarith)).2 (by linarith))).elim
  · exact he
  · exact (hh.ne' ((hm.compare hu (by linarith) (by linarith)).2 (by linarith))).elim

theorem Layout.PositiveMode.transfer {L : Layout N h} (hm : L.PositiveMode β t)
    (hb : 0 < β) (hh : 0 < h) (hu : h < 1) : L.Mode β t := by
  have ht := hm.interval hb hh hu
  obtain ⟨a,b,h0,hw,he⟩ := hm
  let p := √(β-t)
  let s := √t
  have hs : 0 < s := sqrt_pos.mpr ht.1
  have hp : 0 < p := sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hq : -t = -(s^2) := by rw [show s^2 = t from sq_sqrt ht.1.le]
  have hp' : β-t = p^2 := (sq_sqrt (sub_nonneg.mpr ht.2.le)).symm
  have hg (i) (hi : i < N) : angle s (b i) - angle s (a i) = s * L.gap i :=
    gap_law hs (hq ▸ (hw i hi).1)
  have hg' (i) (hi : i < N) : a i ≤ b i :=
    (angle_mono hs).le_iff_le.mp (sub_nonneg.mp ((hg i hi).symm ▸
      mul_nonneg hs.le (L.nonneg i hi).2))
  have htail := gap_law hs (show Segment (-(s^2)) L.tail (b N) 0 by rwa [← hq])
  rw [show angle s 0 = 0 by simp [angle],sub_zero] at htail
  have hn : 0 ≤ b N := by
    apply (angle_mono hs).le_iff_le.mp
    rw [htail,show angle s 0 = 0 by simp [angle]]
    exact mul_nonneg hs.le L.right
  have hpatch (i) (hi : i < N) : Segment (p^2) (L.length i) (a i) (b (i+1)) := by
    rw [← hp']; exact (hw i hi).2
  have hup (i) (hi : i ≤ N) : b i < p := by
    induction i with
    | zero => rwa [h0]
    | succ j ih =>
      exact ((hpatch j hi).compare (exp_segment (L.nonneg j hi).1 p) le_rfl).2.1
        ((hg' j hi).trans_lt (ih (by omega)))
  have hstep (i) (hi : i < N) (hbi : -p < b (i+1)) : -p < a i := by
    have hneg := exp_segment (L.nonneg i hi).1 (-p)
    rw [neg_sq] at hneg
    exact lt_of_not_ge fun e => hbi.not_ge (((hpatch i hi).compare hneg le_rfl).1 e)
  have hlo (i) (hi : i ≤ N) : -p < b i := by
    induction hi using Nat.decreasingInduction with
    | self => linarith
    | of_succ j hj ih => exact (hstep j hj ih).trans_le (hg' j hj)
  have ha (i) (hi : i < N) := hstep i hi (hlo (i+1) hi)
  have hA (i) (hi : i < N) := rho_coord hp (ha i hi) ((hg' i hi).trans_lt (hup i hi.le))
  have hB (i) (hi : i ≤ N) := rho_coord hp (hlo i hi) (hup i hi)
  have hlen (i) (hi : i < N) := patch_law hp (ha i hi)
    ((hg' i hi).trans_lt (hup i hi.le)) (hpatch i hi)
  let w : Walk N := {
    a := fun i => coord p (a i)
    b := fun i => coord p (b i)
    init := by simp [h0,coord]
    patch := fun i hi => sub_nonneg.mp ((hlen i hi).symm ▸ (L.nonneg i hi).1)
    gap := by
      intro i hi
      apply (rho_strict hp).le_iff_le.mp
      rw [hA i hi,hB i hi.le]
      exact hg' i hi
    terminal := by
      apply (rho_strict hp).le_iff_le.mp
      rw [hB N le_rfl,show rho p 0 = 0 by simp [rho]]
      exact hn }
  refine ⟨ht,w,?_,?_⟩
  · intro i hi
    refine ⟨hlen i hi,?_⟩
    change phase p s (coord p (b i)) - phase p s (coord p (a i)) = _
    rw [← angle_rho,← angle_rho,hA i hi,hB i hi.le]
    exact hg i hi
  · change phase p s (coord p (b N)) = _
    rw [← angle_rho,hB N le_rfl]
    exact htail

theorem neumann_array (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1) :
    ∃ lo hi : ℝ, (lo ∈ Ioo 0 β ∧ residual β h 1 lo = 0) ∧
      (hi ∈ Ioo 0 β ∧ residual β h (2*N) hi = 0) ∧
      (∃ L : Layout N h, L.EndPatch ∧ L.PositiveMode β lo) ∧
      (∃ L : Layout N h, L.Centered ∧ L.PositiveMode β hi) ∧
      (∀ L : Layout N h, L.PositiveMode β hi ↔ L.Centered) ∧
      (∀ L : Layout N h, ∀ t, L.PositiveMode β t → lo ≤ t ∧ t ≤ hi) := by
  obtain ⟨a,b,h1,h2,⟨L,hL,ha⟩,⟨K,hK,hb'⟩,hc,hd⟩ := optimal_array hn hb hh hu
  exact ⟨a,b,h1,h2,⟨L,hL,ha.positive⟩,⟨K,hK,hb'.positive⟩,
    fun P => ⟨fun e => (hc P).mp (e.transfer hb hh hu),fun e => ((hc P).mpr e).positive⟩,
    fun P t e => hd P t (e.transfer hb hh hu)⟩

theorem neumann_design (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    (ht : 0 < t) :
    (∃ L : Layout N h, ∃ x, L.PositiveMode β x ∧ t ≤ x) ↔
      residual β h (2*N) t ≤ 0 := by
  rw [← inverse_design hn hb hh hu ht]
  exact ⟨fun ⟨L,x,hm,e⟩ => ⟨L,x,hm.transfer hb hh hu,e⟩,
    fun ⟨L,x,hm,e⟩ => ⟨L,x,hm.positive,e⟩⟩

end
end SpatialMemory.Placement

