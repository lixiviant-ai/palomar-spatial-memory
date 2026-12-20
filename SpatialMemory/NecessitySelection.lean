module

public import SpatialMemory.Gain

@[expose] public section

namespace SpatialMemory.Necessity

open MeasureTheory Set

noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S]
    {src dst : E → Set S} {A : F → Ω → Set S} {D : F → Ω → Set E}
    {u : F → ℝ → Ω → S → ℝ} {M : F → Set S}

/-- The initial site data are measurable, including the finite siphon tests. -/
structure SiteData (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) : Prop where
  init : ∀ f i, Measurable (fun x => u f 0 x i)
  siphons : ∀ f Z, MeasurableSet {x | Siphon src dst (tagAt A D u 0 f x) Z}
  nonneg : ∀ f x i, 0 ≤ u f 0 x i

private theorem inventory_measurable (h : SiteData src dst A D u) (f : F) (Z : Set S) :
    Measurable (fun x => stock (u f 0 x) Z) := by
  classical
  unfold stock
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : i ∈ Z
  · simp only [indicator_of_mem hi]; exact h.init f i
  · simp only [indicator_of_notMem hi]; exact measurable_const

omit [MeasurableSpace Ω] in
theorem attained (f : F) (J : Set S) (x : Ω) :
    supplyAt src dst A D u M f J x = 1 ∨
      ∃ Z, Siphon src dst (tagAt A D u 0 f x) Z ∧ Z ∩ M f = J ∧
        supplyAt src dst A D u M f J x = stock (u f 0 x) Z := by
  let B := {r | ∃ Z, Siphon src dst (tagAt A D u 0 f x) Z ∧ Z ∩ M f = J ∧
    r = stock (u f 0 x) Z}
  have hf : B.Finite := by
    apply (finite_range (stock (u f 0 x))).subset
    rintro y ⟨Z,_,_,rfl⟩
    exact mem_range_self _
  exact (hf.insert 1).isCompact.sInf_mem (insert_nonempty _ _)

theorem sigma_bounds (h : SiteData src dst A D u) (f : F) (J : Set S) (x : Ω) :
    supplyAt src dst A D u M f J x ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, (sigma_le (h.nonneg f x)).1⟩
  rcases attained (src := src) (dst := dst) (A := A) (D := D) (u := u) (M := M) f J x
    with he|⟨Z,_,_,he⟩
  · rw [he]; norm_num
  rw [he]
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun j _ => h.nonneg f x j) _

theorem supply_measurable (h : SiteData src dst A D u) (f : F) (J : Set S) :
    Measurable (supplyAt src dst A D u M f J) := by
  classical
  apply measurable_of_Iio
  intro b
  let Q := fun Z : Set S => {x | Siphon src dst (tagAt A D u 0 f x) Z} ∩
    {x | stock (u f 0 x) Z < b} ∩ { _x : Ω | Z ∩ M f = J }
  have hm (Z : Set S) : MeasurableSet (Q Z) := by
    refine ((h.siphons f Z).inter
      (measurableSet_lt (inventory_measurable h f Z) measurable_const)).inter ?_
    by_cases hZ : Z ∩ M f = J <;> simp [hZ]
  by_cases hb : 1 < b
  · have he : (supplyAt src dst A D u M f J) ⁻¹' Iio b = univ :=
      eq_univ_of_forall fun x => lt_of_le_of_lt (sigma_bounds h f J x (M := M)).2 hb
    rw [he]; exact MeasurableSet.univ
  have he : (supplyAt src dst A D u M f J) ⁻¹' Iio b = ⋃ Z, Q Z := by
    ext x
    constructor
    · intro hx
      change supplyAt src dst A D u M f J x < b at hx
      rcases attained (src := src) (dst := dst) (A := A) (D := D) (u := u) (M := M) f J x
        with he|⟨Z,hZ,hj,he⟩
      · exact (hb (he ▸ hx)).elim
      rw [he] at hx
      exact mem_iUnion.mpr ⟨Z,⟨hZ,hx⟩,hj⟩
    · intro hx
      obtain ⟨Z,⟨hZ,hl⟩,hj⟩ := mem_iUnion.mp hx
      exact lt_of_le_of_lt ((sigma_le (h.nonneg f x)).2 Z hZ hj) hl
  rw [he]
  exact MeasurableSet.iUnion hm

/-- A measurable minimizing local siphon chosen separately at each site.
If the capped supply equals one, use the mobile subset itself. -/
theorem select (h : SiteData src dst A D u) (f : F) (J : Set S) :
    ∃ Z : Ω → Set S, (∀ I, MeasurableSet {x | Z x = I}) ∧
      ∀ x, (Z x = J ∧ supplyAt src dst A D u M f J x = 1) ∨
      (Siphon src dst (tagAt A D u 0 f x) (Z x) ∧ Z x ∩ M f = J ∧
        supplyAt src dst A D u M f J x = stock (u f 0 x) (Z x)) := by
  classical
  let v := supplyAt src dst A D u M f J
  let P := fun x => {I | Siphon src dst (tagAt A D u 0 f x) I ∧ I ∩ M f = J ∧
    v x = stock (u f 0 x) I}
  have hm (I : Set S) : MeasurableSet {x | I ∈ P x} := by
    by_cases hi : I ∩ M f = J
    · change MeasurableSet {x | Siphon src dst (tagAt A D u 0 f x) I ∧ I ∩ M f = J ∧
          v x = stock (u f 0 x) I}
      simp only [hi,true_and,ofPred_and]
      exact (h.siphons f I).inter (measurableSet_eq_fun (supply_measurable (M := M) h f J)
        (inventory_measurable h f I))
    · simp [P,hi]
  have hf (W : Set (Set S)) : MeasurableSet {x | P x = W} := by
    have he : {x | P x = W} = ⋂ I, {x | I ∈ P x ↔ I ∈ W} := by
      ext x; simp only [mem_ofPred,mem_iInter]; exact Set.ext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro I
    by_cases hi : I ∈ W
    · simpa only [hi,iff_true] using hm I
    · simp only [hi,iff_false]; exact (hm I).compl
  let choose := fun W : Set (Set S) => if hW : W.Nonempty then hW.choose else J
  refine ⟨fun x => choose (P x),?_,?_⟩
  · intro I
    have he : {x | choose (P x) = I} =
        ⋃ W : {W : Set (Set S) // choose W = I}, {x | P x = W.val} := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨⟨P x,hx⟩,rfl⟩, fun hx => by
        obtain ⟨W,hw⟩ := mem_iUnion.mp hx
        change P x = W.val at hw
        exact (congrArg choose hw).trans W.property⟩
    rw [he]
    exact MeasurableSet.iUnion (fun W => hf W.val)
  intro x
  by_cases hx : (P x).Nonempty
  · right
    change choose (P x) ∈ P x
    simpa [choose,hx] using hx.choose_spec
  · left
    refine ⟨by simp [choose,hx],?_⟩
    exact (attained f J x).resolve_right (fun ⟨I,hI⟩ => hx ⟨I,hI⟩)

end
end SpatialMemory.Necessity

