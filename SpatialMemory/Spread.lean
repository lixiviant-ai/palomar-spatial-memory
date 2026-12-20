module

public import SpatialMemory.Bins

@[expose] public section
namespace SpatialMemory
open MeasureTheory Set
noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A local supply may be a seed, a previously obtained lower bound, or
one reaction with all its inputs bounded below. -/
def Feeds (src dst : E → Set S) (b : Bin S E) (i : S) (floor : S → Prop) : Prop :=
  floor i ∨ i ∈ b.seeded ∨ ∃ e ∈ b.enabled, i ∈ dst e ∧ ∀ j ∈ src e, floor j

def Floor (v : ℝ → Ω → S → ℝ) (X : Set Ω) (i : S) (a b d : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ X, d ≤ v t x i

/-- A single production or diffusion step, uniform over retained categories.
The input bound is needed only within one category. -/
def LocalStep (μ : Measure Ω) (src dst : E → Set S) (M : F → Set S)
    (u : F → ℝ → Ω → S → ℝ) (tag : F → Ω → Bin S E) (bad : F → Set Ω) (η : ℝ) : Prop :=
  ∀ a b d : ℝ, 0 < a → a < b → 0 < d → ∃ r : ℝ, 0 < r ∧
    ∀ f C, C ∈ large μ (tag f) (bad f) η → ∀ i,
    Feeds src dst C i (fun j => Floor (u f) (sites (tag f) (bad f) C) j (a/2) b d) →
    Floor (u f) {x | x ∈ sites (tag f) (bad f) C ∨ i ∈ M f} i a b r

variable {src dst : E → Set S} {M : F → Set S} {u : F → ℝ → Ω → S → ℝ}
  {tag : F → Ω → Bin S E} {bad : F → Set Ω} {η : ℝ}

omit [IsProbabilityMeasure μ] in
theorem LocalStep.iteration (hs : LocalStep μ src dst M u tag bad η)
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f C, C ∈ large μ (tag f) (bad f) η → ∀ i,
      (C,i) ∈ (advance src dst id (large μ (tag f) (bad f) η) (M f))^[n] ∅ →
      Floor (u f) (sites (tag f) (bad f) C) i a b δ := by
  induction n generalizing a with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ h => False.elim h⟩
  | succ n ih =>
    obtain ⟨d,hd,hprev⟩ := ih (a/2) (half_pos ha) (by linarith)
    obtain ⟨r,hr,hnext⟩ := hs a b d ha hb hd
    refine ⟨r,hr,?_⟩
    intro f C hC i hi
    let W := large μ (tag f) (bad f) η
    let R := (advance src dst id W (M f))^[n] ∅
    have move (D : Bin S E) (hD : D ∈ W) (h : (D,i) ∈ R ∨ Supply src dst id R D i) :
        Floor (u f) {x | x ∈ sites (tag f) (bad f) D ∨ i ∈ M f} i a b r := by
      apply hnext f D hD i
      rcases h with old | seed | ⟨e,he,hi',hh⟩
      · exact Or.inl (hprev f D hD i old)
      · exact Or.inr (Or.inl seed)
      · exact Or.inr (Or.inr ⟨e,he,hi',fun j hj => hprev f D hD j (hh j hj)⟩)
    rw [Function.iterate_succ_apply'] at hi
    intro t ht x hx
    rcases hi with old | ⟨_,localSupply | ⟨mobile,D,hD,h⟩⟩
    · exact move C hC (Or.inl old) t ht x (Or.inl hx)
    · exact move C hC (Or.inr localSupply) t ht x (Or.inl hx)
    · exact move D hD h t ht x (Or.inr mobile)

/-- Category compression of activation. A rare category can be discarded
only after paying for all categories and keeping a witness for each
nonempty mobile part. -/
theorem LocalStep.compress [Finite E] [Finite S]
    (hs : LocalStep μ src dst M u tag bad η) (he : 0 < η) {ε : ℝ}
    (cost : ∀ f, μ.real (bad f) + Nat.card (Bin S E)*η < ε)
    (hm : ∀ f x, M f ⊆ (tag f x).active)
    (hedge : ∀ f x, ∀ e ∈ (tag f x).enabled, src e ⊆ (tag f x).active)
    (sm : ∀ f, ∀ J ⊆ M f, J.Nonempty →
      μ.real (bad f) + Nat.card (Bin S E)*η <
        μ.real {x | Hit src dst (M f) J (tag f x)})
    (si : ∀ f x, x ∉ bad f → Hit src dst (M f) ∅ (tag f x))
    (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f t, t ∈ Icc a b →
      μ.real {x | ∃ i ∈ (tag f x).active, u f t x i < δ} < ε := by
  obtain ⟨δ,hd,hfloor⟩ := hs.iteration (Nat.card (Bin S E × S)) a b ha hb
  refine ⟨δ,hd,?_⟩
  intro f t ht
  let W := large μ (tag f) (bad f) η
  have rep (C : Bin S E) (hC : C ∈ W) : ∃ x, tag f x = C ∧ x ∉ bad f := by
    by_contra h
    have hz : sites (tag f) (bad f) C = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hn : η ≤ μ.real (sites (tag f) (bad f) C) := hC
    rw [hz,measureReal_empty] at hn
    exact he.not_ge hn
  have fill := closure_fills src dst id W (M f)
    (fun C hC => by obtain ⟨x,rfl,_⟩ := rep C hC; exact hm f x)
    (fun C hC => by obtain ⟨x,rfl,_⟩ := rep C hC; exact hedge f x)
    (fun J hj hn => retained_witness _ _ he (Hit src dst (M f) J) (sm f J hj hn))
    (fun C hC => by obtain ⟨x,rfl,hx⟩ := rep C hC; exact si f x hx)
  refine lt_of_le_of_lt (measureReal_mono ?_) ((discard (tag f) (bad f) he).trans_lt (cost f))
  rintro x ⟨i,hi,hlt⟩
  by_cases hx : x ∈ bad f
  · exact Or.inl hx
  · exact Or.inr fun hC => hlt.not_ge
      (hfloor f _ hC i (fill _ hC i hi) t ht x ⟨rfl,hx⟩)

end
end SpatialMemory
