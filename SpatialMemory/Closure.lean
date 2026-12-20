module

public import Mathlib.Data.Set.Card

@[expose] public section
namespace SpatialMemory
open Set
noncomputable section
variable {S B E : Type*}

/-- A site category records its active species, enabled reactions and
initial concentrations exceeding the working threshold. -/
structure Bin (S E : Type*) where
  active : Set S
  enabled : Set E
  seeded : Set S

instance [Finite S] [Finite E] : Finite (Bin S E) :=
  Finite.of_injective (fun b => (b.active,b.enabled,b.seeded)) (by
    rintro ⟨a,e,s⟩ ⟨a',e',s'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl)

/-- A missing set is closed to production from the remaining species.
The support of a complex, rather than its multiplicities, suffices here. -/
def Siphon (src dst : E → Set S) (b : Bin S E) (Z : Set S) : Prop :=
  Z.Nonempty ∧ Z ⊆ b.active ∧ ∀ e ∈ b.enabled, ∀ i ∈ dst e, i ∈ Z →
    ∃ j ∈ src e, j ∈ Z

variable (src dst : E → Set S) (p : B → Bin S E) (W : Set B) (M : Set S)

/-- A seed or a locally enabled reaction can supply this species. -/
def Supply (R : Set (B × S)) (b : B) (i : S) : Prop :=
  i ∈ (p b).seeded ∨ ∃ e ∈ (p b).enabled, i ∈ dst e ∧ ∀ j ∈ src e, (b,j) ∈ R

/-- One synchronous step. A new mobile supply spreads across all retained
categories. A new immobile supply is confined to its own category. -/
def advance (R : Set (B × S)) : Set (B × S) :=
  {z | z ∈ R ∨ z.1 ∈ W ∧ (Supply src dst p R z.1 z.2 ∨
    (z.2 ∈ M ∧ ∃ b ∈ W, (b,z.2) ∈ R ∨ Supply src dst p R b z.2))}

/-- A bounded number of inflating steps suffices, independent of the data. -/
theorem fixed_iterate {X : Type*} [Finite X] (f : Set X → Set X) (hf : ∀ U, U ⊆ f U) :
    f (f^[Nat.card X] ∅) = f^[Nat.card X] ∅ := by
  have aux (n : ℕ) : f (f^[n] ∅) = f^[n] ∅ ∨ n < (f (f^[n] ∅)).ncard := by
    induction n with
    | zero =>
      by_cases he : f ∅ = ∅
      · exact Or.inl he
      · exact Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr he))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h
      · rw [h]; exact Or.inl h
      · by_cases he : f (f (f^[n] ∅)) = f (f^[n] ∅)
        · exact Or.inl he
        · exact Or.inr (lt_of_le_of_lt h (Set.ncard_lt_ncard
            (ssubset_of_subset_of_ne (hf _) (Ne.symm he))))
  exact (aux _).resolve_right (not_lt.mpr (Set.ncard_le_card _))

/-- If each mobile subset has a retained category with no empty siphon of
that mobile part, and purely immobile siphons are seeded throughout the
retained categories, all their active species are reached. -/
theorem closure_fills [Finite B] [Finite S]
    (hm : ∀ b ∈ W, M ⊆ (p b).active)
    (hs : ∀ b ∈ W, ∀ e ∈ (p b).enabled, src e ⊆ (p b).active)
    (sm : ∀ J ⊆ M, J.Nonempty → ∃ b ∈ W, ∀ Z, Siphon src dst (p b) Z →
      Z ∩ M = J → ∃ i ∈ Z, i ∈ (p b).seeded)
    (si : ∀ b ∈ W, ∀ Z, Siphon src dst (p b) Z → Z ∩ M = ∅ →
      ∃ i ∈ Z, i ∈ (p b).seeded) :
    ∀ b ∈ W, ∀ i ∈ (p b).active,
      (b,i) ∈ (advance src dst p W M)^[Nat.card (B × S)] ∅ := by
  let R := (advance src dst p W M)^[Nat.card (B × S)] ∅
  have fix : advance src dst p W M R = R :=
    fixed_iterate _ (fun _ _ hz => Or.inl hz)
  let Z := fun b => {i | i ∈ (p b).active ∧ (b,i) ∉ R}
  let J := {i | i ∈ M ∧ ∀ b ∈ W, (b,i) ∉ R}
  have part (b : B) (hb : b ∈ W) : Z b ∩ M = J := by
    ext i
    constructor
    · rintro ⟨⟨_,hi⟩,hm'⟩
      refine ⟨hm',fun a ha hai => hi ?_⟩
      rw [← fix]
      exact Or.inr ⟨hb,Or.inr ⟨hm',a,ha,Or.inl hai⟩⟩
    · rintro ⟨hi,hall⟩
      exact ⟨⟨hm b hb hi,hall b hb⟩,hi⟩
  have empty (b : B) (hb : b ∈ W) (i : S) (hi : i ∈ Z b) :
      ¬ Supply src dst p R b i := by
    intro h
    apply hi.2
    rw [← fix]
    exact Or.inr ⟨hb,Or.inl h⟩
  have siph (b : B) (hb : b ∈ W) (hne : (Z b).Nonempty) :
      Siphon src dst (p b) (Z b) := by
    refine ⟨hne,fun _ hi => hi.1,?_⟩
    intro e he i hi hz
    by_contra h
    apply empty b hb i hz
    refine Or.inr ⟨e,he,hi,?_⟩
    intro j hj
    by_contra hn
    exact h ⟨j,hj,hs b hb e he hj,hn⟩
  have hj : J = ∅ := by
    by_contra h
    obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨b,hb,hgood⟩ := sm J (fun _ hx => hx.1) ⟨i,hi⟩
    have hz : (Z b).Nonempty := ⟨i,hm b hb hi.1,hi.2 b hb⟩
    obtain ⟨j,hj,hs'⟩ := hgood _ (siph b hb hz) (part b hb)
    exact empty b hb j hj (Or.inl hs')
  intro b hb i hi
  change (b,i) ∈ R
  by_contra h
  obtain ⟨j,hj',hs'⟩ := si b hb _ (siph b hb ⟨i,hi,h⟩) ((part b hb).trans hj)
  exact empty b hb j hj' (Or.inl hs')

end
end SpatialMemory
