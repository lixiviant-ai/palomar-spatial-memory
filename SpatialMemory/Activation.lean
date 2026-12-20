module

public import Mathlib

@[expose] public section

namespace SpatialMemory

open MeasureTheory Set
noncomputable section
variable {Ω S F : Type*} [MeasurableSpace Ω]

/-- A single threshold works for all preparations and all times in the given window. -/
def TightOn (μ : Measure Ω) (A : F → Ω → Set S) (u : F → ℝ → Ω → S → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f t, t ∈ I →
    μ.real {x | ∃ i ∈ A f x, u f t x i < δ} < ε

/-- Finite-window activation. -/
def Act (μ : Measure Ω) (A : F → Ω → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → TightOn μ A u (Icc a b)

/-- Uniform control of all late lower tails. -/
def Tail (μ : Measure Ω) (A : F → Ω → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ TightOn μ A u (Ici a)

/-- Persistence in mean for the globally active mobile list M. -/
def Pers (μ : Measure Ω) (M : F → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∃ a m : ℝ, 0 < a ∧ 0 < m ∧ ∀ f t, a ≤ t → ∀ i ∈ M f, m ≤ ∫ x, u f t x i ∂μ

variable {μ : Measure Ω} {A : F → Ω → Set S} {u : F → ℝ → Ω → S → ℝ}

/-- Once finite windows are controlled, a late threshold can be moved
back to any positive starting time. -/
theorem Act.extend [IsFiniteMeasure μ] (ha : Act μ A u) (ht : Tail μ A u) {s : ℝ} (hs : 0 < s) :
    TightOn μ A u (Ici s) := by
  obtain ⟨t,ht,hw⟩ := ht
  intro ε he
  obtain ⟨b,hb,h1⟩ := ha s (t+s) hs (by linarith) ε he
  obtain ⟨c,hc,h2⟩ := hw ε he
  refine ⟨min b c, lt_min hb hc, ?_⟩
  intro f r hr
  rcases le_total t r with h|h
  · have heq : {x | ∃ i ∈ A f x, u f r x i < min b c} ⊆
        {x | ∃ i ∈ A f x, u f r x i < c} := by
      rintro x ⟨i,hi,hl⟩
      exact ⟨i,hi,(lt_min_iff.mp hl).2⟩
    exact (measureReal_mono heq).trans_lt (h2 f r h)
  · have heq : {x | ∃ i ∈ A f x, u f r x i < min b c} ⊆
        {x | ∃ i ∈ A f x, u f r x i < b} := by
      rintro x ⟨i,hi,hl⟩
      exact ⟨i,hi,(lt_min_iff.mp hl).1⟩
    exact (measureReal_mono heq).trans_lt (h1 f r ⟨hr,by linarith⟩)

end
end SpatialMemory
