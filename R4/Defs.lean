module
public import Mathlib

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

abbrev Field := ℝ → ℝ → ℝ
abbrev slab (T : ℝ) := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1
abbrev Cont (T : ℝ) (f : Field) := ContinuousOn (Function.uncurry f) (slab T)

/-- Classical linear heat equation with reflecting boundaries and a given force. -/
structure Heat (T : ℝ) (u f : Field) : Prop where
  cont : Cont T u
  initial : ∀ x ∈ Icc (0:ℝ) 1, u 0 x = 0
  equation : ∀ t ∈ Ioc (0:ℝ) T, ∃ p q : ℝ → ℝ,
    p 0 = 0 ∧ p 1 = 0 ∧ ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => u s x) (q x + f t x) t ∧
    HasDerivAt (u t) (p x) x ∧ HasDerivAt p (q x) x

/-- Strong graph closure of classical zero-initial heat solutions. -/
def Mild (T : ℝ) (u f : Field) : Prop :=
  Cont T u ∧ Cont T f ∧ ∀ δ : ℝ, 0 < δ → ∃ v g : Field, Heat T v g ∧
    ∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ Icc (0:ℝ) 1, |v t x - u t x| ≤ δ ∧ |g t x - f t x| ≤ δ

end
end SpatialMemory.R4
