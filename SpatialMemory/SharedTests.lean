module

public import Mathlib
public import SpatialMemory.Gain
public import R4.Model

@[expose] public section

/-!
# Definitions shared by the comparison

These tests are declared in the same order as in Challenge.lean. Compiling
them together gives Lean the same names for auxiliary proofs it shares
between numerical constants and derivative expressions.
-/

namespace SpatialMemory.Placement
open Real Finset Set
noncomputable section

/-- A physical layout, read left to right as a gap, a patch, another gap,
another patch, and so on, closing with a final gap. Only indices below N
are read in either array. Length zero implements an unused patch. -/
structure Layout (N : ℕ) (h : ℝ) where
  length : ℕ → ℝ
  gap : ℕ → ℝ
  tail : ℝ
  nonneg : ∀ i < N, 0 ≤ length i ∧ 0 ≤ gap i
  right : 0 ≤ tail
  patches : ∑ i ∈ range N, length i = h
  gaps : (∑ i ∈ range N, gap i) + tail = 1-h

variable {N : ℕ} {h : ℝ}

def Layout.Centered (L : Layout N h) : Prop :=
  (∀ i < N, L.length i = h/N ∧
    L.gap i = if i = 0 then (1-h)/(2*N) else (1-h)/N) ∧
    L.tail = (1-h)/(2*N)

/-- A positive classical solution of u'' = q u over length l, specified by
its initial and final logarithmic derivatives. Each piece is independently
scaled. Full derivatives at endpoints use the continuation of that piece. -/
def Segment (q l a b : ℝ) : Prop :=
  0 ≤ l ∧ ∃ u v : ℝ → ℝ,
    v 0 / u 0 = a ∧ v l / u l = b ∧
    ∀ x ∈ Icc 0 l, 0 < u x ∧ HasDerivAt u (v x) x ∧ HasDerivAt v (q*u x) x

end
end SpatialMemory.Placement

namespace SpatialMemory.Necessity
open MeasureTheory Set
noncomputable section
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]

/-- Gross production of inventory in a local set, counting only enabled edges. -/
def gross (α β : E → S → ℕ) (k : Ω → E → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (D : F → Ω → Set E) (f : F) (t : ℝ) (x : Ω) (Z : Set S) : ℝ := by
  classical
  exact ∑ e, ∑ i, if e ∈ D f x ∧ i ∈ Z then produced α β k u f t x e i else 0

/-- Integrated inventory with spatially varying local weights. -/
def total (μ : Measure Ω) (u : F → ℝ → Ω → S → ℝ) (f : F)
    (Z : Ω → Set S) (t : ℝ) := ∫ x, stock (u f t x) (Z x) ∂μ

/-- Weak mass upper test. A spatially constant mobile part kills the diffusion
term. Dropping all consumption leaves just gross production on the right. -/
def MassTest (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (D : F → Ω → Set E) (M : F → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ f (Z : Ω → Set S), (∀ I, MeasurableSet {x | Z x = I}) →
    (∃ J, ∀ x, Z x ∩ M f = J) →
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => stock (u f t x) (Z x)) μ) ∧
    ContinuousOn (total μ u f Z) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, Integrable (fun x => gross α β k u D f t x (Z x)) μ ∧
      ∃ v, HasDerivAt (total μ u f Z) v t ∧
        v ≤ ∫ x, gross α β k u D f t x (Z x) ∂μ

end
end SpatialMemory.Necessity

namespace SpatialMemory.R4
open MeasureTheory Set
noncomputable section

def total (b y c : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ x, b t x ∂vessel) + (∫ x, y t x ∂vessel) / 2 + 4 * (∫ x, c t x ∂vessel)

end
end SpatialMemory.R4

namespace SpatialMemory.Strength.Six
open Set Filter Topology MeasureTheory
noncomputable section

/-- Twice the conserved total, less n times the conserved difference D-E.
Only E varies in the last term when the other four fields are constant. -/
def inventory {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (m n : ℕ)
    (b y z c : ℝ) (e : Ω → ℝ) : ℝ :=
  2*b+y+(2*(m:ℝ)-1)*z+2*n*(c+∫ x, e x ∂μ)

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- The mean-free heat estimate on the second half of a time interval.
The inputs bound the initial profile and the inhomogeneity separately. -/
def HeatEstimate (μ : Measure Ω) (H : ℝ) (B F : ℝ → Ω → ℝ) (T : ℝ) : Prop :=
  ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (∀ x, |B (T/2) x| ≤ X) →
    (∀ t ∈ Icc (T/2) T, ∀ x, |F t x| ≤ Y) →
    ∀ x, |B T x-(∫ w, B T w ∂μ)| ≤ H*(X/T+Y)

structure Fields (Ω : Type) where
  b : ℝ → Ω → ℝ
  c : ℝ → Ω → ℝ
  e : ℝ → Ω → ℝ
  y : ℝ → Ω → ℝ
  z : ℝ → Ω → ℝ

def Decay (u : Fields Ω) (a : Ω → ℝ) (M D : ℝ) :=
  ∃ (Y Z : Ω → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ x, 0 ≤ Y x ∧ 1/2 ≤ Z x ∧ (0 < a x → 0 < Y x) ∧ (a x = 0 → Y x = 0)) ∧
    ∀ t : ℝ, 1 ≤ t → ∀ x, u.b t x ≤ 2*M/t^((3:ℝ)/4) ∧
      u.c t x ≤ D/t^((3:ℝ)/4) ∧ u.e t x ≤ 2/t ∧
      |u.y t x-Y x| ≤ C/t^((1:ℝ)/2) ∧ |u.z t x-Z x| ≤ C/t^((1:ℝ)/2)

end
end SpatialMemory.Strength.Six
