module

public import Mathlib

@[expose] public section

/-!
# Spatial memory and global attraction

AIM 484 asks about global attraction with positive diffusion. Here some species cannot diffuse.
The sharp distinction is between finite-window activation and persistence of mobile species.
The interval example constructs its own solution. The constant-rate example assumes LocalTheory
for the supplied predicate. The README indexes the weak, permanence and spectral hypotheses.
-/

namespace SpatialMemory
noncomputable section
open MeasureTheory Set
section
variable {F : Type*}
/-- One waiting time for all preparations, at each requested accuracy. -/
def Attracted (H : F → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ f t, T ≤ t → H f t < ε
/-- Integrated dissipation budget. -/
structure Budget (H D : F → ℝ → ℝ) : Prop where
  decreasing : ∀ f, AntitoneOn (H f) (Ici 0)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ f a b, 0 < a → a ≤ b →
    IntegrableOn (D f) (Icc a b) volume ∧ (∫ t in Icc a b, D f t) ≤ B
end
namespace Catalyst
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Exact catalyst concentration for a seed x and growth rate γ. -/
def logistic (γ t x : ℝ) : ℝ := x / (x + (1 - x) * Real.exp (-γ * t))
/-- Damped Duhamel kernel for a one-unit lookback. The time coordinate is the lag. At lag one the atom is the unreacted initial contribution. The reaction identity requires integrable
lag weights on each tested rectangle. -/
structure HeatStep (μ : Measure Ω) (k m : ℝ) where
  heat : ℝ → Ω → Measure Ω
  prob : ∀ s > 0, ∀ x, IsProbabilityMeasure (heat s x)
  law : Ω → Measure (ℝ × Ω)
  normalized : ∀ x, IsProbabilityMeasure (law x)
  lags : ∀ x, ∀ᵐ z ∂law x, z.1 ∈ Ioc (0 : ℝ) 1
  initial : ∀ x S, MeasurableSet S →
    (law x).real ({1} ×ˢ S) = Real.exp (-k) * (heat 1 x).real S
  reaction : ∀ x I S, MeasurableSet I → I ⊆ Ioo (0:ℝ) 1 → MeasurableSet S →
    IntegrableOn (fun s => k * Real.exp (-k*s) * (heat s x).real S) I volume ∧
    (law x).real (I ×ˢ S) =
      ∫ s in I, k * Real.exp (-k*s) * (heat s x).real S
  minor : ∀ x S, MeasurableSet S →
    m * μ.real S ≤ (law x).real (Ioo (0:ℝ) 1 ×ˢ S)
/-- At a reaction event, the first deficit is multiplied by 1-c. The second deficit is mixed with the first using weights 1-c and c. -/
def update (c a b : ℝ → Ω → ℝ) (t : ℝ) (z : ℝ × Ω) : ℝ :=
  let s := t - z.1
  if z.1 < 1 then (1 - c s z.2) * a s z.2 + c s z.2 * b s z.2 else a s z.2
/-- One Duhamel identity, with the integrability condition made explicit. -/
def Evolves {μ : Measure Ω} {k m : ℝ} (K : HeatStep μ k m)
    (c a b : ℝ → Ω → ℝ) : Prop :=
  ∀ t ≥ (1:ℝ), ∀ x, Integrable (update c a b t) (K.law x) ∧
    a t x = ∫ z, update c a b t z ∂K.law x
variable {μ : Measure Ω} {k m : ℝ}
/-- Two mobile concentrations driven by an immobile logistic catalyst. The equations are the damped Duhamel identities for the deficits 1-a and 1-b, with the same exchange rate k. -/
structure Cycle (Ka Kb : HeatStep μ k m) (γ : ℝ)
    (c₀ : Ω → ℝ) (a b : ℝ → Ω → ℝ) : Prop where
  initialBox : ∀ x, c₀ x ∈ Icc (0:ℝ) 1
  measurable : Measurable c₀
  measurableA : ∀ t ≥ 0, Measurable (a t)
  measurableB : ∀ t ≥ 0, Measurable (b t)
  box : ∀ t ≥ 0, ∀ x, a t x ∈ Icc (0:ℝ) 1 ∧ b t x ∈ Icc (0:ℝ) 1
  first : Evolves Ka (fun t x => logistic γ t (c₀ x)) (fun t x => 1-a t x) 0
  second : Evolves Kb (fun t x => logistic γ t (c₀ x)) (fun t x => 1-b t x)
    (fun t x => 1-a t x)
end Catalyst
end
end SpatialMemory
namespace SpatialMemory
noncomputable section
open Set Real MeasureTheory
namespace Selection
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]
/-- Finite collection of local conservation spaces and lifts. Inactive coordinates are padded by the reference concentration. -/
structure Data (Ω P S : Type*) [MeasurableSpace Ω] [Fintype P] [Fintype S] where
  cell : Ω → P
  measurable : ∀ j, MeasurableSet {x | cell x = j}
  m : Ω → S → ℝ
  meas : Measurable m
  pos : ∀ x i, 0 < m x i
  U : ℝ
  upper : ∀ x i, m x i ≤ U
  r : S → ℝ
  refPos : ∀ i, 0 < r i
  K : P → Submodule ℝ (S → ℝ)
  T : Submodule ℝ (S → ℝ)
  L : P → (S → ℝ) →ₗ[ℝ] (S → ℝ)
  mobile : Set S
  support : ∀ b ∈ T, ∀ i ∉ mobile, b i = 0
  lift : ∀ j b, b ∈ T → ∀ i ∈ mobile, L j b i = b i
  noMobile : ∀ j k, k ∈ K j → ∀ i ∈ mobile, k i = 0
variable {E : Type*} [Fintype E]
/-- Mass-action monomial. -/
def mono (u : S → ℝ) (a : S → ℕ) : ℝ := ∏ i, u i ^ a i
/-- A weight on the active list annihilates each enabled reaction increment. It is extended by zero off that list. -/
def Invariant (α β : E → S → ℕ) (A : Set S) (F : Set E) (w : S → ℝ) : Prop :=
  (∀ i ∉ A, w i = 0) ∧
    ∀ e ∈ F, (∑ i, (α e i : ℝ)*w i) = ∑ i, (β e i : ℝ)*w i
/-- Local vertex balance written against arbitrary scalar tests on complexes. -/
def Balance (α β : E → S → ℕ) (k : E → ℝ) (r : S → ℝ) : Prop :=
  ∀ ψ : (S → ℕ) → ℝ,
    (∑ e, k e * mono r (α e) * ψ (α e)) = ∑ e, k e * mono r (α e) * ψ (β e)
/-- Net production in one coordinate. -/
def reaction (α β : E → S → ℕ) (k : E → ℝ) (u : S → ℝ) (i : S) : ℝ :=
  ∑ e, k e * mono u (α e) * ((β e i : ℝ) - α e i)
open Classical in
/-- Remove inactive coordinates after working with reference padding. -/
def restrictActive (A : Set S) (q : S → ℝ) := fun i => if i ∈ A then q i else 0
namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)
/-- Local compatibility and global charge constraints on the padded state. -/
def Compatible (v : Ω → S → ℝ) : Prop :=
  (∀ i, Integrable (fun x => v x i) μ) ∧
  (∀ᵐ x ∂μ, ∀ k ∈ D.K (D.cell x), k ⬝ᵥ (v x - D.m x) = 0) ∧
  (∀ b ∈ D.T, (∫ x, D.L (D.cell x) b ⬝ᵥ v x ∂μ) =
    ∫ x, D.L (D.cell x) b ⬝ᵥ D.m x ∂μ)
/-- Algebraic realization of the local and shared spaces on the types of positive volume. -/
structure Realizes (α β : E → S → ℕ) (A : P → Set S) (F : P → Set E) : Prop where
  present : ∀ j, μ {x | D.cell x = j} ≠ 0
  active : ∀ j, D.mobile ⊆ A j
  padded : ∀ x i, i ∉ A (D.cell x) → D.m x i = D.r i
  enabled : ∀ j e, e ∈ F j → ∀ i ∉ A j, α e i = 0 ∧ β e i = 0
  localSpace : ∀ j w, w ∈ D.K j ↔ Invariant α β (A j) (F j) w ∧ ∀ i ∈ D.mobile, w i = 0
  commonSpace : ∀ b, b ∈ D.T ↔ (∀ i ∉ D.mobile, b i = 0) ∧
    ∀ j, ∃ w, Invariant α β (A j) (F j) w ∧ ∀ i ∈ D.mobile, w i = b i
  lifted : ∀ j b, b ∈ D.T → Invariant α β (A j) (F j) (D.L j b)
/-- Compatible positive profile with spatially constant mobiles and invariant log ratios. -/
def Target (α β : E → S → ℕ) (A : P → Set S) (F : P → Set E)
    (q : Ω → S → ℝ) : Prop :=
  D.Compatible μ q ∧ (∀ᵐ x ∂μ, ∀ i, 0 < q x i) ∧
  (∃ c : S → ℝ, ∀ᵐ x ∂μ, ∀ i ∈ D.mobile, q x i = c i) ∧
  (∀ᵐ x ∂μ, Invariant α β (A (D.cell x)) (F (D.cell x)) (fun i => log (q x i / D.r i)))
end Data
end Selection
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
/-- The relative entropy density, with the usual continuous value at zero. -/
def entropy (r v : S → ℝ) : ℝ :=
  ∑ i, (v i * Real.log (v i / r i) - v i + r i)
open Selection
/-- Squared root-monomial mismatch with the reference edge weight. -/
def edgeD (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ) (u : S → ℝ) (e : E) :=
  k e * mono r (α e) * (√(mono (u/r) (α e)) - √(mono (u/r) (β e)))^2
/-- Local dissipation with Gᵢ = dᵢ |∇uᵢ|². -/
def diss (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ) (u G : S → ℝ) :=
  (∑ i, G i / u i) + ∑ e, edgeD α β r k u e
/-- Relative entropy integrated over the vessel. -/
def totalH (μ : Measure Ω) (q : F → Ω → S → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (f : F) (t : ℝ) := ∫ x, entropy (q f x) (u f t x) ∂μ
/-- Spatial dissipation for the family of preparations. -/
def totalD (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (k : F → Ω → E → ℝ) (u G : F → ℝ → Ω → S → ℝ) (f : F) (t : ℝ) :=
  ∫ x, diss α β r (k f x) (u f t x) (G f t x) ∂μ
/-- Common positive regularization in normalized concentrations. -/
def shift (r u : S → ℝ) (δ : ℝ) := fun i => u i + δ*r i
/-- Right side, with sign reversed, of the regularized entropy chain rule. -/
def production (α β : E → S → ℕ) (r : S → ℝ) (k : E → ℝ)
    (u G : S → ℝ) (δ : ℝ) :=
  (∑ i, G i / shift r u δ i) -
    ∑ i, reaction α β k u i * log (shift r u δ i / r i)
/-- Regularized entropy integrated over the vessel. -/
def shiftedH (μ : Measure Ω) (r : S → ℝ) (u : Ω → S → ℝ) (δ : ℝ) :=
  ∫ x, entropy r (shift r (u x) δ) ∂μ
/-- Product measure on a closed time window times the vessel. -/
def slab (μ : Measure Ω) (a b : ℝ) := (volume.restrict (Icc a b)).prod μ
/-- Input from the weak heat and ODE chain rule. The spatial density G is d times the squared gradient, zero for an immobile species. Inputs are the bounded representatives on active
lists, with reference padding elsewhere. -/
structure EntropyEvolution (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (k : F → Ω → E → ℝ) (u G : F → ℝ → Ω → S → ℝ) (U B : ℝ) : Prop where
  refPos : ∀ i, 0 < r i
  meas : ∀ f t, 0 ≤ t → Measurable (u f t)
  box : ∀ f t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u f t x i ∧ u f t x i ≤ U
  interior : ∀ f a b, 0 ≤ a → a ≤ b → ∀ᵐ z ∂slab μ a b,
    (∀ i, 0 < u f z.1 z.2 i ∧ u f z.1 z.2 i ≤ U) ∧
    (∀ i, 0 ≤ G f z.1 z.2 i) ∧ (∀ e, 0 ≤ k f z.2 e ∧ k f z.2 e ≤ B) ∧
    Balance α β (k f z.2) r
  measurable : ∀ f a b, 0 ≤ a → a ≤ b → AEStronglyMeasurable
    (fun z : ℝ × Ω => diss α β r (k f z.2) (u f z.1 z.2) (G f z.1 z.2)) (slab μ a b)
  chain : ∀ f a b, 0 ≤ a → a ≤ b → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let g := fun z : ℝ × Ω => production α β r (k f z.2) (u f z.1 z.2) (G f z.1 z.2) δ
    Integrable g (slab μ a b) ∧
    (∫ z, g z ∂slab μ a b) = shiftedH μ r (u f a) δ - shiftedH μ r (u f b) δ
end
end SpatialMemory
namespace SpatialMemory.Placement
open Real Set Finset
noncomputable section
/-- A physical layout, read left to right as a gap, a patch, another gap, another patch, and so on, closing with a final gap. Only indices below N are read in either array. Length zero
implements an unused patch. -/
structure Layout (N : ℕ) (h : ℝ) where
  length : ℕ → ℝ
  gap : ℕ → ℝ
  tail : ℝ
  nonneg : ∀ i < N, 0 ≤ length i ∧ 0 ≤ gap i
  right : 0 ≤ tail
  patches : ∑ i ∈ range N, length i = h
  gaps : (∑ i ∈ range N, gap i) + tail = 1-h
variable {N : ℕ} {h : ℝ}
/-- Equal patch lengths with equal interior gaps and half-gaps at the ends. -/
def Layout.Centered (L : Layout N h) : Prop :=
  (∀ i < N, L.length i = h/N ∧
    L.gap i = if i = 0 then (1-h)/(2*N) else (1-h)/N) ∧
    L.tail = (1-h)/(2*N)
/-- A single patch at the left endpoint with unused intervals padded by zero. -/
def Layout.EndPatch (L : Layout N h) : Prop :=
  (∀ i < N, L.length i = (if i = N-1 then h else 0) ∧ L.gap i = 0) ∧
    L.tail = 1-h
/-- A positive classical solution of u'' = q u over length l, specified by its initial and final logarithmic derivatives. Each piece is independently scaled. Full derivatives at
endpoints use the continuation of that piece. -/
def Segment (q l a b : ℝ) : Prop :=
  0 ≤ l ∧ ∃ u v : ℝ → ℝ,
    v 0 / u 0 = a ∧ v l / u l = b ∧
    ∀ x ∈ Icc 0 l, 0 < u x ∧ HasDerivAt u (v x) x ∧ HasDerivAt v (q*u x) x
/-- Positive piecewise Neumann eigenmode. Consecutive segments share their logarithmic derivative. Their independent positive normalizations can therefore be chosen to match both value
and derivative at each interface. -/
def Layout.PositiveMode (L : Layout N h) (β t : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, b 0 = 0 ∧
    (∀ i < N, Segment (-t) (L.gap i) (b i) (a i) ∧
      Segment (β-t) (L.length i) (a i) (b (i+1))) ∧
    Segment (-t) L.tail (b N) 0
/-- Signed angular coordinate at displacement x in a patch. -/
def phase (p s x : ℝ) : ℝ := arctan (p / s * tanh (p*x))
/-- Left side minus right side of the array equation, m = 2N or m = 1 for an end patch. -/
def residual (β h m t : ℝ) : ℝ :=
  √t * (1-h) - m * phase (√(β-t)) (√t) (h/m)
end
end SpatialMemory.Placement
namespace SpatialMemory
open MeasureTheory Set
noncomputable section
section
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
end
section
variable {S B E : Type*}
/-- A site category records its active species, enabled reactions and initial concentrations exceeding the working threshold. -/
structure Bin (S E : Type*) where
  active : Set S
  enabled : Set E
  seeded : Set S
/-- A missing set is closed to production from the remaining species. The support of a complex, rather than its multiplicities, suffices here. -/
def Siphon (src dst : E → Set S) (b : Bin S E) (Z : Set S) : Prop :=
  Z.Nonempty ∧ Z ⊆ b.active ∧ ∀ e ∈ b.enabled, ∀ i ∈ dst e, i ∈ Z →
    ∃ j ∈ src e, j ∈ Z
end
section
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
/-- Total initial supply of a candidate siphon. -/
def stock (v : S → ℝ) (Z : Set S) : ℝ :=
  ∑ i, Z.indicator v i
/-- The local capped minimum, taken before spatial integration. -/
def sigma (src dst : E → Set S) (b : Bin S E) (M J : Set S) (v : S → ℝ) : ℝ :=
  sInf (insert (1:ℝ) {r | ∃ Z, Siphon src dst b Z ∧ Z ∩ M = J ∧ r = stock v Z})
/-- Data at one fixed seeding threshold. -/
def tagAt (A : F → Ω → Set S) (D : F → Ω → Set E) (u : F → ℝ → Ω → S → ℝ)
    (d : ℝ) (f : F) (x : Ω) : Bin S E :=
  ⟨A f x,D f x,{i | d / (Fintype.card S + 1 : ℝ) ≤ u f 0 x i}⟩
/-- Capped minimum supply at the initial time. -/
def supplyAt (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) (f : F) (J : Set S) (x : Ω) : ℝ :=
  sigma src dst (tagAt A D u 0 f x) (mobile f) J (u f 0 x)
/-- Quantitative mobile seeding, with a common margin for finitely many lists. -/
def SM (μ : Measure Ω) (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ f, ∀ J ⊆ mobile f, J.Nonempty →
    m ≤ ∫ x, supplyAt src dst A D u mobile f J x ∂μ
/-- Purely immobile seeding. -/
def SI (μ : Measure Ω) (src dst : E → Set S) (A : F → Ω → Set S) (D : F → Ω → Set E)
    (u : F → ℝ → Ω → S → ℝ) (mobile : F → Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ f,
    μ.real {x | supplyAt src dst A D u mobile f ∅ x ≤ d} < ε
/-- Species required on one side of a reaction. -/
def inputs (α : E → S → ℕ) (e : E) : Set S := {j | 0 < α e j}
/-- Gross production by one reaction, before subtracting consumption. -/
def produced (α β : E → S → ℕ) (k : Ω → E → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (f : F) (t : ℝ) (x : Ω) (e : E) (i : S) : ℝ :=
  (β e i : ℝ) * k x e * ∏ j, u f t x j ^ α e j
/-- A pointwise lower bound on a space-time slab. -/
def Floor (v : ℝ → Ω → S → ℝ) (X : Set Ω) (i : S) (a b d : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ X, d ≤ v t x i
/-- Minimum mass available from a positive set after a fixed heat delay. A mobile species can receive this contribution at every site. -/
def spreadsTo (M : Set S) (X : Set Ω) (i : S) : Set Ω := {x | x ∈ X ∨ i ∈ M}
/-- Lower comparisons for a single species with bounded loss, at fixed positive delays. The second test can use any initial time up to a/2. The third uses a lower source bound during
the middle quarter. -/
structure DelayedComparison (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (u : F → ℝ → Ω → S → ℝ) (M : F → Set S) : Prop where
  comparison : ∀ a b η : ℝ, 0 < a → a < b → 0 < η → ∃ c : ℝ, 0 < c ∧
    ∀ f X i, η ≤ μ.real X → ∀ z : ℝ, 0 < z →
    ((∃ s ∈ Icc 0 (a/2), ∀ x ∈ X, z ≤ u f s x i) ∨
     (∃ e, ∀ s ∈ Icc (a/2) (3*a/4), ∀ x ∈ X, z ≤ produced α β k u f s x e i)) →
    Floor (u f) (spreadsTo (M f) X i) i a b (c*z)
namespace Necessity
/-- Gross production of inventory in a local set, counting only enabled edges. -/
def gross (α β : E → S → ℕ) (k : Ω → E → ℝ) (u : F → ℝ → Ω → S → ℝ)
    (D : F → Ω → Set E) (f : F) (t : ℝ) (x : Ω) (Z : Set S) : ℝ := by
  classical
  exact ∑ e, ∑ i, if e ∈ D f x ∧ i ∈ Z then produced α β k u f t x e i else 0
/-- Integrated inventory with spatially varying local weights. -/
def total (μ : Measure Ω) (u : F → ℝ → Ω → S → ℝ) (f : F)
    (Z : Ω → Set S) (t : ℝ) := ∫ x, stock (u f t x) (Z x) ∂μ
/-- Weak mass upper test. A spatially constant mobile part kills the diffusion term. Dropping all consumption leaves just gross production on the right. -/
def MassTest (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (D : F → Ω → Set E) (M : F → Set S) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ f (Z : Ω → Set S), (∀ I, MeasurableSet {x | Z x = I}) →
    (∃ J, ∀ x, Z x ∩ M f = J) →
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x => stock (u f t x) (Z x)) μ) ∧
    ContinuousOn (total μ u f Z) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, Integrable (fun x => gross α β k u D f t x (Z x)) μ ∧
      ∃ v, HasDerivAt (total μ u f Z) v t ∧
        v ≤ ∫ x, gross α β k u D f t x (Z x) ∂μ
end Necessity
namespace Transfer
/-- Initial test profile of the selected site-species pairs. -/
def marked (B : F → Ω → Set S) (f : F) (_ : ℝ) (x : Ω) (i : S) : ℝ :=
  (B f x).indicator (fun _ => 1) i
/-- Trajectory restarted at a time in the late half-line. -/
def shifted (a : ℝ) (u : F → ℝ → Ω → S → ℝ) (j : F × Ici a) (t : ℝ) :=
  u j.1 (j.2.val+t)
end Transfer
end
namespace Transfer
/-- Directed incidence data, including one distinguished reservoir. -/
structure Network (V E : Type) where
  ground : V
  src : E → V
  dst : E → V
section
variable {Ω V F : Type} [MeasurableSpace Ω] [Fintype V]
/-- Concentration equivalent of the common activity threshold. -/
def level (r : V → ℝ) (n : V → ℕ) (z : ℝ) (i : V) : ℝ :=
  r i * z ^ ((n i : ℝ)⁻¹)
/-- Pointwise weighted concentration deficit, omitting inactive species. -/
def shortfall (r : V → ℝ) (n : V → ℕ) (z : ℝ) (I : Set V) (u : V → ℝ) : ℝ := by
  classical
  exact ∑ i, if i ∈ I then max 0 (level r n z i - u i) / (n i:ℝ) else 0
/-- Integrated deficit of the active species. -/
def budget (μ : Measure Ω) (r : V → ℝ) (n : V → ℕ) (z : ℝ)
    (A : Ω → Set V) (u : Ω → V → ℝ) :=
  ∫ x, shortfall r n z (A x) (u x) ∂μ
/-- Species active somewhere whose order exceeds N while order N is present. -/
def upperMobile (A : F → Ω → Set V) (n : V → ℕ) (N : ℕ) (f : F) : Set V :=
  {i | N < n i ∧ (∃ x, i ∈ A f x) ∧ ∃ y j, j ∈ A f y ∧ n j = N}
/-- The higher orders are mobile. Their concentrations at any site after one unit of time dominate a fixed positive multiple of the preceding mean. -/
def HigherHeat (μ : Measure Ω) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ N f i, i ∈ upperMobile A n N f →
    (∀ x, i ∈ A f x) ∧ ∀ t, 0 < t →
      Integrable (fun x => u f t x i) μ ∧
      ∀ x, κ * (∫ y, u f t y i ∂μ) ≤ u f (t+1) x i
end
section
variable {V E L Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]
/-- Finite catalyzed transfer graph. The ground vertex represents the empty complex. It is held at its reference concentration. -/
structure Layers (V E L : Type) extends Network V E where
  layer : E → L
  power : L → ℕ
  catalyst : L → V → ℕ
  order : V → ℕ
  ref : V → ℝ
namespace Layers
variable (G : Layers V E L)
/-- Concentration activity. -/
def activity (u : V → ℝ) (i : V) := (u i / G.ref i) ^ G.order i
/-- Catalytic factor, common to all transfers in a layer. -/
def factor (u : V → ℝ) (l : L) := ∏ i, (u i / G.ref i) ^ G.catalyst l i
/-- For a concentration cutoff b, test the negative of the reaction field against the indicator of depleted coordinates divided by species order. Transfer multiplicities cancel those
divisors. -/
def test (J : E → ℝ) (u b : V → ℝ) :=
  ∑ e, let l := G.layer e
       J e * (G.power l * G.factor u l * (G.activity u (G.src e)) ^ G.power l *
       ((if u (G.src e) < b (G.src e) then (1:ℝ) else 0) -
        (if u (G.dst e) < b (G.dst e) then (1:ℝ) else 0)))
/-- Vertex flux balance within each layer before multiplying by the catalyst. -/
def Balanced (J : E → ℝ) :=
  ∀ B : L → V → ℝ, (∑ e, J e * (B (G.layer e) (G.src e) - B (G.layer e) (G.dst e))) = 0
/-- Generic integrated truncation inequality for arbitrary concentration cutoffs. Inactive species remain zero so their contributions to increments vanish. The tested flux is spatially
integrable at almost every time on each window, and its spatial integral is time integrable. The reservoir has no deficit. -/
def WeakTruncation (μ : Measure Ω) (J : Ω → E → ℝ) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) : Prop :=
  ∀ f (b : V → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ G.ref i) →
    let d := fun t x => ∑ i, (A f x).indicator
      (fun j => max 0 (b j - u f t x j) / (G.order j:ℝ)) i
    (∀ t, 0 < t → Integrable (d t) μ) ∧
    ∀ s t, 0 < s → s ≤ t →
      let flux := fun (r : ℝ) (x : Ω) => G.test (J x) (u f r x) b
      (∀ᵐ r ∂volume.restrict (Icc s t), Integrable (flux r) μ) ∧
      IntegrableOn (fun r => ∫ x, flux r x ∂μ) (Icc s t) volume ∧
      (∫ x, d t x ∂μ) - (∫ x, d s x ∂μ) ≤ ∫ r in Icc s t, ∫ x, flux r x ∂μ
end Layers
end
end Transfer
end
end SpatialMemory
namespace SpatialMemory
noncomputable section
open Set MeasureTheory
namespace Restart
variable {S E : Type*} [Fintype S] [Fintype E]
/-- Each reaction has a return path, possibly through several complexes. -/
def WeaklyReversible (α β : E → S → ℕ) : Prop :=
  ∀ e, Relation.ReflTransGen (fun x y => ∃ r, α r = x ∧ β r = y) (β e) (α e)
/-- For every height, each decreasing reaction has a rising witness whose source is strictly below the decreasing source. -/
def Endotactic (α β : E → S → ℕ) : Prop :=
  ∀ l : (S → ℕ) → ℝ, ∀ e, l (β e) < l (α e) →
    ∃ r, l (α r) < l (β r) ∧ l (α r) < l (α e)
/-- The integral mass-action trajectory on the closed observation interval. The rate bound applies only within this interval. -/
def Solves (α β : E → S → ℕ) (lo hi : E → ℝ)
    (k : ℝ → E → ℝ) (v : ℝ → S → ℝ) (T : ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => v t i) (Icc 0 T)) ∧
  (∀ e, Measurable (fun t : Icc 0 T => k t e)) ∧
  (∀ t ∈ Icc 0 T, ∀ e, lo e ≤ k t e ∧ k t e ≤ hi e) ∧
  ∀ t ∈ Icc 0 T, ∀ i, v t i = v 0 i +
    ∫ s in Icc 0 t, ∑ e, (k s e * ∏ r, v s r ^ (α e r)) *
      ((β e i : ℝ) - α e i)
/-- The fixed-start consequence of uniform endotactic permanence on a finite prefix bounded by U. This allows arbitrary measurable histories but only a single specified initial point.
-/
def FixedStart (α β : E → S → ℕ) : Prop :=
  Endotactic α β → ∀ lo hi : E → ℝ, (∀ e, 0 < lo e) → (∀ e, lo e ≤ hi e) →
    ∀ (U : ℝ) (x : S → ℝ), (∀ i, 0 < x i) →
    ∃ m > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T → v 0 = x →
      (∀ t ∈ Icc 0 T, ∀ i, 0 < v t i ∧ v t i ≤ U) → ∀ i, m ≤ v T i
open scoped Classical in
/-- Suppress disabled reactions by zero loops, then forget coordinates outside the active immobile list. -/
def project (α : E → S → ℕ) (D : Set E) (I : Set S) (e : E) (i : S) : ℕ :=
  if e ∈ D ∧ i ∈ I then α e i else 0
/-- Weak reversibility restricted to the enabled reactions. -/
def Cycles (α β : E → S → ℕ) (D : Set E) : Prop :=
  ∀ e ∈ D, Relation.ReflTransGen
    (fun x y => ∃ r ∈ D, α r = x ∧ β r = y) (β e) (α e)
open scoped Classical in
/-- Integral equations for active immobile components on a time window. Other coordinates enter only in the source monomials. -/
def Immobile (α β : E → S → ℕ) (D : Set E) (I : Set S) (k : E → ℝ)
    (u : ℝ → S → ℝ) (T : ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => u t i) (Icc 0 T)) ∧
  ∀ t ∈ Icc 0 T, ∀ i ∈ I, u t i = u 0 i +
    ∫ s in Icc 0 t, ∑ e, if e ∈ D then
      (k e * ∏ r, u s r ^ α e r) * ((β e i : ℝ) - α e i) else 0
end Restart
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
/-- Restart data. The only heat comparison here is the unit-delay Neumann lower bound. Sitewise integral equations use the original reactant concentrations, including all mobile
factors. -/
structure RestartData (μ : Measure Ω) (α β : E → S → ℕ) (k : Ω → E → ℝ)
    (A : F → Ω → Set S) (D : F → Ω → Set E) (u : F → ℝ → Ω → S → ℝ)
    (M : F → Set S) (U : ℝ) : Prop where
  measurable : ∀ e, Measurable fun x => k x e
  rate : ∀ f x, ∀ e ∈ D f x, 0 < k x e ∧ k x e ≤ U
  enabled : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x
  cycles : ∀ f x, Restart.Cycles α β (D f x)
  mobile : ∀ f x, M f ⊆ A f x
  integrable : ∀ f t, 0 < t → ∀ i ∈ M f, Integrable (fun x => u f t x i) μ
  nonneg : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i
  upper : ∀ f t, 0 < t → ∀ x i, u f t x i ≤ U
  heat : ∃ c > 0, ∀ f t, 0 < t → ∀ i ∈ M f, ∀ x,
    c * (∫ y, u f t y i ∂μ) ≤ u f (t+1) x i
  equation : ∀ f x s T, 0 < s → 0 ≤ T →
    Restart.Immobile α β (D f x) (A f x \ M f) (k x) (fun t => u f (s+t) x) T
end
end SpatialMemory
namespace SpatialMemory.Projection
noncomputable section
open Set MeasureTheory
/-- A Neumann form domain, with the conserved mode removed. The inner product is the ambient L² product (the domain need not be complete). The restriction R is the component along the
reactive direction, cut off to the chosen measurable patch. -/
structure Form (H Y I : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  w : H
  unit : ‖w‖ = 1
  a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  kernel : ∀ x, a w x = 0
  symm : ∀ x y, a x y = a y x
  ν : ℝ
  gap : 0 < ν
  poincare : ∀ x, inner ℝ w x = 0 → ν * ‖x‖ ^ 2 ≤ a x x
  compact : TotallyBounded {x : H | inner ℝ w x = 0 ∧ a x x ≤ 1}
  R : I → H →ₗ[ℝ] Y
  contract : ∀ i x, ‖R i x‖ ≤ ‖x‖
  vol : ∀ i, 0 < ‖R i w‖ ^ 2
  abscont : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ i, ‖R i w‖ ^ 2 < δ → ‖R i x‖ ≤ ε
variable {H Y I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- Standard lowest-eigenpair data and the spectral theorem on its orthogonal complement. No volume asymptotic or projection estimate is assumed. -/
structure Evolution (D : Form H Y I) (β : ℝ) where
  pos : 0 < β
  phi : I → H
  unit : ∀ i, ‖phi i‖ = 1
  sign : ∀ i, 0 ≤ inner ℝ D.w (phi i)
  rate : I → ℝ
  eig : ∀ i x, D.a x (phi i) + β * inner ℝ (D.R i x) (D.R i (phi i)) =
    rate i * inner ℝ x (phi i)
  rayleigh : ∀ i x, rate i * ‖x‖ ^ 2 ≤ D.a x x + β * ‖D.R i x‖ ^ 2
  flow : ℝ → I → H → H
  spectral : ∀ t ≥ 0, ∀ i x, ∀ d : ℝ,
    (∀ y, inner ℝ (phi i) y = 0 → d * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2) →
    let v := Real.exp (-(t * rate i)) * inner ℝ x (phi i)
    inner ℝ (phi i) (flow t i x) = v ∧
      ‖flow t i x - v • phi i‖ ≤ ‖x‖ * Real.exp (-(t * d))
end
noncomputable section
open Set MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
/-- Positive-volume measurable static catalyst layouts. -/
abbrev Layout (μ : Measure X) := {s : Set X // MeasurableSet s ∧ 0 < μ.real s}
end
noncomputable section
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- The two components use the same inverse Neumann Laplacian with different diffusion times. These are the projected Poisson iterates. -/
noncomputable def imbalance (G : H →ₗ[ℝ] H) (p q D E : ℝ) (a b : H) (n : ℕ) : H :=
  (p / D ^ n) • ((G ^ n) a) - (q / E ^ n) • ((G ^ n) b)
end
end SpatialMemory.Projection
namespace SpatialMemory
open Set MeasureTheory Selection
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
/-- Initial charge tested on every retained collection, normalizing the entire lift. -/
def Emerg (μ : Measure Ω) (α β : E → S → ℕ) (enabled : P → Set E) (mobile : Set S)
    (tag : F → Ω → P) (q : F → Ω → S → ℝ) (u : F → ℝ → Ω → S → ℝ) : Prop :=
  ∀ C : Set P, C.Nonempty → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f,
    (∑ p, Cᶜ.indicator (fun j => μ.real {x | tag f x = j}) p) < δ →
    ∀ w : P → S → ℝ, (((∀ p ∈ C, ∀ e ∈ enabled p,
      (∑ i, (α e i : ℝ)*w p i) = ∑ i, (β e i : ℝ)*w p i) ∧
      (∀ p j, ∀ i ∈ mobile, w p i = w j i) ∧ (∀ p ∉ C, ∀ i ∉ mobile, w p i = 0)) ∧ ‖w‖ ≤ 1) →
      |∫ x, w (tag f x) ⬝ᵥ (u f 0 x - q f x) ∂μ| < ε
/-- Bounds, cellwise compatibility and the mobile Poincaré inequality. -/
structure SpatialData (μ : Measure Ω) (α β : E → S → ℕ) (r : S → ℝ)
    (enabled : P → Set E) (mobile : Set S) (tag : F → Ω → P) (κ : Ω → E → ℝ)
    (k : F → Ω → E → ℝ) (q : F → Ω → S → ℝ)
    (u G : F → ℝ → Ω → S → ℝ) (U K : ℝ) : Prop where
  Upos : 0 ≤ U
  Kpos : 0 ≤ K
  meas : ∀ f p, MeasurableSet {x | tag f x = p}
  rates : ∀ e, Measurable fun x => κ x e
  cap : ∀ f x e, k f x e ∈ Icc 0 K
  onEdge : ∀ f x, ∀ e ∈ enabled (tag f x), k f x e = κ x e ∧ 0 < κ x e
  offEdge : ∀ f x e, k f x e ≠ 0 → e ∈ enabled (tag f x)
  box : ∀ f t, 0 ≤ t → ∀ x i, u f t x i ∈ Icc 0 U
  grad : ∀ f t, 0 ≤ t → ∀ x i, 0 ≤ G f t x i
  target : ∀ f x i, 0 < q f x i
  localCompat : ∀ f t, 0 ≤ t → ∀ x, ∀ w : S → ℝ,
    ((∀ e ∈ enabled (tag f x), (∑ i, (α e i : ℝ)*w i) = ∑ i, (β e i : ℝ)*w i) ∧
      (∀ i ∈ mobile, w i = 0)) →
    w ⬝ᵥ (u f t x - q f x) = 0
  poincare : ∃ B : ℝ, 0 ≤ B ∧ ∀ f t, 0 < t →
    Integrable (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ →
    let v := fun x => ‖mobile.indicator (u f t x) -
      mobile.indicator (fun i => ∫ y, u f t y i ∂μ)‖^2
    Integrable v μ ∧ (∫ x, v x ∂μ) ≤ B * totalD μ α β r k u G f t
end
end SpatialMemory
namespace SpatialMemory.Strength
noncomputable section
/-- Exact mobile source with scaled concentrations and both reverse orders. -/
def source (m n k : ℕ) (A K L θ a b c e y z : ℝ) :=
  -K*c*(b-A*y^2) + m*L*e*(y*z-A^(m-1)*b^m) +
    n*A*(e*(e+a)-A^(n-4)*b^n+(θ*e+(e+a)^k)*(c-A^(n-2)*b^n))
end
end SpatialMemory.Strength
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory Real
noncomputable section
/-- A field of time and position. -/
abbrev Field := ℝ → ℝ → ℝ
/-- The space-time rectangle through T. -/
abbrev slab (T : ℝ) := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1
/-- Joint continuity on the rectangle. -/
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
/-- B diffuses with unit diffusivity and reflecting boundaries. Y and C are immobile. All concentrations refer to the original mass-action system. -/
structure Trajectory (A : ℝ) (b y c : Field) : Prop where
  cb : ContinuousOn (Function.uncurry b) (Ici 0 ×ˢ Icc 0 1)
  cy : ContinuousOn (Function.uncurry y) (Ici 0 ×ˢ Icc 0 1)
  cc : ContinuousOn (Function.uncurry c) (Ici 0 ×ˢ Icc 0 1)
  box : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ∈ Icc 0 1 ∧ y t x ∈ Icc 0 1 ∧ c t x ∈ Icc 0 1
  init : ∀ x ∈ Icc (0:ℝ) 1, b 0 x = A/2 ∧ y 0 x = 0 ∧ c 0 x = A^2*x^3
  mobile : ∀ T > 0, Mild T (fun t x => b t x - A/2)
    (fun t x => -1000*c t x*(b t x-y t x^2)+4*(A^2*x^4)*(c t x-b t x^4))
  store : ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => y s x) (2*1000*c t x*(b t x-y t x^2)) t
  catalyst : ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => c s x) (-(A^2*x^4)*(c t x-b t x^4)) t
/-- The reflecting interval, with endpoints negligible for sampling. -/
def vessel : Measure ℝ := volume.restrict (Icc 0 1)
/-- The single preparation in species order B,Y,C. -/
def fields (b y c : ℝ → ℝ → ℝ) (_ : Unit) (t x : ℝ) : Fin 3 → ℝ := ![b t x, y t x, c t x]
/-- All three coordinates are active. -/
def active (_ : Unit) (_ : ℝ) : Set (Fin 3) := univ
/-- Only B diffuses. -/
def moving (_ : Unit) : Set (Fin 3) := {0}
/-- Complexes on the two reversible pairs in species order B,Y,C. -/
def src : Fin 4 → Fin 3 → ℕ :=
  ![![1,0,1], ![0,2,1], ![0,0,1], ![4,0,0]]
/-- Product complexes. -/
def dst : Fin 4 → Fin 3 → ℕ :=
  ![![0,2,1], ![1,0,1], ![4,0,0], ![0,0,1]]
/-- Paired rates at position x. -/
def rates (ε x : ℝ) : Fin 4 → ℝ := ![1000,1000,ε*x^4,ε*x^4]
/-- Conserved charge. -/
def total (b y c : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ x, b t x ∂vessel) + (∫ x, y t x ∂vessel) / 2 + 4 * (∫ x, c t x ∂vessel)
/-- The fourth root of the shifted time. -/
def clock (A t : ℝ) := √(√(1+A^2*t))
end
end SpatialMemory.R4
namespace SpatialMemory.Strength.Six
open Set Filter Topology MeasureTheory
noncomputable section
/-- Twice the conserved total, less n times the conserved difference D-E. Only E varies in the last term when the other four fields are constant. -/
def inventory {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (m n : ℕ)
    (b y z c : ℝ) (e : Ω → ℝ) : ℝ :=
  2*b+y+(2*(m:ℝ)-1)*z+2*n*(c+∫ x, e x ∂μ)
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
/-- The mean-free heat estimate on the second half of a time interval. The inputs bound the initial profile and the inhomogeneity separately. -/
def HeatEstimate (μ : Measure Ω) (H : ℝ) (B F : ℝ → Ω → ℝ) (T : ℝ) : Prop :=
  ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (∀ x, |B (T/2) x| ≤ X) →
    (∀ t ∈ Icc (T/2) T, ∀ x, |F t x| ≤ Y) →
    ∀ x, |B T x-(∫ w, B T w ∂μ)| ≤ H*(X/T+Y)
/-- Five independent scaled concentrations. The sixth equals e+a after scaling. -/
structure Fields (Ω : Type) where
  b : ℝ → Ω → ℝ
  c : ℝ → Ω → ℝ
  e : ℝ → Ω → ℝ
  y : ℝ → Ω → ℝ
  z : ℝ → Ω → ℝ
/-- Mobile source in scaled variables. -/
def Fields.forcing (u : Fields Ω) (a : Ω → ℝ) (m n k : ℕ) (A K L θ t : ℝ) (x : Ω) :=
  source m n k A K L θ (a x) (u.b t x) (u.c t x) (u.e t x) (u.y t x) (u.z t x)
/-- A common upper bound throughout the time interval. -/
def Fields.bounded (u : Fields Ω) (life : Set ℝ) :=
  ∃ U : ℝ, ∀ t ∈ life, ∀ x, u.b t x ≤ U ∧ u.c t x ≤ U ∧ u.e t x ≤ U ∧
    u.y t x ≤ U ∧ u.z t x ≤ U
/-- Flow records the resident equations, positivity, regularity, the mobile mean identity, a heat estimate and continuation from time 1. It does not impose the mobile PDE or boundary
conditions. -/
structure Flow (μ : Measure Ω) (a : Ω → ℝ) (m n k : ℕ) (A K L θ H : ℝ)
    extends Fields Ω where
  life : Set ℝ
  start : 1 ∈ life
  lower : life ⊆ Ici 1
  down : ∀ {T}, T ∈ life → Icc 1 T ⊆ life
  init : ∀ x, b 1 x = 1 ∧ c 1 x = 1 ∧ e 1 x = 1 ∧ y 1 x = 1 ∧ z 1 x = 1
  pos : ∀ t ∈ life, ∀ x, 0 < b t x ∧ 0 < c t x ∧ 0 < e t x ∧ 0 < y t x ∧ 0 < z t x
  cont : ∀ x, ContinuousOn (fun t => b t x) life ∧ ContinuousOn (fun t => c t x) life ∧
    ContinuousOn (fun t => e t x) life ∧ ContinuousOn (fun t => y t x) life ∧
    ContinuousOn (fun t => z t x) life
  space : ∀ t ∈ life, Continuous (b t)
  mean : ContinuousOn (fun t => ∫ x, b t x ∂μ) life
  extrema : ContinuousOn (fun t => ⨆ x, b t x) life ∧
    ContinuousOn (fun t => ⨆ x, |z t x-1|) life ∧
    ∀ t ∈ life, (∃ x, (⨆ w, b t w) = b t x) ∧ (∃ x, (⨆ w, |z t w-1|) = |z t x-1|) ∧
      BddAbove (range (b t)) ∧ BddAbove (range fun x => |z t x-1|)
  mass : ∀ t ∈ life, 1 < t → Integrable (toFields.forcing a m n k A K L θ t) μ ∧
    Integrable (c t) μ ∧ HasDerivAt (fun s => ∫ x, b s x ∂μ)
      (∫ x, toFields.forcing a m n k A K L θ t x ∂μ) t
  heat : ∀ T ∈ life, 2 ≤ T → HeatEstimate μ H b (toFields.forcing a m n k A K L θ) T
  de : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => e s x)
    (-e t x*(e t x+a x)+A^(n-4)*b t x^n) t
  dc : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => c s x)
    (-(θ*e t x+(e t x+a x)^k)*(c t x-A^(n-2)*b t x^n)) t
  dy : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => y s x)
    (2*K*c t x*(b t x-A*y t x^2)-L*e t x*(y t x*z t x-A^(m-1)*b t x^m)) t
  dz : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => z s x)
    (-A*L*e t x*(y t x*z t x-A^(m-1)*b t x^m)) t
  extend : toFields.bounded life → life = Ici 1
/-- P is arbitrary. For a classical PDE application choose P enforcing the mobile equation and Neumann boundary conditions and prove LocalTheory for that P, including finite-time
dependence at zero amplitude. -/
def LocalTheory (μ : Measure Ω) (a : Ω → ℝ) (m n k : ℕ) (K L θ H : ℝ)
    (P : ℝ → Fields Ω → Prop) :=
  ∀ t₀ : ℝ, 1 ≤ t₀ → ∃ v : Flow μ a m n k 0 K L θ H, t₀ ∈ v.life ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℝ in 𝓝[>] 0,
      ∃ u : Flow μ a m n k A K L θ H, P A u.toFields ∧ t₀ ∈ u.life ∧
        ∀ t ∈ Icc 1 t₀, ∀ x, |u.b t x-v.b t x| ≤ ε ∧ |u.z t x-v.z t x| ≤ ε
/-- Uniform polynomial errors for the five independent fields. -/
def Decay (u : Fields Ω) (a : Ω → ℝ) (M D : ℝ) :=
  ∃ (Y Z : Ω → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ x, 0 ≤ Y x ∧ 1/2 ≤ Z x ∧ (0 < a x → 0 < Y x) ∧ (a x = 0 → Y x = 0)) ∧
    ∀ t : ℝ, 1 ≤ t → ∀ x, u.b t x ≤ 2*M/t^((3:ℝ)/4) ∧
      u.c t x ≤ D/t^((3:ℝ)/4) ∧ u.e t x ≤ 2/t ∧
      |u.y t x-Y x| ≤ C/t^((1:ℝ)/2) ∧ |u.z t x-Z x| ≤ C/t^((1:ℝ)/2)
/-- A positive detailed-balanced state with the specified invariants. -/
def Compatible (μ : Measure Ω) (a : Ω → ℝ) (m n : ℕ) (A : ℝ) :=
  ∃ (b y z c : ℝ) (e d : Ω → ℝ) (δ : ℝ), 0 < δ ∧
    Continuous e ∧ Continuous d ∧
    δ ≤ b ∧ δ ≤ y ∧ δ ≤ z ∧ δ ≤ c ∧
    (∀ x, δ ≤ e x ∧ δ ≤ d x ∧ d x-e x = A^2*a x ∧ e x*d x = b^n) ∧
    b = y^2 ∧ y*z = b^m ∧ c = b^n ∧
    inventory μ m n b y z c e = inventory μ m n A A 1 (A^2) (fun _ => A^2)
end
end SpatialMemory.Strength.Six

namespace SpatialMemory.Article

section
open MeasureTheory Set Filter Topology SpatialMemory.Catalyst
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {γ k m : ℝ}
/-- Section 1. Under the Cycle identities with integrable lag weights, positive growth and heat minorization, a common core of positive measure and seed floor gives exponential pointwise and mean-square recovery for t ≥ 1. -/
theorem cycle_recovery {Ka Kb : HeatStep μ k m} {c₀ : Ω → ℝ} {a b : ℝ → Ω → ℝ} (h : Cycle Ka Kb γ c₀ a b) (hγ : 0 < γ) (hm : 0 < m) {G : Set Ω} (hG : MeasurableSet G)
    {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (hvol : g ≤ μ.real G) (hcore : ∀ x ∈ G, q ≤ c₀ x) : ∀ t ≥ (1:ℝ), let r := Real.exp (-(q*m*g/2)*(t-1))
      (∀ x, |a t x - 1| ≤ r ∧ |b t x - 1| ≤ 2*r) ∧ (∫ x, (a t x - 1)^2 ∂μ) ≤ r^2 ∧ (∫ x, (b t x - 1)^2 ∂μ) ≤ (2*r)^2 := by
  sorry
/-- Section 1. For positive growth and measurable seeds in [0,1], every positive finite power of the support error converges in mean. -/
theorem moment_limit {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) {c : Ω → ℝ} (hc : Measurable c) (box : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => ∫ x, |logistic γ t (c x) - {z | 0 < c z}.indicator (fun _ => (1:ℝ)) x| ^ p ∂μ) atTop (𝓝 0) := by
  sorry
/-- Section 1. For positive growth and a fixed measurable support with positive mass outside the core, a measurable seed equal to one on the core can make the L¹ error divided by any prescribed positive envelope tending to zero diverge to infinity. -/
theorem arbitrarily_slow [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] [OpensMeasurableSpace Ω] [NullSingletonClass μ] {E G : Set Ω}
    (he : MeasurableSet E) (hg : MeasurableSet G) (hge : G ⊆ E) (hvol : 0 < μ (E \ G)) {γ : ℝ} (hγ : 0 < γ)
    {R : ℝ → ℝ} (hR : ∀ t : ℝ, 0 < R t) (hr : Tendsto R atTop (𝓝 0)) : ∃ c : Ω → ℝ, Measurable c ∧ (∀ x, c x ∈ Icc (0:ℝ) 1) ∧
      {x | 0 < c x} = E ∧ (∀ x ∈ G, c x = 1) ∧ Tendsto (fun t => (∫ x, |logistic γ t (c x) - E.indicator (fun _ => (1:ℝ)) x| ∂μ) / R t) atTop atTop := by
  sorry
end
section
open Selection Set Real MeasureTheory
variable {Ω P S E : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S] [Fintype E]
variable (D : Data Ω P S) (μ : Measure Ω)
variable {α β : E → S → ℕ} {A : P → Set S} {F : P → Set E}
/-- Entropy selection at fixed active lists, with the initial conserved
quantities represented by an arbitrary bounded positive compatible witness. -/
theorem select_equilibrium [IsProbabilityMeasure μ] (h : D.Realizes μ α β A F) (k : Ω → E → ℝ) (he : ∀ᵐ x ∂μ, ∀ e, k x e ≠ 0 → e ∈ F (D.cell x))
    (hb : ∀ᵐ x ∂μ, Balance α β (k x) D.r) : ∃ q, D.Target μ α β A F q ∧ (∃ C, ∀ x i, q x i ≤ C) ∧ Integrable (fun x => entropy D.r (q x)) μ ∧
      (∀ᵐ x ∂μ, ∀ i ∉ A (D.cell x), q x i = D.r i) ∧ (∀ᵐ x ∂μ, ∀ i, reaction α β (k x) (restrictActive (A (D.cell x)) (q x)) i = 0) ∧
      (∀ u, D.Target μ α β A F u → u =ᵐ[μ] q) ∧ ∀ v, D.Compatible μ v → (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) → Integrable (fun x => entropy D.r (v x)) μ →
        Integrable (fun x => entropy (q x) (v x)) μ ∧ (∫ x, entropy (q x) (v x) ∂μ) = (∫ x, entropy D.r (v x) ∂μ) - (∫ x, entropy D.r (q x) ∂μ) ∧
        (∫ x, entropy D.r (q x) ∂μ) ≤ ∫ x, entropy D.r (v x) ∂μ := by
  sorry
end
section
open Selection Set MeasureTheory
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {k : F → Ω → E → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U B : ℝ}
/-- Equation (3). The regularized chain rule gives a uniform budget. On each closed window,
even from time zero, the dissipation is integrable in time and bounded in integral by the entropy drop. -/
theorem entropy_budget (H : EntropyEvolution μ α β r k u G U B) {P : F → Type*} [∀ f, Fintype (P f)] (D : ∀ f, Data Ω (P f) S)
    {A : ∀ f, P f → Set S} {R : ∀ f, P f → Set E} {q : F → Ω → S → ℝ} (hr : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f)) (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t)) : Budget (totalH μ q u) (totalD μ α β r k u G) ∧
    ∀ f a b, 0 ≤ a → a ≤ b → IntegrableOn (totalD μ α β r k u G f) (Icc a b) volume ∧ (∀ᵐ t ∂volume.restrict (Icc a b), Integrable
        (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ) ∧ totalH μ q u f b + (∫ t in Icc a b, totalD μ α β r k u G f t) ≤ totalH μ q u f a := by
  sorry
end
section
open Placement Set Filter Topology
/-- Theorem 6.1. For β > 0, 0 < h < 1 and N ≥ 1, the eigenvalues of positive Neumann modes lie between two attained extremes. Only the centered array attains the upper bound. -/
theorem placement_neumann_array {N : ℕ} {β h : ℝ} (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1) : ∃ lo hi : ℝ, (lo ∈ Ioo 0 β ∧ Placement.residual β h 1 lo = 0) ∧
      (hi ∈ Ioo 0 β ∧ Placement.residual β h (2*N) hi = 0) ∧ (∃ L : Layout N h, L.EndPatch ∧ L.PositiveMode β lo) ∧
      (∃ L : Layout N h, L.Centered ∧ L.PositiveMode β hi) ∧ (∀ L : Layout N h, L.PositiveMode β hi ↔ L.Centered) ∧
      (∀ L : Layout N h, ∀ t, L.PositiveMode β t → lo ≤ t ∧ t ≤ hi) := by
  sorry
/-- The characteristic equation has a unique root in the spectral interval. -/
theorem placement_root_exists {β h m : ℝ} (hb : 0 < β) (hh : 0 < h) (hu : h < 1) (hm : 0 < m) : ∃! x : ℝ, x ∈ Ioo 0 β ∧ Placement.residual β h m x = 0 := by
  sorry
/-- Section 6.1. Attainability of a positive target rate is a single sign test. -/
theorem placement_neumann_design {N : ℕ} {β h t : ℝ} (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1) (ht : 0 < t) :
    (∃ L : Layout N h, ∃ x, L.PositiveMode β x ∧ t ≤ x) ↔ Placement.residual β h (2*N) t ≤ 0 := by
  sorry
/-- Section 6.1. Array rates increase strictly with the number of patches and converge to diluted loading. -/
theorem placement_optimal_sequence {β h : ℝ} (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → a n ∈ Ioo 0 β ∧ Placement.residual β h (2*n) (a n) = 0) : StrictMonoOn a (Ioi 0) ∧ Tendsto a atTop (𝓝 (β*h)) := by
  sorry
/-- Section 6.1. For 0 < h < 1, r > 0 and a root in (0,β), the finite subdivision correction has a uniform fourth-order remainder. The array has r = 2N. -/
theorem placement_correction {β h t r : ℝ} (hh : 0 < h) (hu : h < 1) (hr : 0 < r) (ht : t ∈ Ioo 0 β) (hz : Placement.residual β h r t = 0) :
    |t-β*h+(β*h)^2*(1-h)^2/(3*r^2)| ≤ 2*(β*h)^3/(9*r^4) := by
  sorry
end
section ActivationTests
open MeasureTheory Set SpatialMemory SpatialMemory.Necessity SpatialMemory.Transfer
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {α β : E → S → ℕ} {k : Ω → E → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {D : F → Ω → Set E} {A B : F → Ω → Set S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : F → Set S} {U K : ℝ}
/-- Lemma 2.2. Finite-window activation is equivalent to the two seeding
conditions under the weak mass test and delayed lower comparison. -/
theorem seeding_iff (hU : 1 ≤ U) (hK : 0 ≤ K) (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K) (hu : ∀ f t, t ∈ Icc (0:ℝ) 1 → ∀ x i, u f t x i ∈ Icc (0:ℝ) U)
    (h : MassTest μ α β k D M u) (h₀ : ∀ f i, Measurable (fun x => u f 0 x i)) (hs : ∀ f Z, MeasurableSet {x | Siphon (inputs α) (inputs β) (tagAt A D u 0 f x) Z})
    (hm : ∀ f x, M f ⊆ A f x) (hc : DelayedComparison μ α β k u M) (hkm : ∀ e, Measurable fun x => k x e) (hke : ∀ f x, ∀ e ∈ D f x, 0 < k x e)
    (he : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x) : Act μ A u ↔ SM μ (inputs α) (inputs β) A D u M ∧ SI μ (inputs α) (inputs β) A D u M := by
  sorry
/-- Lemma 5.2. A selected family of active pairs whose indicators pass
the two seeding tests suffices for restart under shifted comparison. -/
theorem selected_restart {a : ℝ} (ha : 0 < a) (ht : TightOn μ B u (Ici a)) (hs : SM μ (inputs α) (inputs β) A D (marked B) M)
    (hi : SI μ (inputs α) (inputs β) A D (marked B) M) (hu : ∀ f t, a ≤ t → ∀ x i, 0 ≤ u f t x i) (hm : ∀ f x, M f ⊆ A f x)
    (he : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x) (hc : DelayedComparison μ α β k (shifted a u) (M ∘ Prod.fst)) (hkm : ∀ e, Measurable fun x => k x e)
    (hk : ∀ f x, ∀ e ∈ D f x, 0 < k x e) (hI : ∀ f J, Integrable (supplyAt (inputs α) (inputs β) (A ∘ Prod.fst) (D ∘ Prod.fst) (shifted a u) (M ∘ Prod.fst) f J) μ) :
    Tail μ A u := by
  sorry
end ActivationTests
section LayeredTransfer
open MeasureTheory Set SpatialMemory SpatialMemory.Transfer
variable {V E Ω F L K : Type} [Fintype V] [Fintype E] [Fintype K] [MeasurableSpace Ω]
/-- Theorem 5.1. A scalar convex truncation inequality with integrable tested flux and high-order
heat comparison imply late tail control from activation for balanced layers. -/
theorem descending_orders (G : Layers V E L) [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : F → Ω → Set V} {u : F → ℝ → Ω → V → ℝ} {J : Ω → E → ℝ}
    (hn : ∀ i, 0 < G.order i) (hr : ∀ i, 0 < G.ref i) (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i) (hj : ∀ x e, 0 ≤ J x e) (hb : ∀ x, G.Balanced (J x))
    (ht : G.WeakTruncation μ J A u) (heat : HigherHeat μ A u G.order) (ha : Act μ A u) : Tail μ A u := by
  sorry
end LayeredTransfer
section
open Set MeasureTheory SpatialMemory.Restart
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **Lemma 4.1.** For a weakly reversible network with positive rate bounds, a common floor for initial points in the positive box follows
from fixed-start permanence, uniformly over rate histories and finite horizons. -/
theorem uniform_restart {α β : E → S → ℕ} (hr : WeaklyReversible α β) (fixed : FixedStart α β) {lo hi : E → ℝ} (hl : ∀ e, 0 < lo e)
    (hle : ∀ e, lo e ≤ hi e) {δ U : ℝ} (hδ : 0 < δ) : ∃ a > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T →
      (∀ i, δ ≤ v 0 i) → (∀ t ∈ Icc 0 T, ∀ i, v t i ≤ U) → ∀ i, a ≤ v T i := by
  sorry
variable {α β : E → S → ℕ} {U : ℝ}
    {M : F → Set S} {A : F → Ω → Set S} {D : F → Ω → Set E}
    {u : F → ℝ → Ω → S → ℝ} {k : Ω → E → ℝ}
/-- **Theorem 4.2.** With finite-window activation, unit-delay heat comparison
and fixed-start permanence on projected networks, mobile persistence is
equivalent to uniform late control of the active lower tails. -/
theorem persistence_iff (h : RestartData μ α β k A D u M U) (fixed : ∀ L I, Restart.FixedStart (Restart.project α L I) (Restart.project β L I))
    (ha : Act μ A u) : Pers μ M u ↔ Tail μ A u := by
  sorry
end
section
open Filter Topology MeasureTheory SpatialMemory.Projection
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
/-- **Corollary 7.1.** Sharp uniform envelope over all positive measurable
layouts, with isometric inclusion of the form domain into ambient L².
The classical spectral and Poisson data are inputs. The index zero of
g and ψ is unused. Earlier coefficients vanish. The displayed order may
itself have zero coefficient. -/
theorem ambient_limit [Nonempty X] (hc : ∀ x : X, Continuous (fun r : ℝ => μ.real (Metric.ball x r))) (hp : ∀ x : X, ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {D : Form H Y (Layout μ)} {β : ℝ} (E : Evolution D β) {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (inc : H →ₗᵢ[ℝ] A) (f : A) (flow : ℝ → Layout μ → A) (spectral : ∀ t ≥ 0, ∀ i, ∀ d : ℝ,
      (∀ y, inner ℝ (E.phi i) y = 0 → d * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2) → let v := Real.exp (-(t * E.rate i)) * inner ℝ f (inc (E.phi i))
      inner ℝ (inc (E.phi i)) (flow t i) = v ∧ ‖flow t i - v • inc (E.phi i)‖ ≤ ‖f‖ * Real.exp (-(t * d))) (g : ℕ → H) (ψ : ℕ → C(X,ℝ)) {j : ℕ} (J : 0 < j)
    (zero : ∀ k, inner ℝ D.w (g k) = 0) (start : ∀ x, D.a (g 1) x = inner ℝ f (inc x)) (poisson : ∀ k x, 0 < k → D.a (g (k+1)) x = inner ℝ (g k) x)
    (volume : ∀ i, ‖D.R i D.w‖ ^ 2 = μ.real i.val) (average : ∀ i k, 0 < k → inner ℝ (D.R i (g k)) (D.R i D.w) = ∫ x in i.val, ψ k x ∂μ) (square : ∀ i k, 0 < k →
      ‖D.R i (g k)‖ ^ 2 = ∫ x in i.val, (ψ k x)^2 ∂μ) (early : ∀ k, 0 < k → k < j → ψ k = 0) : Tendsto (fun t : ℝ => t ^ j * ⨆ i : Layout μ, ‖flow t i‖) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * ‖ψ j‖)) := by
  sorry
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- The two components use the same inverse Neumann Laplacian with
different diffusion times. These are the projected Poisson iterates. -/
noncomputable def imbalance (G : V →ₗ[ℝ] V) (p q D E : ℝ) (a b : V) (n : ℕ) : V :=
  (p / D ^ n) • ((G ^ n) a) - (q / E ^ n) • ((G ^ n) b)
/-- **Corollary 7.1.** With injective G, positive weights and distinct positive diffusivities, nonzero initial data give a nonzero first or second coefficient. -/
theorem two_orders (G : V →ₗ[ℝ] V) (hg : Function.Injective G) {p q D E : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hne : D ≠ E) {a b : V} (hn : a ≠ 0 ∨ b ≠ 0) : imbalance G p q D E a b 1 ≠ 0 ∨ imbalance G p q D E a b 2 ≠ 0 := by
  sorry
/-- **Corollary 7.1.** With a common diffusivity, cancellation of the first Poisson
projection leaves pure heat flow. The hypotheses describe the two weak
equations in symmetric coordinates with diffusion tested on its positive-time domain. -/
theorem free_heat (G : H →ₗ[ℝ] H) (hg : Function.Injective G) {p q D β : ℝ} (hD : 0 < D) (B : 0 < β) (a b : H) (hz : imbalance G p q D D a b 1 = 0)
    (R : H →ₗ[ℝ] H) (hR : ∀ z, 0 ≤ inner ℝ z (R z)) (A : H → H → ℝ) (dom : Set H) (hA : ∀ z ∈ dom, ∀ w ∈ dom, 0 ≤ A (z-w) z - A (z-w) w)
    (S : ℝ → H →ₗ[ℝ] H) (s0 : ∀ z, S 0 z = z) (sc : ∀ z, ContinuousOn (fun t => S t z) (Set.Ici 0)) (heat : ∀ z t, 0 < t → ∃ v, HasDerivAt (fun τ => S τ z) v t ∧
      S t z ∈ dom ∧ ∀ y, inner ℝ y v = -D * A y (S t z)) (u v : ℝ → H) (hu : ContinuousOn u (Set.Ici 0)) (hv : ContinuousOn v (Set.Ici 0))
    (u0 : u 0 = a) (v0 : v 0 = b) (sol : ∀ t, 0 < t → ∃ du dv, HasDerivAt u du t ∧ HasDerivAt v dv t ∧
      u t ∈ dom ∧ v t ∈ dom ∧ ∀ y, inner ℝ y du = -D * A y (u t) - β * p * inner ℝ y (R (p • u t - q • v t)) ∧
           inner ℝ y dv = -D * A y (v t) + β * q * inner ℝ y (R (p • u t - q • v t))) : ∀ t ≥ 0, u t = S t a ∧ v t = S t b := by
  sorry
end
section
open MeasureTheory Set SpatialMemory.Selection
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {enabled : P → Set E} {mobile : Set S}
    {tag : F → Ω → P} {κ : Ω → E → ℝ} {k : F → Ω → E → ℝ}
    {q : F → Ω → S → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U K : ℝ}
/-- Theorem 3.1. With a fixed mobile list, compatible padded states, the entropy and charge tests
and late lower-tail control, each uniform attraction test is equivalent to Emerg. On every [0,t]
each tested flux is spatially integrable a.e. in time and its spatial average is time integrable. -/
theorem emerging_charges (V : SpatialData μ α β r enabled mobile tag κ k q u G U K) (H : EntropyEvolution μ α β r k u G U K)
    {J : F → Type*} [∀ f, Fintype (J f)] (D : ∀ f, Data Ω (J f) S) {A : ∀ f, J f → Set S} {R : ∀ f, J f → Set E}
    (href : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f)) (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t)) (test : ∀ f t, 0 ≤ t → ∀ w : P → S → ℝ, (∀ p j, ∀ i ∈ mobile, w p i = w j i) →
      let flux := fun (a : ℝ) (x : Ω) => w (tag f x) ⬝ᵥ reaction α β (k f x) (u f a x)
      (∀ᵐ a ∂volume.restrict (Icc 0 t), Integrable (flux a) μ) ∧ IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Icc 0 t) volume ∧
      (∫ x, w (tag f x) ⬝ᵥ (u f t x - q f x) ∂μ) - (∫ x, w (tag f x) ⬝ᵥ (u f 0 x - q f x) ∂μ) = ∫ a in Icc 0 t, ∫ x, flux a x ∂μ) (ht : Tail μ (fun _ _ => univ) u) :
    (Attracted (totalH μ q u) ↔ Emerg μ α β enabled mobile tag q u) ∧
    (Attracted (fun f t => ∫ x, ∑ i, |u f t x i - q f x i| ∂μ) ↔ Emerg μ α β enabled mobile tag q u) := by
  sorry
end
section Structural
open SpatialMemory.Selection
open Set MeasureTheory Filter Topology SpatialMemory.Transfer SpatialMemory.Strength
/-- The sum on an immobile siphon is positive at time t ≥ 0 exactly when it is positive initially, under the box, continuity and resident ODE hypotheses. -/
theorem siphon_support {V E : Type} [Fintype V] [Fintype E] (S : Finset V) (α β : E → V → ℕ) (k : E → ℝ) (v : ℝ → V → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (siphon : ∀ e, k e ≠ 0 → (∃ i ∈ S, 0 < β e i) → ∃ i ∈ S, 0 < α e i) (box : ∀ t > 0, ∀ i, v t i ∈ Icc 0 B) (cont : ∀ i ∈ S, ContinuousOn (fun t => v t i) (Ici 0))
    (ode : ∀ t > 0, ∀ i ∈ S, HasDerivAt (fun r => v r i) (reaction α β k (v t) i) t) (t : ℝ) (ht : 0 ≤ t) : 0 < ∑ i ∈ S, v t i ↔ 0 < ∑ i ∈ S, v 0 i := by
  sorry
/-- Given the energy inequality, variance and core bounds, any positive rate satisfying both displayed constraints gives exponential decay. -/
theorem core_decay {E : ℝ → ℝ} {a g d c P : ℝ} (hg : 0 < g) (_hd : 0 < d) (_hc : 0 < c) (_hp : 0 < P) (ha : 0 < a) (hdiff : a*((1+2/g)*P) ≤ d) (hcore : a*(2/g) ≤ c)
    (cont : ContinuousOn E (Ici 0)) (energy : ∀ t > 0, ∃ D G V W J : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ D ≤ -d*G-c*J ∧ HasDerivAt E D t ∧ E t ≤ V + W ∧ V ≤ P*G ∧ g*W ≤ 2*V + 2*J) :
    ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-a*t) := by
  sorry
/-- With positive piece weights and nonnegative data, a strictly positive compatible array exists exactly when no nonzero nonnegative conservation law with common mobile weights is supported on the missing coordinates. -/
theorem spatial_siphon {P I : Type} [Fintype P] [Fintype I] (μ : P → ℝ) (M : Set I) (R : P → Submodule ℝ (I → ℝ)) (Z : Set (P × I))
    (hp : ∀ p, 0 < μ p) (u : P × I → ℝ) (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, u j = 0 ↔ j ∈ Z) : (¬ ∃ w : P × I → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j ∉ Z, w j = 0) ∧ (∃ j, 0 < w j) ∧
      (∀ p, ∀ v ∈ R p, ∑ i, w (p,i)*v i = 0) ∧ (∀ i ∈ M, ∀ p q, w (p,i) = w (q,i))) ↔
    ∃ q : P × I → ℝ, (∀ j, 0 < q j) ∧ ∃ r : P × I → ℝ, (∀ p, (fun i => r (p,i)) ∈ R p) ∧
      ∃ b : P × I → ℝ, ((∀ p i, i ∉ M → b (p,i) = 0) ∧ ∀ i, ∑ p, μ p*b (p,i) = 0) ∧ r+b = q-u := by
  sorry
section Interval
open Set MeasureTheory SpatialMemory SpatialMemory.Selection SpatialMemory.R4
/-- Theorem 4.6. For 0 < A ≤ 10⁻³⁰ the constructed reflecting solution is positive for t > 0 on (0,1]. Its only mobile species vanishes uniformly as t grows despite activation and a positive compatible target. One rate pair vanishes at x = 0. -/
theorem interval_extinction {A : ℝ} (hA : 0 < A) (ha : A ≤ 1/10^30) : (∀ x, Balance src dst (rates (A^2) x) (fun _ => 1)) ∧
    (∀ i, Continuous (fun x => rates (A^2) x i) ∧ ∀ x ∈ Ioc (0:ℝ) 1, rates (A^2) x i ∈ Ioc (0:ℝ) 1000) ∧
    (∀ w, Invariant src dst univ univ w ↔ w 1 = w 0 / 2 ∧ w 2 = 4*w 0) ∧ ∃ b y c : Field, Trajectory A b y c ∧
      (∀ t > 0, ∀ x ∈ Ioc (0:ℝ) 1, 0 < b t x ∧ 0 < y t x ∧ 0 < c t x) ∧ (∀ t ≥ 0, total b y c t = total b y c 0) ∧
      (∃ q : Fin 3 → ℝ, (∀ i, 0 < q i) ∧ q 0 + q 1/2 + 4*q 2 = total b y c 0 ∧ ∀ x, reaction src dst (rates (A^2) x) q = 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ≤ 2*A/(clock A t)^3) ∧ Act vessel active (fields b y c) ∧ ¬ Pers vessel moving (fields b y c) := by
  sorry
end Interval
section ConstantRates
open Set Filter Topology MeasureTheory SpatialMemory.Strength.Six
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} {m n k : ℕ} {θ L H : ℝ}
/-- Theorem 4.7. Under the order and band hypotheses, for sufficiently large K and any predicate P satisfying LocalTheory, all sufficiently small A > 0 admit a global flow satisfying P and a positive compatible equilibrium. The scaled mobile field is O(t^(-3/4)) and the fields converge uniformly to a boundary state. For the classical interpretation P must enforce the mobile PDE and Neumann conditions and LocalTheory must hold for that choice. -/
theorem constant_extinction (ha : Continuous a) (ha' : ∀ x, a x ∈ Icc 0 1) (hk : 2 ≤ k) (hn : k+6 ≤ n) (hkm : 2*k ≤ 3*m) (hθ : 3*(k:ℝ)/4 ≤ θ) (hL : 3*(k:ℝ) ≤ L)
    {ρ : ℝ} (hρ : 0 < ρ) (law : ∀ᶠ h : ℝ in 𝓝[>] 0, ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h}) (hH : 0 ≤ H) :
    ∀ᶠ K : ℝ in atTop, ∀ P : ℝ → Fields Ω → Prop, LocalTheory μ a m n k K L θ H P → ∀ᶠ A : ℝ in 𝓝[>] 0, Compatible μ a m n A ∧
        ∃ (u : Flow μ a m n k A K L θ H) (M D : ℝ), P A u.toFields ∧ 1 ≤ M ∧ 2 ≤ D ∧ u.life = Ici 1 ∧ u.toFields.bounded u.life ∧ Decay u.toFields a M D := by
  sorry
end ConstantRates
/-- For the stated reaction cut, weak deficit test with integrable tested flux and heat comparison, activation implies late lower-tail control. -/
theorem ordered_cuts {Ω V F : Type} [MeasurableSpace Ω] [Fintype V] [Nonempty V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : F → Ω → Set V) [∀ f x, DecidablePred (· ∈ A f x)] (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) (r : V → ℝ) (R : Ω → (V → ℝ) → V → ℝ) (U : V → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i) (hu : ∀ f t, 0 < t → ∀ x i, u f t x i ∈ Icc 0 (U i)) (cut : ∀ f x (v : V → ℝ), (∀ i, v i ∈ Icc 0 (U i)) →
      ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ ∑ i, if i ∈ A f x ∧ v i < level r n z i then R x v i / n i else 0) (test : ∀ f z, z ∈ Ioo (0:ℝ) 1 →
      (∀ t, 0 < t → Integrable (fun x => shortfall r n z (A f x) (u f t x)) μ) ∧ ∀ s t, 0 < s → s ≤ t →
        let flux := fun (a : ℝ) (x : Ω) => ∑ i,
          if i ∈ A f x ∧ u f a x i < level r n z i then R x (u f a x) i / n i else 0
        (∀ᵐ a ∂volume.restrict (Ioc s t), Integrable (flux a) μ) ∧ IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Ioc s t) volume ∧
        budget μ r n z (A f) (u f t) - budget μ r n z (A f) (u f s) ≤ -(∫ a in Ioc s t, ∫ x, flux a x ∂μ)) (heat : HigherHeat μ A u n) (ha : Act μ A u) :
    Tail μ A u := by
  sorry
open scoped InnerProductSpace
/-- For uniformly bounded measurable finite-dimensional fields on the stated atomless probability space, the uniform joint distance estimate is equivalent to an almost-everywhere resident gap and an integrated mobile gap after orthogonal elimination. -/
theorem matrix_criterion {Ω X Y Z ι : Type} [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [Measure.OuterRegular μ] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z] (F : ι → Ω → X →ₗ[ℝ] Z) (N : ι → Ω → Y →ₗ[ℝ] Z) (B : ℝ) (hB : 0 ≤ B)
    (mF : ∀ i b, Measurable (fun x => F i x b)) (mN : ∀ i (y : Ω → Y), Measurable y → Measurable (fun x => N i x (y x))) (bF : ∀ i x b, ‖F i x b‖ ≤ B*‖b‖)
    (bN : ∀ i x y, ‖N i x y‖ ≤ B*‖y‖) : (∃ C : ℝ, 0 < C ∧ ∀ i (b : X) (y : Ω → Y), Measurable y → (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) →
      ∃ (d : X) (w : Ω → Y), Measurable w ∧ (∀ᵐ x ∂μ, F i x d+N i x (w x) = 0) ∧ Integrable (fun x => ‖y x-w x‖^2) μ ∧
        ‖b-d‖^2 + (∫ x, ‖y x-w x‖^2 ∂μ) ≤ C*∫ x, ‖F i x b+N i x (y x)‖^2 ∂μ) ↔ (∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ i,
      (∀ᵐ x ∂μ, ∀ y ∈ (LinearMap.ker (N i x))ᗮ, ‖y‖^2 ≤ s*‖N i x y‖^2) ∧ ∀ b, (∀ c, (∀ᵐ x ∂μ, F i x c ∈ LinearMap.range (N i x)) → inner ℝ b c = 0) →
        ‖b‖^2 ≤ g * ∫ x, ‖(LinearMap.range (N i x))ᗮ.starProjection (F i x b)‖^2 ∂μ) := by
  sorry
/-- The cell and gradient estimates yield a global bound on the quadratic energy. -/
theorem subdivision {H E L D G X Y : ℝ} (hd : 0 < D) (hl : 0 ≤ L) (_hg : 0 ≤ G) (hy : 0 ≤ Y) (h : H + D/2*G^2 ≤ E + L*X*Y)
    (hx : X ≤ 2) {ell : ℝ} (_he : 0 ≤ ell) (hp : Y ≤ ell*G) : H-E ≤ 2*L^2*ell^2/D := by
  sorry
/-- Vanishing successive powers at distinct diffusivity parameters force all grouped coefficients to vanish. -/
theorem grouped_cancellation {n : ℕ} {X : Type} (d : Fin n → ℝ) (hd : Function.Injective d) (hp : ∀ i, 0 < d i) (g : Fin n → X → ℝ)
    (h : ∀ k : Fin n, ∀ x, ∑ i, g i x / d i ^ (k.val+1) = 0) : ∀ i x, g i x = 0 := by
  sorry
/-- Iterating the recurrence through j earlier cancellations leaves the terminal coefficient and the jth projection. -/
theorem projection_step {lam : ℝ} {j : ℕ} {a q : ℕ → ℝ} (step : ∀ k < j+1, a k = lam*a (k+1) - q k) (cancel : ∀ k < j, q k = 0) :
    a 0 = lam^(j+1)*a (j+1)-lam^j*q j := by
  sorry
/-- Uniform approximation by integrable patch averages, a positive scale attaining the global peak and a localizing path determine the limiting scaled supremum. -/
theorem layout_limit {X I Y : Type} [MeasurableSpace X] [Nonempty I] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (h : I → ℝ) (j : ℕ) (H : ℝ → X → Y) (err : ℝ → I → ℝ) (τ : ℝ) (x₀ : X) (path : ℝ → I)
    (pos : ∀ i, 0 < h i) (ht : 0 < τ) (peak : ∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖) (mass : ∀ᶠ t in atTop, t*h (path t) = τ) (localize : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ᵐ x ∂ν (path t), ‖H τ x-H τ x₀‖ ≤ ε) (integrable : ∀ s > 0, ∀ i, Integrable (H s) (ν i)) (est : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ i,
      |t^j*err t i - ‖∫ x, H (t*h i) x ∂ν i‖| ≤ ε) : Tendsto (fun t => t^j * ⨆ i, err t i) atTop (𝓝 ‖H τ x₀‖) := by
  sorry
end Structural

end SpatialMemory.Article
