"""Extract the article's public definitions and statements from the proof sources.

Edit the three source blocks below, then run this script followed by
generate_solution.py. The solution imports the very same definitions via the
library root. The challenge reconstructs them from Mathlib alone.
"""
from pathlib import Path
import re
import textwrap

ROOT = Path(__file__).resolve().parents[1]
NS = "SpatialMemory.Article"

HEADER = r"""
# Spatial memory and global attraction

AIM 484 asks about global attraction with positive diffusion. Here some species cannot diffuse.
The sharp distinction is between finite-window activation and persistence of mobile species.
The interval example constructs its own solution. The constant-rate example assumes LocalTheory
for the supplied predicate. The README indexes the weak, permanence and spectral hypotheses.
"""
DEFINITIONS = r"""
namespace SpatialMemory
noncomputable section
open MeasureTheory Set
section
variable {F : Type*}
@copy Attraction Attracted
@copy Attraction Budget
end
namespace Catalyst
variable {Ω : Type*} [MeasurableSpace Ω]
@copy Catalyst logistic
@copy Mobile HeatStep
@copy Mobile update
@copy Mobile Evolves
variable {μ : Measure Ω} {k m : ℝ}
@copy Mobile Cycle
end Catalyst
end
end SpatialMemory

namespace SpatialMemory
noncomputable section
open Set Real MeasureTheory
namespace Selection
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]
@copy SelectionData Data
variable {E : Type*} [Fintype E]
/-- Mass-action monomial. -/
@copy SelectionReaction mono
@copy SelectionReaction Invariant
@copy SelectionReaction Balance
/-- Net production in one coordinate. -/
@copy SelectionReaction reaction
open Classical in
/-- Remove inactive coordinates after working with reference padding. -/
def restrictActive (A : Set S) (q : S → ℝ) := fun i => if i ∈ A then q i else 0
namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)
@copy SelectionEntropy Compatible
@copy SelectionReaction Realizes
/-- Compatible positive profile with spatially constant mobiles and invariant log ratios. -/
@copy SelectionReaction Target
end Data
end Selection
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
@copy Fenchel entropy
open Selection
@copy EntropyLocal edgeD
@copy EntropyLocal diss
@copy EntropyLocal totalH
@copy EntropyLocal totalD
@copy EntropyLocal shift
@copy EntropyLocal production
/-- Regularized entropy integrated over the vessel. -/
@copy EntropyEndpoint shiftedH
/-- Product measure on a closed time window times the vessel. -/
@copy EntropyEvolution slab
@copy EntropyEvolution EntropyEvolution
end
end SpatialMemory

namespace SpatialMemory.Placement
open Real Set Finset
noncomputable section
@copy SharedTests Layout
variable {N : ℕ} {h : ℝ}
/-- Equal patch lengths with equal interior gaps and half-gaps at the ends. -/
@copy SharedTests Layout.Centered
/-- A single patch at the left endpoint with unused intervals padded by zero. -/
@copy PlacementModel Layout.EndPatch
@copy SharedTests Segment
@copy PlacementODE Layout.PositiveMode
/-- Signed angular coordinate at displacement x in a patch. -/
@copy PlacementPhase phase
/-- Left side minus right side of the array equation, m = 2N or m = 1 for an end patch. -/
@copy PlacementRoot residual
end
end SpatialMemory.Placement

namespace SpatialMemory
open MeasureTheory Set
noncomputable section
section
variable {Ω S F : Type*} [MeasurableSpace Ω]
@copy Activation TightOn
@copy Activation Act
@copy Activation Tail
@copy Activation Pers
end
section
variable {S B E : Type*}
@copy Closure Bin
@copy Closure Siphon
end
section
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
@copy Seeds stock
@copy Seeds sigma
@copy Seeds tagAt
/-- Capped minimum supply at the initial time. -/
@copy Seeds supplyAt
@copy Seeds SM
@copy Seeds SI
@copy Gain inputs
@copy Gain produced
/-- A pointwise lower bound on a space-time slab. -/
@copy Spread Floor
@copy Gain spreadsTo
@copy Gain DelayedComparison
namespace Necessity
@copy SharedTests gross
@copy SharedTestsN total
@copy SharedTests MassTest
end Necessity
namespace Transfer
@copy TransferRestart marked
@copy TransferRestart shifted
end Transfer
end

namespace Transfer
@copy TransferGraph Network
section
variable {Ω V F : Type} [MeasurableSpace Ω] [Fintype V]
@copy TransferOrders level
@copy TransferOrders shortfall
@copy TransferOrders budget
@copy TransferOrders upperMobile
@copy TransferOrders HigherHeat
end
section
variable {V E L Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]
@copy TransferLayers Layers
namespace Layers
variable (G : Layers V E L)
@copy TransferLayers activity
@copy TransferLayers factor
@copy TransferLayers test
@copy TransferLayers Balanced
@copy TransferLayers WeakTruncation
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
@copy RestartTilt WeaklyReversible
@copy RestartTilt Endotactic
@copy RestartTilt Solves
@copy RestartTilt FixedStart
@copy RestartProject project
@copy RestartProject Cycles
@copy RestartProject Immobile
end Restart
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
@copy BoundaryPersistence RestartData
end
end SpatialMemory
namespace SpatialMemory.Projection
noncomputable section
open Set MeasureTheory
@copy ProjectionForm Form
variable {H Y I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
@copy ProjectionForm Evolution
end
noncomputable section
open Set MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
@copy ProjectionLayout Layout
end
noncomputable section
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
@copy ProjectionTraces imbalance
end
end SpatialMemory.Projection

namespace SpatialMemory
open Set MeasureTheory Selection
noncomputable section
variable {S E P Ω F : Type*} [Fintype S] [Fintype E] [Fintype P] [MeasurableSpace Ω]
@copy Charges Emerg
@copy Charges SpatialData
end
end SpatialMemory
namespace SpatialMemory.Strength
noncomputable section
@copy Strengthened source
end
end SpatialMemory.Strength

namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory Real
noncomputable section
/-- A field of time and position. -/
@copy R4_Defs Field
/-- The space-time rectangle through T. -/
@copy R4_Defs slab
/-- Joint continuity on the rectangle. -/
@copy R4_Defs Cont
@copy R4_Defs Heat
@copy R4_Defs Mild
@copy R4_Trajectory Trajectory
@copy R4_Model vessel
/-- The single preparation in species order B,Y,C. -/
@copy R4_Model fields
/-- All three coordinates are active. -/
@copy R4_Model active
/-- Only B diffuses. -/
@copy R4_Model moving
@copy R4_ModelNetwork src
/-- Product complexes. -/
@copy R4_ModelNetwork dst
/-- Paired rates at position x. -/
@copy R4_ModelNetwork rates
/-- Conserved charge. -/
@copy SharedTestsR total
/-- The fourth root of the shifted time. -/
@copy R4_Clock clock
end
end SpatialMemory.R4
namespace SpatialMemory.Strength.Six
open Set Filter Topology MeasureTheory
noncomputable section
@copy SharedTests inventory
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
@copy SharedTests HeatEstimate
/-- Five independent scaled concentrations. The sixth equals e+a after scaling. -/
@copy SharedTests Fields
/-- Mobile source in scaled variables. -/
@copy SixFlow Fields.forcing
/-- A common upper bound throughout the time interval. -/
@copy SixFlow Fields.bounded
@copy SixFlow Flow
@copy SixFlow LocalTheory
/-- Uniform polynomial errors for the five independent fields. -/
@copy SharedTests Decay
/-- A positive detailed-balanced state with the specified invariants. -/
@copy SixLimit Compatible
end
end SpatialMemory.Strength.Six
"""
RESULTS = r"""
section
open MeasureTheory Set Filter Topology SpatialMemory.Catalyst
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {γ k m : ℝ}
/-- Section 1. Under the Cycle identities with integrable lag weights, positive growth and heat minorization, a common core of positive measure and seed floor gives exponential pointwise and mean-square recovery for t ≥ 1. -/
theorem cycle_recovery {Ka Kb : HeatStep μ k m}
    {c₀ : Ω → ℝ} {a b : ℝ → Ω → ℝ} (h : Cycle Ka Kb γ c₀ a b)
    (hγ : 0 < γ) (hm : 0 < m) {G : Set Ω} (hG : MeasurableSet G)
    {g q : ℝ} (hg : 0 < g) (hq : 0 < q) (hvol : g ≤ μ.real G)
    (hcore : ∀ x ∈ G, q ≤ c₀ x) :
    ∀ t ≥ (1:ℝ),
      let r := Real.exp (-(q*m*g/2)*(t-1))
      (∀ x, |a t x - 1| ≤ r ∧ |b t x - 1| ≤ 2*r) ∧
      (∫ x, (a t x - 1)^2 ∂μ) ≤ r^2 ∧
      (∫ x, (b t x - 1)^2 ∂μ) ≤ (2*r)^2 := by
  exact Catalyst.cycle_recovery h hγ hm hG hg hq hvol hcore
/-- Section 1. For positive growth and measurable seeds in [0,1], every positive finite power of the support error converges in mean. -/
theorem moment_limit {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    {c : Ω → ℝ} (hc : Measurable c) (box : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => ∫ x, |logistic γ t (c x) -
      {z | 0 < c z}.indicator (fun _ => (1:ℝ)) x| ^ p ∂μ) atTop (𝓝 0) := by
  exact Catalyst.moment_limit hγ hp hc box
/-- Section 1. For positive growth and a fixed measurable support with positive mass outside the core, a measurable seed equal to one on the core can make the L¹ error divided by any prescribed positive envelope tending to zero diverge to infinity. -/
theorem arbitrarily_slow [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] [NullSingletonClass μ] {E G : Set Ω}
    (he : MeasurableSet E) (hg : MeasurableSet G) (hge : G ⊆ E)
    (hvol : 0 < μ (E \ G)) {γ : ℝ} (hγ : 0 < γ)
    {R : ℝ → ℝ} (hR : ∀ t : ℝ, 0 < R t) (hr : Tendsto R atTop (𝓝 0)) :
    ∃ c : Ω → ℝ, Measurable c ∧ (∀ x, c x ∈ Icc (0:ℝ) 1) ∧
      {x | 0 < c x} = E ∧ (∀ x ∈ G, c x = 1) ∧
      Tendsto (fun t => (∫ x, |logistic γ t (c x) - E.indicator (fun _ => (1:ℝ)) x| ∂μ)
        / R t) atTop atTop := by
  exact Catalyst.arbitrarily_slow he hg hge hvol hγ hR hr
end

section
open Selection Set Real MeasureTheory
variable {Ω P S E : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S] [Fintype E]
variable (D : Data Ω P S) (μ : Measure Ω)
variable {α β : E → S → ℕ} {A : P → Set S} {F : P → Set E}

/-- Entropy selection at fixed active lists, with the initial conserved
quantities represented by an arbitrary bounded positive compatible witness. -/
theorem select_equilibrium [IsProbabilityMeasure μ] (h : D.Realizes μ α β A F) (k : Ω → E → ℝ)
    (he : ∀ᵐ x ∂μ, ∀ e, k x e ≠ 0 → e ∈ F (D.cell x))
    (hb : ∀ᵐ x ∂μ, Balance α β (k x) D.r) :
    ∃ q, D.Target μ α β A F q ∧ (∃ C, ∀ x i, q x i ≤ C) ∧
      Integrable (fun x => entropy D.r (q x)) μ ∧
      (∀ᵐ x ∂μ, ∀ i ∉ A (D.cell x), q x i = D.r i) ∧
      (∀ᵐ x ∂μ, ∀ i, reaction α β (k x) (restrictActive (A (D.cell x)) (q x)) i = 0) ∧
      (∀ u, D.Target μ α β A F u → u =ᵐ[μ] q) ∧
      ∀ v, D.Compatible μ v → (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) →
        Integrable (fun x => entropy D.r (v x)) μ →
        Integrable (fun x => entropy (q x) (v x)) μ ∧
        (∫ x, entropy (q x) (v x) ∂μ) =
          (∫ x, entropy D.r (v x) ∂μ) - (∫ x, entropy D.r (q x) ∂μ) ∧
        (∫ x, entropy D.r (q x) ∂μ) ≤ ∫ x, entropy D.r (v x) ∂μ := by
  exact D.equilibrium μ h k he hb
end

section
open Selection Set MeasureTheory
variable {S E F Ω : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {α β : E → S → ℕ} {r : S → ℝ}
    {k : F → Ω → E → ℝ} {u G : F → ℝ → Ω → S → ℝ} {U B : ℝ}
/-- Equation (3). The regularized chain rule gives a uniform budget. On each closed window,
even from time zero, the dissipation is integrable in time and bounded in integral by the entropy drop. -/
theorem entropy_budget (H : EntropyEvolution μ α β r k u G U B)
    {P : F → Type*} [∀ f, Fintype (P f)] (D : ∀ f, Data Ω (P f) S)
    {A : ∀ f, P f → Set S} {R : ∀ f, P f → Set E} {q : F → Ω → S → ℝ}
    (hr : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t)) :
    Budget (totalH μ q u) (totalD μ α β r k u G) ∧
    ∀ f a b, 0 ≤ a → a ≤ b →
      IntegrableOn (totalD μ α β r k u G f) (Icc a b) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), Integrable
        (fun x => diss α β r (k f x) (u f t x) (G f t x)) μ) ∧
      totalH μ q u f b + (∫ t in Icc a b, totalD μ α β r k u G f t) ≤ totalH μ q u f a := by
  obtain ⟨bound,loss⟩ := H.budget D hr hD hq hu
  exact ⟨bound, fun f a b ha hab => ⟨(H.dissipation f ha hab).1, loss f a b ha hab⟩⟩
end

section
open Placement Set Filter Topology

/-- Theorem 6.1. For β > 0, 0 < h < 1 and N ≥ 1, the eigenvalues of positive Neumann modes lie between two attained extremes. Only the centered array attains the upper bound. -/
theorem placement_neumann_array {N : ℕ} {β h : ℝ} (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1) :
    ∃ lo hi : ℝ, (lo ∈ Ioo 0 β ∧ Placement.residual β h 1 lo = 0) ∧
      (hi ∈ Ioo 0 β ∧ Placement.residual β h (2*N) hi = 0) ∧
      (∃ L : Layout N h, L.EndPatch ∧ L.PositiveMode β lo) ∧
      (∃ L : Layout N h, L.Centered ∧ L.PositiveMode β hi) ∧
      (∀ L : Layout N h, L.PositiveMode β hi ↔ L.Centered) ∧
      (∀ L : Layout N h, ∀ t, L.PositiveMode β t → lo ≤ t ∧ t ≤ hi) := by
  exact Placement.neumann_array hn hb hh hu

/-- The characteristic equation has a unique root in the spectral interval. -/
theorem placement_root_exists {β h m : ℝ} (hb : 0 < β) (hh : 0 < h) (hu : h < 1) (hm : 0 < m) :
    ∃! x : ℝ, x ∈ Ioo 0 β ∧ Placement.residual β h m x = 0 := by
  exact Placement.root_exists hb hh hu hm

/-- Section 6.1. Attainability of a positive target rate is a single sign test. -/
theorem placement_neumann_design {N : ℕ} {β h t : ℝ} (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    (ht : 0 < t) :
    (∃ L : Layout N h, ∃ x, L.PositiveMode β x ∧ t ≤ x) ↔
      Placement.residual β h (2*N) t ≤ 0 := by
  exact Placement.neumann_design hn hb hh hu ht

/-- Section 6.1. Array rates increase strictly with the number of patches and converge to diluted loading. -/
theorem placement_optimal_sequence {β h : ℝ} (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → a n ∈ Ioo 0 β ∧ Placement.residual β h (2*n) (a n) = 0) :
    StrictMonoOn a (Ioi 0) ∧ Tendsto a atTop (𝓝 (β*h)) := by
  exact Placement.optimal_sequence hb hh hu ha

/-- Section 6.1. For 0 < h < 1, r > 0 and a root in (0,β), the finite subdivision correction has a uniform fourth-order remainder. The array has r = 2N. -/
theorem placement_correction {β h t r : ℝ} (hh : 0 < h) (hu : h < 1) (hr : 0 < r)
    (ht : t ∈ Ioo 0 β) (hz : Placement.residual β h r t = 0) :
    |t-β*h+(β*h)^2*(1-h)^2/(3*r^2)| ≤ 2*(β*h)^3/(9*r^4) := by
  exact Placement.correction hh hu hr ht hz
end

section ActivationTests
open MeasureTheory Set SpatialMemory SpatialMemory.Necessity SpatialMemory.Transfer
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {α β : E → S → ℕ} {k : Ω → E → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {D : F → Ω → Set E} {A B : F → Ω → Set S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : F → Set S} {U K : ℝ}

/-- Lemma 2.2. Finite-window activation is equivalent to the two seeding
conditions under the weak mass test and delayed lower comparison. -/
theorem seeding_iff (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hk : ∀ x e, k x e ∈ Icc (0:ℝ) K)
    (hu : ∀ f t, t ∈ Icc (0:ℝ) 1 → ∀ x i, u f t x i ∈ Icc (0:ℝ) U)
    (h : MassTest μ α β k D M u)
    (h₀ : ∀ f i, Measurable (fun x => u f 0 x i))
    (hs : ∀ f Z, MeasurableSet {x | Siphon (inputs α) (inputs β) (tagAt A D u 0 f x) Z})
    (hm : ∀ f x, M f ⊆ A f x)
    (hc : DelayedComparison μ α β k u M)
    (hkm : ∀ e, Measurable fun x => k x e)
    (hke : ∀ f x, ∀ e ∈ D f x, 0 < k x e)
    (he : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x) :
    Act μ A u ↔ SM μ (inputs α) (inputs β) A D u M ∧ SI μ (inputs α) (inputs β) A D u M := by
  exact Necessity.activation_iff hU hK hk hu h h₀ hs hm hc hkm hke he

/-- Lemma 5.2. A selected family of active pairs whose indicators pass
the two seeding tests suffices for restart under shifted comparison. -/
theorem selected_restart {a : ℝ} (ha : 0 < a)
    (ht : TightOn μ B u (Ici a))
    (hs : SM μ (inputs α) (inputs β) A D (marked B) M)
    (hi : SI μ (inputs α) (inputs β) A D (marked B) M)
    (hu : ∀ f t, a ≤ t → ∀ x i, 0 ≤ u f t x i)
    (hm : ∀ f x, M f ⊆ A f x)
    (he : ∀ f x, ∀ e ∈ D f x, inputs α e ⊆ A f x)
    (hc : DelayedComparison μ α β k (shifted a u) (M ∘ Prod.fst))
    (hkm : ∀ e, Measurable fun x => k x e)
    (hk : ∀ f x, ∀ e ∈ D f x, 0 < k x e)
    (hI : ∀ f J, Integrable (supplyAt (inputs α) (inputs β) (A ∘ Prod.fst) (D ∘ Prod.fst)
      (shifted a u) (M ∘ Prod.fst) f J) μ) :
    Tail μ A u := by
  exact Transfer.restart ha ht hs hi hu hm he
    (hc.propagate (rateTails_of_measurable hkm) (fun j => hk j.1)) hI

end ActivationTests

section LayeredTransfer
open MeasureTheory Set SpatialMemory SpatialMemory.Transfer
variable {V E Ω F L K : Type} [Fintype V] [Fintype E] [Fintype K] [MeasurableSpace Ω]

/-- Theorem 5.1. A scalar convex truncation inequality with integrable tested flux and high-order
heat comparison imply late tail control from activation for balanced layers. -/
theorem descending_orders (G : Layers V E L) [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : F → Ω → Set V} {u : F → ℝ → Ω → V → ℝ} {J : Ω → E → ℝ}
    (hn : ∀ i, 0 < G.order i) (hr : ∀ i, 0 < G.ref i)
    (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i)
    (hj : ∀ x e, 0 ≤ J x e) (hb : ∀ x, G.Balanced (J x))
    (ht : G.WeakTruncation μ J A u)
    (heat : HigherHeat μ A u G.order)
    (ha : Act μ A u) : Tail μ A u := by
  exact G.activation_to_tail hn hr hu hj hb ht heat ha

end LayeredTransfer

section
open Set MeasureTheory SpatialMemory.Restart
variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **Lemma 4.1.** For a weakly reversible network with positive rate bounds, a common floor for initial points in the positive box follows
from fixed-start permanence, uniformly over rate histories and finite horizons. -/
theorem uniform_restart {α β : E → S → ℕ} (hr : WeaklyReversible α β)
    (fixed : FixedStart α β) {lo hi : E → ℝ} (hl : ∀ e, 0 < lo e)
    (hle : ∀ e, lo e ≤ hi e) {δ U : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T →
      (∀ i, δ ≤ v 0 i) → (∀ t ∈ Icc 0 T, ∀ i, v t i ≤ U) → ∀ i, a ≤ v T i := by
  exact Restart.uniform_restart hr fixed hl hle hδ
variable {α β : E → S → ℕ} {U : ℝ}
    {M : F → Set S} {A : F → Ω → Set S} {D : F → Ω → Set E}
    {u : F → ℝ → Ω → S → ℝ} {k : Ω → E → ℝ}
/-- **Theorem 4.2.** With finite-window activation, unit-delay heat comparison
and fixed-start permanence on projected networks, mobile persistence is
equivalent to uniform late control of the active lower tails. -/
theorem persistence_iff (h : RestartData μ α β k A D u M U)
    (fixed : ∀ L I, Restart.FixedStart (Restart.project α L I) (Restart.project β L I))
    (ha : Act μ A u) : Pers μ M u ↔ Tail μ A u := by
  exact SpatialMemory.persistence_iff h fixed ha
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
theorem ambient_limit [Nonempty X]
    (hc : ∀ x : X, Continuous (fun r : ℝ => μ.real (Metric.ball x r)))
    (hp : ∀ x : X, ∀ r > 0, 0 < μ.real (Metric.ball x r))
    {D : Form H Y (Layout μ)} {β : ℝ} (E : Evolution D β)
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (inc : H →ₗᵢ[ℝ] A) (f : A) (flow : ℝ → Layout μ → A)
    (spectral : ∀ t ≥ 0, ∀ i, ∀ d : ℝ,
      (∀ y, inner ℝ (E.phi i) y = 0 → d * ‖y‖ ^ 2 ≤ D.a y y + β * ‖D.R i y‖ ^ 2) →
      let v := Real.exp (-(t * E.rate i)) * inner ℝ f (inc (E.phi i))
      inner ℝ (inc (E.phi i)) (flow t i) = v ∧
        ‖flow t i - v • inc (E.phi i)‖ ≤ ‖f‖ * Real.exp (-(t * d)))
    (g : ℕ → H) (ψ : ℕ → C(X,ℝ)) {j : ℕ} (J : 0 < j)
    (zero : ∀ k, inner ℝ D.w (g k) = 0)
    (start : ∀ x, D.a (g 1) x = inner ℝ f (inc x))
    (poisson : ∀ k x, 0 < k → D.a (g (k+1)) x = inner ℝ (g k) x)
    (volume : ∀ i, ‖D.R i D.w‖ ^ 2 = μ.real i.val)
    (average : ∀ i k, 0 < k →
      inner ℝ (D.R i (g k)) (D.R i D.w) = ∫ x in i.val, ψ k x ∂μ)
    (square : ∀ i k, 0 < k →
      ‖D.R i (g k)‖ ^ 2 = ∫ x in i.val, (ψ k x)^2 ∂μ)
    (early : ∀ k, 0 < k → k < j → ψ k = 0) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i : Layout μ, ‖flow t i‖) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * ‖ψ j‖)) := by
  exact Projection.ambient_limit hc hp E inc f flow spectral g ψ J zero start poisson volume average square early
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- The two components use the same inverse Neumann Laplacian with
different diffusion times. These are the projected Poisson iterates. -/
noncomputable def imbalance (G : V →ₗ[ℝ] V) (p q D E : ℝ) (a b : V) (n : ℕ) : V :=
  (p / D ^ n) • ((G ^ n) a) - (q / E ^ n) • ((G ^ n) b)
/-- **Corollary 7.1.** With injective G, positive weights and distinct positive diffusivities, nonzero initial data give a nonzero first or second coefficient. -/
theorem two_orders (G : V →ₗ[ℝ] V) (hg : Function.Injective G)
    {p q D E : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hne : D ≠ E) {a b : V} (hn : a ≠ 0 ∨ b ≠ 0) :
    imbalance G p q D E a b 1 ≠ 0 ∨ imbalance G p q D E a b 2 ≠ 0 := by
  exact Projection.two_orders G hg hp hq hD hE hne hn
/-- **Corollary 7.1.** With a common diffusivity, cancellation of the first Poisson
projection leaves pure heat flow. The hypotheses describe the two weak
equations in symmetric coordinates with diffusion tested on its positive-time domain. -/
theorem free_heat
    (G : H →ₗ[ℝ] H) (hg : Function.Injective G)
    {p q D β : ℝ} (hD : 0 < D) (B : 0 < β)
    (a b : H) (hz : imbalance G p q D D a b 1 = 0)
    (R : H →ₗ[ℝ] H) (hR : ∀ z, 0 ≤ inner ℝ z (R z))
    (A : H → H → ℝ) (dom : Set H)
    (hA : ∀ z ∈ dom, ∀ w ∈ dom, 0 ≤ A (z-w) z - A (z-w) w)
    (S : ℝ → H →ₗ[ℝ] H) (s0 : ∀ z, S 0 z = z)
    (sc : ∀ z, ContinuousOn (fun t => S t z) (Set.Ici 0))
    (heat : ∀ z t, 0 < t → ∃ v, HasDerivAt (fun τ => S τ z) v t ∧
      S t z ∈ dom ∧ ∀ y, inner ℝ y v = -D * A y (S t z))
    (u v : ℝ → H) (hu : ContinuousOn u (Set.Ici 0)) (hv : ContinuousOn v (Set.Ici 0))
    (u0 : u 0 = a) (v0 : v 0 = b)
    (sol : ∀ t, 0 < t → ∃ du dv, HasDerivAt u du t ∧ HasDerivAt v dv t ∧
      u t ∈ dom ∧ v t ∈ dom ∧ ∀ y, inner ℝ y du = -D * A y (u t) - β * p * inner ℝ y (R (p • u t - q • v t)) ∧
           inner ℝ y dv = -D * A y (v t) + β * q * inner ℝ y (R (p • u t - q • v t))) :
    ∀ t ≥ 0, u t = S t a ∧ v t = S t b := by
  exact Projection.free_heat G hg hD B a b hz R hR A dom hA S s0 sc heat u v hu hv u0 v0 sol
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
theorem emerging_charges (V : SpatialData μ α β r enabled mobile tag κ k q u G U K)
    (H : EntropyEvolution μ α β r k u G U K)
    {J : F → Type*} [∀ f, Fintype (J f)] (D : ∀ f, Data Ω (J f) S)
    {A : ∀ f, J f → Set S} {R : ∀ f, J f → Set E}
    (href : ∀ f, (D f).r = r) (hD : ∀ f, (D f).Realizes μ α β (A f) (R f))
    (hq : ∀ f, (D f).Target μ α β (A f) (R f) (q f))
    (hu : ∀ f t, 0 ≤ t → (D f).Compatible μ (u f t))
    (test : ∀ f t, 0 ≤ t → ∀ w : P → S → ℝ, (∀ p j, ∀ i ∈ mobile, w p i = w j i) →
      let flux := fun (a : ℝ) (x : Ω) => w (tag f x) ⬝ᵥ reaction α β (k f x) (u f a x)
      (∀ᵐ a ∂volume.restrict (Icc 0 t), Integrable (flux a) μ) ∧
      IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Icc 0 t) volume ∧
      (∫ x, w (tag f x) ⬝ᵥ (u f t x - q f x) ∂μ) - (∫ x, w (tag f x) ⬝ᵥ (u f 0 x - q f x) ∂μ) =
        ∫ a in Icc 0 t, ∫ x, flux a x ∂μ)
    (ht : Tail μ (fun _ _ => univ) u) :
    (Attracted (totalH μ q u) ↔ Emerg μ α β enabled mobile tag q u) ∧
    (Attracted (fun f t => ∫ x, ∑ i, |u f t x i - q f x i| ∂μ) ↔ Emerg μ α β enabled mobile tag q u) := by
  have h : Vessel μ α β r H.refPos enabled mobile tag κ k q u G U K :=
    ⟨V.Upos,V.Kpos,V.meas,V.rates,V.cap,V.onEdge,V.offEdge,V.box,V.grad,V.target,V.localCompat,V.poincare⟩
  refine criterion h H D href hD hq hu ?_ ht
  intro f t ht' w hw
  obtain ⟨_,_,hm⟩ := H.targets D href hD hq hu
  exact ⟨weighted_integrable (V.meas f) (hm f t ht').2.2.2.2 w, test f t ht' w hw⟩
end
section Structural
open SpatialMemory.Selection
open Set MeasureTheory Filter Topology SpatialMemory.Transfer SpatialMemory.Strength
/-- The sum on an immobile siphon is positive at time t ≥ 0 exactly when it is positive initially, under the box, continuity and resident ODE hypotheses. -/
theorem siphon_support {V E : Type} [Fintype V] [Fintype E] (S : Finset V) (α β : E → V → ℕ) (k : E → ℝ)
    (v : ℝ → V → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (siphon : ∀ e, k e ≠ 0 → (∃ i ∈ S, 0 < β e i) → ∃ i ∈ S, 0 < α e i)
    (box : ∀ t > 0, ∀ i, v t i ∈ Icc 0 B)
    (cont : ∀ i ∈ S, ContinuousOn (fun t => v t i) (Ici 0))
    (ode : ∀ t > 0, ∀ i ∈ S, HasDerivAt (fun r => v r i) (reaction α β k (v t) i) t)
    (t : ℝ) (ht : 0 ≤ t) :
    0 < ∑ i ∈ S, v t i ↔ 0 < ∑ i ∈ S, v 0 i := by
  exact siphonSupport S α β k v B hB siphon box cont ode t ht

/-- Given the energy inequality, variance and core bounds, any positive rate satisfying both displayed constraints gives exponential decay. -/
theorem core_decay {E : ℝ → ℝ} {a g d c P : ℝ} (hg : 0 < g) (_hd : 0 < d)
    (_hc : 0 < c) (_hp : 0 < P) (ha : 0 < a)
    (hdiff : a*((1+2/g)*P) ≤ d) (hcore : a*(2/g) ≤ c)
    (cont : ContinuousOn E (Ici 0))
    (energy : ∀ t > 0, ∃ D G V W J : ℝ, 0 ≤ G ∧ 0 ≤ J ∧ D ≤ -d*G-c*J ∧ HasDerivAt E D t ∧
      E t ≤ V + W ∧ V ≤ P*G ∧ g*W ≤ 2*V + 2*J) :
    ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-a*t) := by
  exact SpatialMemory.Strength.coreDecay hg _hd _hc _hp ha hdiff hcore cont energy
/-- With positive piece weights and nonnegative data, a strictly positive compatible array exists exactly when no nonzero nonnegative conservation law with common mobile weights is supported on the missing coordinates. -/
theorem spatial_siphon {P I : Type} [Fintype P] [Fintype I]
    (μ : P → ℝ) (M : Set I) (R : P → Submodule ℝ (I → ℝ)) (Z : Set (P × I))
    (hp : ∀ p, 0 < μ p) (u : P × I → ℝ) (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, u j = 0 ↔ j ∈ Z) :
    (¬ ∃ w : P × I → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j ∉ Z, w j = 0) ∧ (∃ j, 0 < w j) ∧
      (∀ p, ∀ v ∈ R p, ∑ i, w (p,i)*v i = 0) ∧ (∀ i ∈ M, ∀ p q, w (p,i) = w (q,i))) ↔
    ∃ q : P × I → ℝ, (∀ j, 0 < q j) ∧ ∃ r : P × I → ℝ, (∀ p, (fun i => r (p,i)) ∈ R p) ∧
      ∃ b : P × I → ℝ, ((∀ p i, i ∉ M → b (p,i) = 0) ∧ ∀ i, ∑ p, μ p*b (p,i) = 0) ∧ r+b = q-u := by
  have result := patternAlternative (R := R) (M := M) hp u hu hz
  simp only [patternSpace,Submodule.mem_sup] at result
  exact result
section Interval
open Set MeasureTheory SpatialMemory SpatialMemory.Selection SpatialMemory.R4
/-- Theorem 4.6. For 0 < A ≤ 10⁻³⁰ the constructed reflecting solution is positive for t > 0 on (0,1]. Its only mobile species vanishes uniformly as t grows despite activation and a positive compatible target. One rate pair vanishes at x = 0. -/
theorem interval_extinction {A : ℝ} (hA : 0 < A) (ha : A ≤ 1/10^30) :
    (∀ x, Balance src dst (rates (A^2) x) (fun _ => 1)) ∧
    (∀ i, Continuous (fun x => rates (A^2) x i) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, rates (A^2) x i ∈ Ioc (0:ℝ) 1000) ∧
    (∀ w, Invariant src dst univ univ w ↔ w 1 = w 0 / 2 ∧ w 2 = 4*w 0) ∧
    ∃ b y c : Field, Trajectory A b y c ∧
      (∀ t > 0, ∀ x ∈ Ioc (0:ℝ) 1, 0 < b t x ∧ 0 < y t x ∧ 0 < c t x) ∧
      (∀ t ≥ 0, total b y c t = total b y c 0) ∧
      (∃ q : Fin 3 → ℝ, (∀ i, 0 < q i) ∧ q 0 + q 1/2 + 4*q 2 = total b y c 0 ∧
        ∀ x, reaction src dst (rates (A^2) x) q = 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ≤ 2*A/(clock A t)^3) ∧
      Act vessel active (fields b y c) ∧ ¬ Pers vessel moving (fields b y c) := by
  exact SpatialMemory.R4.counterexample hA ha
end Interval
section ConstantRates
open Set Filter Topology MeasureTheory SpatialMemory.Strength.Six
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} {m n k : ℕ} {θ L H : ℝ}
/-- Theorem 4.7. Under the order and band hypotheses, for sufficiently large K and any predicate P satisfying LocalTheory, all sufficiently small A > 0 admit a global flow satisfying P and a positive compatible equilibrium. The scaled mobile field is O(t^(-3/4)) and the fields converge uniformly to a boundary state. For the classical interpretation P must enforce the mobile PDE and Neumann conditions and LocalTheory must hold for that choice. -/
theorem constant_extinction (ha : Continuous a) (ha' : ∀ x, a x ∈ Icc 0 1)
    (hk : 2 ≤ k) (hn : k+6 ≤ n) (hkm : 2*k ≤ 3*m)
    (hθ : 3*(k:ℝ)/4 ≤ θ) (hL : 3*(k:ℝ) ≤ L)
    {ρ : ℝ} (hρ : 0 < ρ)
    (law : ∀ᶠ h : ℝ in 𝓝[>] 0, ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h})
    (hH : 0 ≤ H) :
    ∀ᶠ K : ℝ in atTop, ∀ P : ℝ → Fields Ω → Prop, LocalTheory μ a m n k K L θ H P →
      ∀ᶠ A : ℝ in 𝓝[>] 0, Compatible μ a m n A ∧
        ∃ (u : Flow μ a m n k A K L θ H) (M D : ℝ), P A u.toFields ∧ 1 ≤ M ∧ 2 ≤ D ∧
          u.life = Ici 1 ∧ u.toFields.bounded u.life ∧ Decay u.toFields a M D := by
  exact SpatialMemory.Strength.Six.extinction ha ha' hk hn hkm hθ hL hρ law hH
end ConstantRates

/-- For the stated reaction cut, weak deficit test with integrable tested flux and heat comparison, activation implies late lower-tail control. -/
theorem ordered_cuts {Ω V F : Type} [MeasurableSpace Ω] [Fintype V] [Nonempty V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : F → Ω → Set V) [∀ f x, DecidablePred (· ∈ A f x)]
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) (r : V → ℝ)
    (R : Ω → (V → ℝ) → V → ℝ) (U : V → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (hu : ∀ f t, 0 < t → ∀ x i, u f t x i ∈ Icc 0 (U i))
    (cut : ∀ f x (v : V → ℝ), (∀ i, v i ∈ Icc 0 (U i)) →
      ∀ z ∈ Ioo (0:ℝ) 1,
      0 ≤ ∑ i, if i ∈ A f x ∧ v i < level r n z i then R x v i / n i else 0)
    (test : ∀ f z, z ∈ Ioo (0:ℝ) 1 →
      (∀ t, 0 < t → Integrable (fun x => shortfall r n z (A f x) (u f t x)) μ) ∧
      ∀ s t, 0 < s → s ≤ t →
        let flux := fun (a : ℝ) (x : Ω) => ∑ i,
          if i ∈ A f x ∧ u f a x i < level r n z i then R x (u f a x) i / n i else 0
        (∀ᵐ a ∂volume.restrict (Ioc s t), Integrable (flux a) μ) ∧
        IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Ioc s t) volume ∧
        budget μ r n z (A f) (u f t) - budget μ r n z (A f) (u f s) ≤
          -(∫ a in Ioc s t, ∫ x, flux a x ∂μ))
    (heat : HigherHeat μ A u n) (ha : Act μ A u) :
    Tail μ A u := by
  exact SpatialMemory.Strength.orderedCuts μ A u n r R U hn hr hu cut test heat ha
open scoped InnerProductSpace
/-- For uniformly bounded measurable finite-dimensional fields on the stated atomless probability space, the uniform joint distance estimate is equivalent to an almost-everywhere resident gap and an integrated mobile gap after orthogonal elimination. -/
theorem matrix_criterion {Ω X Y Z ι : Type}
    [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [Measure.OuterRegular μ]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]
    (F : ι → Ω → X →ₗ[ℝ] Z) (N : ι → Ω → Y →ₗ[ℝ] Z) (B : ℝ) (hB : 0 ≤ B)
    (mF : ∀ i b, Measurable (fun x => F i x b))
    (mN : ∀ i (y : Ω → Y), Measurable y → Measurable (fun x => N i x (y x)))
    (bF : ∀ i x b, ‖F i x b‖ ≤ B*‖b‖)
    (bN : ∀ i x y, ‖N i x y‖ ≤ B*‖y‖) :
    (∃ C : ℝ, 0 < C ∧ ∀ i (b : X) (y : Ω → Y), Measurable y →
      (∃ M : ℝ, ∀ x, ‖y x‖ ≤ M) →
      ∃ (d : X) (w : Ω → Y), Measurable w ∧ (∀ᵐ x ∂μ, F i x d+N i x (w x) = 0) ∧
        Integrable (fun x => ‖y x-w x‖^2) μ ∧
        ‖b-d‖^2 + (∫ x, ‖y x-w x‖^2 ∂μ) ≤ C*∫ x, ‖F i x b+N i x (y x)‖^2 ∂μ) ↔
    (∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ i,
      (∀ᵐ x ∂μ, ∀ y ∈ (LinearMap.ker (N i x))ᗮ, ‖y‖^2 ≤ s*‖N i x y‖^2) ∧
      ∀ b, (∀ c, (∀ᵐ x ∂μ, F i x c ∈ LinearMap.range (N i x)) → inner ℝ b c = 0) →
        ‖b‖^2 ≤ g * ∫ x, ‖(LinearMap.range (N i x))ᗮ.starProjection (F i x b)‖^2 ∂μ) := by
  exact SpatialMemory.Strength.Resident.uniform_public μ F N B hB mF mN bF bN

/-- The cell and gradient estimates yield a global bound on the quadratic energy. -/
theorem subdivision {H E L D G X Y : ℝ} (hd : 0 < D) (hl : 0 ≤ L)
    (_hg : 0 ≤ G) (hy : 0 ≤ Y) (h : H + D/2*G^2 ≤ E + L*X*Y)
    (hx : X ≤ 2) {ell : ℝ} (_he : 0 ≤ ell) (hp : Y ≤ ell*G) :
    H-E ≤ 2*L^2*ell^2/D := by
  exact SpatialMemory.Strength.subdivision hd hl _hg hy h hx _he hp
/-- Vanishing successive powers at distinct diffusivity parameters force all grouped coefficients to vanish. -/
theorem grouped_cancellation {n : ℕ} {X : Type} (d : Fin n → ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < d i) (g : Fin n → X → ℝ)
    (h : ∀ k : Fin n, ∀ x, ∑ i, g i x / d i ^ (k.val+1) = 0) :
    ∀ i x, g i x = 0 := by
  exact SpatialMemory.Strength.groupedCancellation d hd hp g h
/-- Iterating the recurrence through j earlier cancellations leaves the terminal coefficient and the jth projection. -/
theorem projection_step {lam : ℝ} {j : ℕ} {a q : ℕ → ℝ}
    (step : ∀ k < j+1, a k = lam*a (k+1) - q k)
    (cancel : ∀ k < j, q k = 0) :
    a 0 = lam^(j+1)*a (j+1)-lam^j*q j := by
  exact SpatialMemory.Strength.projectionStep step cancel
/-- Uniform approximation by integrable patch averages, a positive scale attaining the global peak and a localizing path determine the limiting scaled supremum. -/
theorem layout_limit {X I Y : Type} [MeasurableSpace X] [Nonempty I]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (h : I → ℝ) (j : ℕ) (H : ℝ → X → Y) (err : ℝ → I → ℝ)
    (τ : ℝ) (x₀ : X) (path : ℝ → I)
    (pos : ∀ i, 0 < h i) (ht : 0 < τ)
    (peak : ∀ s > 0, ∀ x, ‖H s x‖ ≤ ‖H τ x₀‖)
    (mass : ∀ᶠ t in atTop, t*h (path t) = τ)
    (localize : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      ∀ᵐ x ∂ν (path t), ‖H τ x-H τ x₀‖ ≤ ε)
    (integrable : ∀ s > 0, ∀ i, Integrable (H s) (ν i))
    (est : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ i,
      |t^j*err t i - ‖∫ x, H (t*h i) x ∂ν i‖| ≤ ε) :
    Tendsto (fun t => t^j * ⨆ i, err t i) atTop (𝓝 ‖H τ x₀‖) := by
  exact SpatialMemory.Strength.layoutLimit ν h j H err τ x₀ path pos ht peak mass localize integrable est
end Structural
"""

COPY = re.compile(r"^@copy +(\w+) +([\w.']+) *$", re.M)
DECL = re.compile(r"^(?:(?:noncomputable|private|protected|partial) )*(?:def|abbrev|structure|inductive|class) +([\w.']+)\b", re.M)
THEOREM = re.compile(r"^theorem +([\w']+)\b", re.M)
PROOF = re.compile(r":= by[ \t]*\n((?:[ \t]+[^\n]*\n|\n)+)")
DOC = re.compile(r"/--((?:(?!-/).)*)-/$", re.S)
IMPORT = "module\n\npublic import Mathlib\n"


def copy_decl(module, name, supply_doc=False):
    # Disambiguate the two inventory functions by their namespaces.
    if module in ("SharedTestsR", "SharedTestsN"):
        ns = "R4" if module == "SharedTestsR" else "Necessity"
        src = (ROOT / "SpatialMemory/SharedTests.lean").read_text(encoding="utf-8")
        src = src.split("namespace SpatialMemory." + ns + "\n", 1)[1].split("end SpatialMemory." + ns, 1)[0]
    else:
        src = (ROOT / ("R4" if module.startswith("R4_") else "SpatialMemory") / (module.removeprefix("R4_") + ".lean")).read_text(encoding="utf-8")
    matches = [m for m in DECL.finditer(src) if m[1] == name]
    if len(matches) != 1:
        raise ValueError(f"{module}.{name}: found {len(matches)} definitions")
    start = matches[0].start()
    rest = src[start:]
    stop = re.search(r"\n(?=\S)", rest)
    body = rest[:stop.start() if stop else None].rstrip()
    before = src[:start].rstrip()
    doc = DOC.search(before)
    if not doc and not supply_doc:
        raise ValueError(f"Supply a docstring before @copy {module} {name}")
    if doc:
        before = before[:doc.start()].rstrip()
    prelude = []
    while before:
        tail = before.splitlines()[-1]
        if not (tail.startswith("open ") and tail.endswith(" in")):
            break
        prelude.insert(0, tail)
        before = before[:-len(tail)].rstrip()
    if not supply_doc:
        prelude.append("/-- " + doc[1].strip() + " -/")
    return "\n".join([*prelude, body])


def definitions():
    def at(m):
        manual = DOC.search(DEFINITIONS[:m.start()].rstrip())
        replacement = copy_decl(m[1], m[2], bool(manual))
        if manual and replacement.startswith("open "):
            raise ValueError("Keep library doc on scoped definition: " + m[0])
        return replacement
    result = COPY.sub(at, DEFINITIONS).strip()
    if "@copy" in result:
        raise ValueError("Invalid @copy instruction")
    if THEOREM.search(result):
        raise ValueError("Theorems belong in RESULTS")
    result = re.sub(r'/--.*?-/', lambda m: textwrap.fill(' '.join(m[0].split()), width=185, break_on_hyphens=False, break_long_words=False), result, flags=re.S)
    return re.sub(r"\n\n(?=namespace |end|section|open |variable )", "\n", result)


def records(text):
    """Top-level theorem wrappers; their proofs are indented Lean blocks."""
    matches = list(THEOREM.finditer(text))
    if not matches:
        raise ValueError("No theorem wrappers")
    seen = set()
    for n, m in enumerate(matches):
        if m[1] in seen:
            raise ValueError("Duplicate wrapper " + m[1])
        seen.add(m[1])
        doc = DOC.search(text[:m.start()].rstrip())
        if not doc or not doc[1].strip() or doc[1].endswith("\n"):
            raise ValueError("Expected a /-- docstring -/ above " + m[1])
        end = matches[n + 1].start() if n + 1 < len(matches) else len(text)
        proof = PROOF.search(text, m.end(), end)
        if not proof or not proof[1].strip():
            raise ValueError("Missing indented proof after := by for " + m[1])
        yield m[1], text[m.start():proof.start(1)], proof.span(1), doc[1].strip()


def wrappers(solution):
    text = re.sub(r"\n\n+", "\n", RESULTS.strip()) + "\n"
    if re.search(r"^(?:namespace|import|public import|module)\b", text, re.M):
        raise ValueError("Use sections within RESULTS, not nested namespaces")
    def pack(m):
        out=[]
        for line in m[0].splitlines():
            # Preserve the indentation of the flux binding and its body.
            if line.lstrip().startswith(("let flux :=", "if i ∈ A f x ∧ u f a", "(∀ᵐ a ∂volume.restrict")):
                out.append(line)
            elif out and len(out[-1])+len(line)<171 and '--' not in line and not out[-1].endswith(' by'):
                out[-1]+=' '+line.strip()
            else:
                out.append(line)
        return '\n'.join(out)
    text=re.sub(r'^theorem .*? := by$',pack,text,flags=re.M|re.S)
    for _, _, (a, b), _ in reversed(list(records(text))):
        if not solution:
            text = text[:a] + "  sorry\n" + text[b:]
    return "namespace " + NS + "\n\n" + text.rstrip() + "\n\nend " + NS + "\n"


def generate(solution=False):
    if not HEADER.strip() or not DEFINITIONS.strip():
        raise ValueError("Missing article sources")
    text = IMPORT + ("public import SpatialMemory\n" if solution else "")
    text += "\n@[expose] public section\n\n/-!\n" + HEADER.strip() + "\n-/\n\n"
    if not solution:
        text += definitions() + "\n\n"
    return text + wrappers(solution)


def write(name, text):
    if any(s != s.rstrip() for s in text.splitlines()):
        raise ValueError("Trailing whitespace in " + name)
    (ROOT / name).write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    src = generate()
    write("Challenge.lean", src)
    print(f"Challenge: {len(src.splitlines())} lines, {len(src.encode())} bytes")
