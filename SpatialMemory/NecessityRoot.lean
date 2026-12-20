module

public import SpatialMemory.NecessityTests

@[expose] public section

namespace SpatialMemory.Necessity

open MeasureTheory Set
noncomputable section

variable {Ω S E F : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype E]
    {α β : E → S → ℕ} {k : Ω → E → ℝ} {u : F → ℝ → Ω → S → ℝ}
    {D : F → Ω → Set E} {A : F → Ω → Set S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : F → Set S} {U K : ℝ}

/-- Lemma 2.2. For varying active supports, finite-window activation is
equivalent to both seeding tests under lower comparison and upper mass testing. -/
theorem activation_iff (hU : 1 ≤ U) (hK : 0 ≤ K)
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
  have hdata : SiteData (inputs α) (inputs β) A D u :=
    ⟨h₀,hs,fun f x i => (hu f 0 (by simp) x i).1⟩
  exact ⟨fun ha => ⟨necessary_sm hU hK hk hu h hdata hm ha,
    necessary_si hU hK hk hu h hdata ha⟩,
    fun hi => hc.activation hkm hke hm he hdata.nonneg hi.1 hi.2⟩

end
end SpatialMemory.Necessity

