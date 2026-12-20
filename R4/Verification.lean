module
public import R4.Counterexample
public import R4.Duhamel

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

open Selection

/-- Recover the integral equation for the network itself from the
differential equations and uniform graph approximation. -/
theorem Trajectory.network {A : ℝ} {b y c : Field} (h : Trajectory A b y c) :
    (∀ T > 0, Duhamel T (fun t x => b t x - A/2)
      (fun t x => reaction src dst (rates (A^2) x) ![b t x,y t x,c t x] 0)) ∧
    ∀ t > 0, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun r => y r x)
        (reaction src dst (rates (A^2) x) ![b t x,y t x,c t x] 1) t ∧
      HasDerivAt (fun r => c r x)
        (reaction src dst (rates (A^2) x) ![b t x,y t x,c t x] 2) t := by
  constructor
  · intro T ht
    simp only [network_reaction]
    exact (h.mobile T ht).duhamel ht
  · intro t ht x hx
    rw [network_reaction]
    exact ⟨h.store t ht x hx,h.catalyst t ht x hx⟩

#print axioms counterexample
#print axioms persistence_false
#print axioms Trajectory.network

end
end SpatialMemory.R4
