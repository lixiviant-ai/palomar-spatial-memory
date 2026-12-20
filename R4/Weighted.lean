module
public import R4.Mild

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {T : ℝ} {u v f g : Field}

theorem Mild.upper_exp (hu : Mild T u f) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, f t x ≤ 20000*(D*exp (40000*t)))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    u t x ≤ D/2 * exp (40000*t) := by
  have H (δ : ℝ) (hp : 0 < δ) : u t x ≤ (D+δ)/2 * exp (40000*t) := by
    have hv : Test T (fun t _ => (D+δ)/2 * exp (40000*t))
        (fun t _ => 20000*((D+δ)*exp (40000*t))) := by
      apply uniform_test (by fun_prop)
      intro s _
      convert (((hasDerivAt_id' s).const_mul (40000:ℝ)).exp.const_mul ((D+δ)/2)) using 1
      ring
    refine (hu.below hv ?_ (fun _ _ => by positivity) ?_ t ht x hx).le
    · unfold Cont Function.uncurry
      fun_prop
    · intro s hs z hz _
      exact (h s ⟨hs.1.le,hs.2⟩ z hz).trans_lt (by gcongr; linarith)
  have hc : Continuous (fun δ => (D+δ)/2*exp (40000*t)) := by fun_prop
  simpa using ge_of_tendsto ((hc.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono H)

end
end SpatialMemory.R4
