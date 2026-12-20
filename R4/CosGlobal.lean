module

public import R4.CosLimit
public import R4.Weighted

@[expose] public section
namespace SpatialMemory.R4
open Real Set MeasureTheory
noncomputable section

variable {T : ℝ} {u f : Field}

private theorem heat_eq {v : Field} (hu : Mild T u f) (hv : Mild T v f)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u t x = v t x := by
  have h1 := (hu.diff hv).upper_exp (D := 0) le_rfl (by simp) t ht x hx
  have h2 := (hv.diff hu).upper_exp (D := 0) le_rfl (by simp) t ht x hx
  linarith

theorem Mild.moment (hu : Mild T u f) (hT : 0 < T) : Moment T u f := by
  obtain ⟨v,hv,hm⟩ := mild_exists hT hu.2.1
  intro t ht
  rw [← hm t ht]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  intro x hx
  exact heat_eq hu hv t ht x hx

open Classical in
def heat (f : Field) : Field :=
  fun t x =>
    if h : 0 < t+1 ∧ Cont (t+1) f then
      (Classical.choose (mild_exists h.1 h.2)) t x
    else 0

theorem heat_mild {f : Field}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    Mild T (heat f) f ∧ Moment T (heat f) f := by
  have hc (S) : Cont S f := hf.mono fun _ hp => ⟨hp.1.1,hp.2⟩
  obtain ⟨v,hv,_⟩ := mild_exists hT (hc T)
  have heq (t) (ht : t ∈ Icc (0:ℝ) T) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      heat f t x = v t x := by
    have h : 0 < t+1 ∧ Cont (t+1) f := ⟨by linarith [ht.1],hc _⟩
    unfold heat
    rw [dite_eq_left h]
    have hsol := (Classical.choose_spec (mild_exists h.1 h.2)).1
    exact heat_eq (hsol.mono (show t ≤ t+1 by linarith)) (hv.mono ht.2) t ⟨ht.1,le_rfl⟩ x hx
  have h : Mild T (heat f) f := by
    refine ⟨hv.1.congr (fun p hp => heq p.1 hp.1 p.2 hp.2),hc T,?_⟩
    intro δ hd
    obtain ⟨w,g,hw,he⟩ := hv.2.2 δ hd
    refine ⟨w,g,hw,?_⟩
    intro t ht x hx
    rw [heq _ ht _ hx]
    exact he t ht x hx
  exact ⟨h,h.moment hT⟩

end
end SpatialMemory.R4
