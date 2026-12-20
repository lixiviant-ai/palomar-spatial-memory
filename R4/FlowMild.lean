module
public import R4.Flow

@[expose] public section
namespace SpatialMemory.R4
open Set Real
noncomputable section

theorem flow_mild {A : ℝ} (hA : 0 < A) (ha : A ≤ 1) (heat : Field → Field)
    (hh : HeatSolver heat) :
    ∃ b y c : Field, OnStrip b ∧ OnStrip y ∧ OnStrip c ∧
      OnStrip (fun t x => FB A x (b t x) (y t x) (c t x)) ∧
      (∀ T > 0, Mild T (fun t x => b t x - A/2) (fun t x => FB A x (b t x) (y t x) (c t x))) ∧
      ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1,
        y t x = cum (fun r v => FY A v (b r v) (y r v) (c r v)) t x ∧
        c t x = A^2*x^3 + cum (fun r v => FC A v (b r v) (y r v) (c r v)) t x := by
  obtain ⟨b,y,c,hb,hy,hc,hf,h⟩ := flow hA ha heat hh
  refine ⟨b,y,c,hb,hy,hc,hf,?_,fun t ht x hx => (h t ht x hx).2⟩
  intro T hT
  let f := fun t x => FB A x (b t x) (y t x) (c t x)
  have hu := hh f hf T hT
  have eq (t) (ht : t ∈ Icc (0:ℝ) T) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      b t x - A/2 = heat f t x := sub_eq_of_eq_add (h t ht.1 x hx).1
  refine ⟨hu.1.congr (fun p hp => eq p.1 hp.1 p.2 hp.2),hu.2.1,?_⟩
  intro δ hd
  obtain ⟨w,g,hw,he⟩ := hu.2.2 δ hd
  refine ⟨w,g,hw,?_⟩
  intro t ht x hx
  dsimp only
  rw [eq t ht x hx]
  exact he t ht x hx

end
end SpatialMemory.R4
