module
public import R4.Picard
public import R4.KineticsLip

@[expose] public section
namespace SpatialMemory.R4
open Set Real
noncomputable section

abbrev OnStrip (v : Field) :=
  ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ Icc 0 1)

abbrev Source := ℝ → ℝ → ℝ → ℝ → ℝ

def forcing (R : Source) (f : X) : Field :=
  fun t x => R x (f 0 t x) (f 1 t x) (f 2 t x)

theorem Paths.force {f : X} (h : Paths f) {R : Source}
    (hr : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    OnStrip (forcing R f) :=
  hr.comp_continuousOn (continuousOn_snd.prodMk ((h 0).prodMk ((h 1).prodMk (h 2))))

theorem Paths.bforce {f : X} (h : Paths f) (A : ℝ) : OnStrip (forcing (FB A) f) :=
  h.force (by unfold FB clip; fun_prop)

theorem Paths.yforce {f : X} (h : Paths f) (A : ℝ) : OnStrip (forcing (FY A) f) :=
  h.force (by unfold FY clip; fun_prop)

theorem Paths.cforce {f : X} (h : Paths f) (A : ℝ) : OnStrip (forcing (FC A) f) :=
  h.force (by unfold FC clip; fun_prop)

abbrev HeatSolver (heat : Field → Field) :=
  ∀ f, OnStrip f → ∀ T : ℝ, 0 < T → Mild T (heat f) f

theorem solver_cont {heat : Field → Field} (h : HeatSolver heat)
    {f : Field} (hf : OnStrip f) : OnStrip (heat f) := by
  let v : X := fun _ => heat f
  have cv : Paths v := Paths.of_slabs fun T ht _ => (h f hf T ht).1
  exact cv 0

end
end SpatialMemory.R4
