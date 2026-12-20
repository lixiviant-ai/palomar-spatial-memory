module
public import R4.Mild
public import R4.Kinetics

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {T A : ℝ} {b y c : Field}

theorem mobile_positive (hA : 0 < A) (ha : A ≤ 1)
    (hm : Mild T (fun t x => b t x - A/2) (fun t x => FB A x (b t x) (y t x) (c t x)))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < b t x := by
  let L := fun s : ℝ => A/4 * exp (-20001*s)
  have hp (s : ℝ) : 0 < L s := by unfold L; positivity
  have H : Test T (fun s _ => A/2-L s) (fun s _ => 20001*L s) := by
    apply uniform_test (by unfold L; fun_prop)
    intro s _
    have hd := (((hasDerivAt_id' s).const_mul (-20001:ℝ)).exp.const_mul (A/4)).const_sub (A/2)
    unfold L
    convert hd using 1
    ring
  have h := (zero_mild T).diff hm
  have hh := h.below H (by unfold Cont Function.uncurry L; fun_prop)
    (fun _ _ => by simp [L]; linarith) (by
      intro s hs z hz hz'

      rcases le_total (b s z) 0 with hb|hb
      · linarith only [FB_low A z (b s z) (y s z) (c s z) hb,hp s]
      · linarith only [FB_floor (c := c s z) (y := y s z) hA ha hz hb,hz',hp s]) t ht x hx

  linarith [hp t]

theorem mobile_upper (ha : A ≤ 1)
    (hm : Mild T (fun t x => b t x - A/2) (fun t x => FB A x (b t x) (y t x) (c t x)))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    b t x ≤ 1 := by
  by_contra! hb
  let d := (b t x-1)/(t+1)
  have ht0 := ht.1
  have hd : 0 < d := by unfold d; exact div_pos (by linarith) (by linarith)
  have H : Test T (fun s _ => 1-A/2+d*s) (fun _ _ => d) := by
    apply uniform_test (by fun_prop)
    intro s _
    simpa using ((hasDerivAt_id' s).const_mul d).const_add (1-A/2)
  have hh := hm.below H continuousOn_const (fun _ _ => by linarith) (by
    intro s hs z hz hz'
    exact lt_of_le_of_lt (FB_high _ _ _ _ _ (by nlinarith [hs.1])) hd) t ht x hx
  have he : d*(t+1) = b t x-1 := div_mul_cancel₀ _ (by linarith)
  nlinarith

end
end SpatialMemory.R4
