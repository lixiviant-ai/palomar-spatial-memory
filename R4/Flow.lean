module
public import R4.FlowForce
public import R4.KineticsTime
public import R4.Weighted

@[expose] public section
namespace SpatialMemory.R4
open Set Real
noncomputable section

variable {heat : Field → Field} {A : ℝ}

def stepFlow (A : ℝ) (heat : Field → Field) (f : X) : X :=
  ![fun t x => heat (forcing (FB A) f) t x + A/2,
    cum (forcing (FY A) f),
    fun t x => A^2*x^3 + cum (forcing (FC A) f) t x]

theorem stepFlow_cont (A : ℝ) (hh : HeatSolver heat) (f : X) (h : Paths f) :
    Paths (stepFlow A heat f) := by
  intro i
  fin_cases i
  · exact (solver_cont hh (h.bforce A)).add continuousOn_const
  · exact cum_cont (h.yforce A)
  · have p : OnStrip (fun _ x => A^2*x^3) := by
      unfold OnStrip Function.uncurry
      fun_prop
    exact p.add (cum_cont (h.cforce A))

theorem solver_lip (hh : HeatSolver heat) {f g : Field} (hf : OnStrip f) (hg : OnStrip g)
    {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |f t x - g t x| ≤ 20000*(D*exp (40000*t))) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |heat f t x - heat g t x| ≤ D/2*exp (40000*t) := by
  intro t ht x hx
  have u := hh _ hf T hT
  have v := hh _ hg T hT
  rw [abs_le,neg_le]
  refine ⟨?_,(u.diff v).upper_exp hD
    (fun t ht x hx => (le_abs_self _).trans (h t ht x hx)) t ht x hx⟩
  rw [neg_sub]
  apply (v.diff u).upper_exp hD _ t ht x hx
  intro s hs z hz
  rw [← neg_sub]
  exact (neg_le_abs _).trans (h s hs z hz)

theorem stepFlow_contract (hA : 0 < A) (ha : A ≤ 1) (hh : HeatSolver heat) :
    PicardStep 40000 (stepFlow A heat) := by
  intro f g hf hg T D hT hD h i t ht x hx
  fin_cases i
  · change |heat (forcing (FB A) f) t x + A/2 - (heat (forcing (FB A) g) t x + A/2)| ≤ _
    rw [add_sub_add_right_eq_sub]
    exact solver_lip hh (hf.bforce A) (hg.bforce A) hT hD
      (fun s hs z hz => FB_lip hA ha hz (h 0 s hs z hz) (h 1 s hs z hz) (h 2 s hs z hz))
      t ht x hx
  · exact cum_lip (hf.yforce A) (hg.yforce A) hD (T := T)
      (fun s hs z hz => FY_lip hA ha hz (h 0 s hs z hz) (h 1 s hs z hz) (h 2 s hs z hz))
      t ht x hx
  · change |A^2*x^3 + cum (forcing (FC A) f) t x - (A^2*x^3 + cum (forcing (FC A) g) t x)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact cum_lip (hf.cforce A) (hg.cforce A) hD (T := T)
      (fun s hs z hz => FC_lip hA ha hz (h 0 s hs z hz) (h 1 s hs z hz) (h 2 s hs z hz))
      t ht x hx

/-- A global clipped solution on the reflecting interval from an inhomogeneous
zero-initial Neumann solver. The nonlinear reaction terms have a common
Lipschitz constant in the clipped fields, independently of time. -/
theorem flow (hA : 0 < A) (ha : A ≤ 1) (heat : Field → Field) (hh : HeatSolver heat) :
    ∃ b y c : Field, OnStrip b ∧ OnStrip y ∧ OnStrip c ∧
      OnStrip (fun t x => FB A x (b t x) (y t x) (c t x)) ∧
      ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1,
        b t x = heat (fun r v => FB A v (b r v) (y r v) (c r v)) t x + A/2 ∧
        y t x = cum (fun r v => FY A v (b r v) (y r v) (c r v)) t x ∧
        c t x = A^2*x^3 + cum (fun r v => FC A v (b r v) (y r v) (c r v)) t x := by
  obtain ⟨f,hf,h⟩ := picard (L := 40000) (by norm_num) _
    (stepFlow_cont A hh) (stepFlow_contract hA ha hh)
  exact ⟨f 0,f 1,f 2,hf 0,hf 1,hf 2,hf.bforce A,fun t ht x hx =>
    ⟨(h 0 t ht x hx).symm,(h 1 t ht x hx).symm,(h 2 t ht x hx).symm⟩⟩

end
end SpatialMemory.R4
