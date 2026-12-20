module

public import SpatialMemory.Strengthened

@[expose] public section
open Filter Topology Real Set MeasureTheory
noncomputable section
namespace SpatialMemory.Strength.Membrane

/-- X is the disjoint union of the reaction strata and edge labels,
equipped with physical measures. The test uses each scalar flux once.
A weight belongs to the diffusion kernel precisely when it is constant
on each transported connected component. Its resident part is arbitrary.
The reaction test then reads those constants through the incidence map. -/
theorem conservation {X A B Y : Type} [MeasurableSpace X]
    (μ : Measure X) (diff : A → A → ℝ) (lift : B → Y → A)
    (read : A → X → ℝ) (incident : B → Y → X → ℝ)
    (kernel : ∀ a, diff a a = 0 → ∃ b y, a = lift b y)
    (constant : ∀ b y z, diff (lift b y) z = 0)
    (restriction : ∀ b y, read (lift b y) =ᵐ[μ] incident b y)
    (a : A) (square : Integrable (fun x => read a x * read a x) μ) :
    ((∀ z, diff a z = 0) ∧
      (∀ q : X → ℝ, Integrable (fun x => q x * read a x) μ →
        (∫ x, q x * read a x ∂μ) = 0)) ↔
    ∃ b y, a = lift b y ∧ (∀ᵐ x ∂μ, incident b y x = 0) := by
  constructor
  · rintro ⟨hd,hr⟩
    obtain ⟨b,y,eq⟩ := kernel a (hd a)
    have nn : 0 ≤ᵐ[μ] fun x => read a x * read a x :=
      ae_of_all _ fun x => mul_self_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae nn square).mp (hr (read a) square)
    refine ⟨b,y,eq,?_⟩
    subst a
    filter_upwards [restriction b y,hz] with x hx h
    rw [← hx]
    exact mul_self_eq_zero.mp h
  · rintro ⟨b,y,rfl,h⟩
    refine ⟨constant b y,fun q _ => ?_⟩
    have he : (fun x => q x * read (lift b y) x) =ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [restriction b y,h] with x hx hz
      rw [hx,hz,mul_zero]
    rw [integral_congr_ae he,integral_zero]

/-- Poincaré and the trace inequality bound the discrepancy in the
reaction norm. p is the square root of the Poincaré constant. -/
theorem traceBound {r z p t d : ℝ}
    (_hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (poincare : z ≤ p*d)
    (trace : r ≤ t*√(z^2+d^2)) :
    r ≤ t*√(1+p^2)*d := by
  apply trace.trans
  rw [mul_assoc]
  have eq : √(1+p^2)*d = √((1+p^2)*d^2) := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hd]
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ ht
  apply Real.sqrt_le_sqrt
  nlinarith only [pow_le_pow_left₀ hz poincare 2]


variable {A B Y Z : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The state and reaction norms can use different volume and area
measures. C and I lift mobile constants and resident fields into the
state space. F and N evaluate them once on each reaction stratum. -/
theorem distance
    (C : B →L[ℝ] A) (I : Y →L[ℝ] A) (F : B →L[ℝ] Z) (N : Y →L[ℝ] Z)
    (s g : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (resident : ∀ y, ∃ z, N z = 0 ∧ ‖y-z‖ ≤ s * ‖N y‖)
    (mobile : ∀ x y, ∃ b w, F b + N w = 0 ∧ ‖x-b‖ ≤ g*‖F x + N y‖)
    (v : A) (m : B) (y : Y) (R : Z)
    (p t d : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (poincare : ‖v-(C m+I y)‖ ≤ p*d)
    (trace : ‖R-(F m+N y)‖ ≤ t*√(‖v-(C m+I y)‖^2+d^2)) :
    ∃ b w, F b + N w = 0 ∧ ‖v-(C b+I w)‖ ≤
      p*d + (‖C‖+‖I‖)*((g+s*(1+‖F‖*g))*(‖R‖+t*√(1+p^2)*d)) := by
  have step := traceBound hp ht hd (norm_nonneg _) poincare trace
  have obs : ‖F m+N y‖ ≤ ‖R‖ + t*√(1+p^2)*d := by
    rw [norm_sub_rev] at step
    apply le_trans _ (add_le_add le_rfl step)
    simpa only [add_sub_cancel] using norm_add_le R ((F m+N y)-R)
  obtain ⟨b,w,hb,h⟩ := twoBlocks F N s g hs hg resident mobile m y
  refine ⟨b,w,hb,?_⟩
  have lift : ‖(C m+I y)-(C b+I w)‖ ≤ (‖C‖+‖I‖)*(‖m-b‖+‖y-w‖) := by
    rw [show (C m+I y)-(C b+I w) = C (m-b)+I (y-w) by rw [map_sub,map_sub]; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add (C.le_opNorm _) (I.le_opNorm _)).trans
    nlinarith only [mul_nonneg (norm_nonneg C) (norm_nonneg (y-w)),
      mul_nonneg (norm_nonneg I) (norm_nonneg (m-b))]
  have tri : ‖v-(C b+I w)‖ ≤ ‖v-(C m+I y)‖+‖(C m+I y)-(C b+I w)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (v-(C m+I y)) ((C m+I y)-(C b+I w))
  apply tri.trans
  apply add_le_add poincare
  exact lift.trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left obs (by positivity))) (by positivity))

/-- Positive entropy coercivity with physical bulk and interface
measures, assuming the diffusion and reaction contributions to the
dissipation bound the gradient and the edge norm respectively. -/
theorem coercivity
    (C : B →L[ℝ] A) (I : Y →L[ℝ] A) (F : B →L[ℝ] Z) (N : Y →L[ℝ] Z)
    (s g : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (resident : ∀ y, ∃ z, N z = 0 ∧ ‖y-z‖ ≤ s * ‖N y‖)
    (mobile : ∀ x y, ∃ b w, F b + N w = 0 ∧ ‖x-b‖ ≤ g*‖F x + N y‖)
    (u v : A) (m : B) (y : Y) (R : Z)
    (p t d : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (poincare : ‖v-(C m+I y)‖ ≤ p*d)
    (trace : ‖R-(F m+N y)‖ ≤ t*√(‖v-(C m+I y)‖^2+d^2))
    (l U H D a r : ℝ) (hl : 0 < l) (hu : 0 < U)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (gradient : d ≤ a*√D) (reaction : ‖R‖ ≤ r*√D)
    (compatible : ∀ b w, F b + N w = 0 → inner ℝ u (C b+I w) = 0)
    (strong : l*‖v‖^2 ≤ inner ℝ u v)
    (norm : ‖u‖ ≤ U*‖v‖) (entropy : H ≤ U*‖v‖^2) :
    H ≤ U*(U*(p*a+(‖C‖+‖I‖)*((g+s*(1+‖F‖*g))*(r+t*√(1+p^2)*a)))/l)^2*D := by
  obtain ⟨b,w,hb,hw⟩ := distance C I F N s g hs hg resident mobile
    v m y R p t d hp ht hd poincare trace
  apply entropyGap u v (C b+I w) hl hu (by positivity) hD (compatible b w hb) strong norm entropy
  apply hw.trans
  rw [add_mul (p*a),mul_assoc p,mul_assoc (‖C‖+‖I‖),mul_assoc (g+s*(1+‖F‖*g)),
    add_mul r,mul_assoc (t*√(1+p^2))]
  gcongr

end SpatialMemory.Strength.Membrane
end
