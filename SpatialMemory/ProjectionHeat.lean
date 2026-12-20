module

public import SpatialMemory.ProjectionTraces

@[expose] public section
noncomputable section
namespace SpatialMemory.Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- With a common diffusivity, cancellation of the first Poisson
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
  rw [imbalance_zero G hg, pow_one] at hz
  have z := congrArg (fun x => D • x) hz
  simp only [smul_smul, mul_div_cancel₀ _ hD.ne'] at z
  let x := fun t => u t - S t a
  let y := fun t => v t - S t b
  let F := fun t => ‖x t‖^2 + ‖y t‖^2
  have h (t : ℝ) (ht : t ∈ interior (Set.Ici (0 : ℝ))) :
      ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    rw [interior_Ici, Set.mem_Ioi] at ht
    obtain ⟨da, ha, hSa, ea⟩ := heat a t ht
    obtain ⟨db, hb, hSb, eb⟩ := heat b t ht
    obtain ⟨du,dv,hdu,hdv,hut,hvt,e⟩ := sol t ht
    refine ⟨_, (hdu.sub ha).norm_sq.add (hdv.sub hb).norm_sq, ?_⟩
    have Z : p • x t - q • y t = p • u t - q • v t := by
      have w := congrArg (S t) z
      rw [map_smul, map_smul] at w
      unfold x y
      rw [smul_sub, smul_sub, w]
      abel
    have w := hR (p • x t - q • y t)
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, Z] at w
    have ax := mul_nonneg hD.le (hA _ hut _ hSa)
    have ay := mul_nonneg hD.le (hA _ hvt _ hSb)
    change 2 * inner ℝ (x t) (du-da) + 2 * inner ℝ (y t) (dv-db) ≤ 0
    rw [inner_sub_right, inner_sub_right, (e _).1, (e _).2, ea, eb]
    change 0 ≤ D * (A (x t) (u t) - A (x t) (S t a)) at ax
    change 0 ≤ D * (A (y t) (v t) - A (y t) (S t b)) at ay
    linarith only [ax, ay, mul_nonneg B.le w]
  have Hf : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((hu.sub (sc a)).norm.pow 2).add ((hv.sub (sc b)).norm.pow 2)
    · exact fun t ht => (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, le⟩ := h t ht
      rwa [hd.deriv]
  intro t ht
  have R0 : F 0 = 0 := by simp [F, x, y, s0, u0, v0]
  have L := (Hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans R0.le
  unfold F at L
  have X : ‖x t‖ = 0 := by nlinarith [sq_nonneg ‖y t‖]
  have Y : ‖y t‖ = 0 := by nlinarith [sq_nonneg ‖x t‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp X), sub_eq_zero.mp (norm_eq_zero.mp Y)⟩

end SpatialMemory.Projection

