module
public import SpatialMemory.MultiExpansion

@[expose] public section

open Filter Topology Real Set MeasureTheory
noncomputable section
namespace SpatialMemory.Strength.Multi

/-- Equal diffusivity makes the heat path a scalar multiple of (1,2).
The first variation of the unit-rate flux vanishes, while the exact
reaction points along (-2,1) with the square of the heat signal. -/
theorem quadraticPath (g : ℝ) :
    2*g-2*g = 0 ∧
    (-2*((1+g)^2-(1+2*g)),(1+g)^2-(1+2*g)) = (-2*g^2,g^2) := by
  constructor
  · ring
  · apply Prod.ext <;> dsimp <;> ring

/-- At any nonzero initial point, continuity at time zero alone makes
the second component of the nonlinear impulse strictly positive. -/
theorem quadraticImpulse (g : ℝ → ℝ) (h0 : g 0 ≠ 0)
    (cont : ContinuousWithinAt g (Ici 0) 0)
    (hi : IntegrableOn (fun s => (g s)^2) (Ici 0)) :
    0 < ∫ s in Ici (0:ℝ), ((1+g s)^2-(1+2*g s)) := by
  have eq : (fun s => (1+g s)^2-(1+2*g s)) = fun s => (g s)^2 := by
    ext s
    ring
  rw [eq]
  apply (integral_pos_iff_support_of_nonneg (fun s => sq_nonneg (g s)) hi).mpr
  have ev : ∀ᶠ t in 𝓝[Ici 0] (0:ℝ), g t ≠ 0 :=
    cont.eventually (eventually_ne_nhds h0)
  obtain ⟨r,hr,H⟩ := Metric.mem_nhdsWithin_iff.mp ev
  rw [Measure.restrict_apply' measurableSet_Ici]
  have sub : Ioc (0:ℝ) (r/2) ⊆ Function.support (fun s => (g s)^2) ∩ Ici 0 := by
    intro x hx
    have hm : x ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]
      exact hx.2.trans_lt (half_lt_self hr)
    exact ⟨pow_ne_zero _ (H ⟨hm,hx.1.le⟩),hx.1.le⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioc,sub_zero]; positivity) (measure_mono sub)


/-- A nonzero heat signal forces a positive coefficient in the impulse
law. B reads the second component, and P 1 is the positive-time
propagator on the reaction line. -/
theorem positiveCoefficient {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X → Y) (P : ℝ → Y →L[ℝ] Y) (B : Y →L[ℝ] ℝ)
    (x₁ x₀ : X) (τ : ℝ) (g : ℝ → ℝ) (h0 : g 0 ≠ 0)
    (cont : ContinuousWithinAt g (Ici 0) 0)
    (hi : IntegrableOn (fun s => (g s)^2) (Ici 0))
    (impulse : B (J x₁) = ∫ s in Ici (0:ℝ), ((1+g s)^2-(1+2*g s)))
    (injective : Function.Injective (P 1))
    (best : ∀ s > 0, ∀ x, ‖Response.profile P J s x‖ ≤ ‖Response.profile P J τ x₀‖) :
    0 < ‖Response.profile P J τ x₀‖ := by
  apply lt_of_lt_of_le _ (best 1 one_pos x₁)
  rw [Response.profile,one_smul,norm_pos_iff]
  intro h
  have hz : J x₁ = 0 := injective (h.trans (map_zero _).symm)
  have hp := quadraticImpulse g h0 cont hi
  rw [← impulse,hz,map_zero] at hp
  exact (lt_irrefl _) hp


namespace Cell
variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise estimate in a single cell, valid for all real test
parameters. The last term integrates to zero by cell averaging. -/
theorem young (L : V →L[ℝ] V) (symm : ∀ u v, inner ℝ u (L v) = inner ℝ v (L u))
    (v c : V) (δ t : ℝ) (hd : |δ| ≤ 1) :
    2*t*(δ*inner ℝ c (L c)-δ*inner ℝ v (L v)) ≤
      ‖L‖*(‖v-c‖^2+t^2*(4*‖v‖^2-4*inner ℝ c (v-c))) := by
  have eq : inner ℝ (v-c) (L (v+c)) = inner ℝ v (L v) - inner ℝ c (L c) := by
    rw [map_add,inner_sub_left,inner_add_right,inner_add_right,symm v c]
    ring
  have est : |inner ℝ (v-c) (L (v+c))| ≤ ‖v-c‖*(‖L‖*‖v+c‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  have cross : ‖v+c‖^2 ≤ 4*‖v‖^2-4*inner ℝ c (v-c) := by
    rw [norm_add_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm v c]
    nlinarith [show 0 ≤ ‖v‖^2 - 2*inner ℝ v c + ‖c‖^2 by
      rw [← norm_sub_sq_real]; positivity]
  calc
    _ = -(2*t)*δ*inner ℝ (v-c) (L (v+c)) := by rw [eq]; ring
    _ ≤ |-(2*t)*δ*inner ℝ (v-c) (L (v+c))| := le_abs_self _
    _ ≤ 2*|t| *1*(‖v-c‖*(‖L‖*‖v+c‖)) := by
      rw [abs_mul,abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) est (abs_nonneg _)
        (by positivity)
    _ ≤ ‖L‖*(‖v-c‖^2+t^2*‖v+c‖^2) := by
      have h := mul_nonneg (norm_nonneg L) (sq_nonneg (‖v-c‖ - |t| *‖v+c‖))
      rw [← sq_abs t]
      nlinarith only [h]
    _ ≤ _ := by gcongr


/-- Physical cell inequality. ν is the restricted volume measure, c
the vector average, δ the centered patch indicator, G the cell's
integrated gradient square. -/
theorem integrate [CompleteSpace V]
    (ν : Measure X) (L : V →L[ℝ] V) (symm : ∀ u v, inner ℝ u (L v) = inner ℝ v (L u))
    (v : X → V) (c : V) (δ : X → ℝ) (G ell : ℝ)
    (hd : ∀ᵐ x ∂ν, |δ x| ≤ 1) (hi : Integrable δ ν) (balance : ∫ x, δ x ∂ν = 0)
    (hm : Integrable (fun x => v x-c) ν) (avg : ∫ x, v x-c ∂ν = 0)
    (hQ : Integrable (fun x => δ x*inner ℝ (v x) (L (v x))) ν)
    (hv : Integrable (fun x => ‖v x‖^2) ν)
    (hw : Integrable (fun x => ‖v x-c‖^2) ν)
    (poincare : (∫ x, ‖v x-c‖^2 ∂ν) ≤ ell^2*G) (t : ℝ) :
    2*t*(-∫ x, δ x*inner ℝ (v x) (L (v x)) ∂ν) ≤
      ‖L‖*(ell^2*G+t^2*(4*(∫ x, ‖v x‖^2 ∂ν))) := by
  let B := innerSL ℝ c
  have hB : Integrable (fun x => B (v x-c)) ν := B.integrable_comp hm
  have zero : (∫ x, B (v x-c) ∂ν) = 0 := by
    rw [B.integral_comp_comm hm,avg,map_zero]
  have H : (∫ x, 2*t*(δ x*inner ℝ c (L c)-δ x*inner ℝ (v x) (L (v x))) ∂ν)
      ≤ ∫ x, ‖L‖*(‖v x-c‖^2+t^2*(4*‖v x‖^2-4*B (v x-c))) ∂ν := by
    refine integral_mono_ae (((hi.mul_const _).sub hQ).const_mul _)
      ((hw.add (((hv.const_mul _).sub (hB.const_mul _)).const_mul _)).const_mul _) ?_
    filter_upwards [hd] with x hx
    exact young L symm (v x) c (δ x) t hx
  have hmix : Integrable (fun x => t^2*(4*‖v x‖^2-4*B (v x-c))) ν :=
    ((hv.const_mul _).sub (hB.const_mul _)).const_mul _
  rw [integral_const_mul,integral_sub (hi.mul_const _) hQ,integral_mul_const,balance,
      zero_mul,zero_sub,integral_const_mul,integral_add hw hmix,integral_const_mul,
      integral_sub (hv.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul,
      zero,mul_zero,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add poincare le_rfl) (norm_nonneg _))


/-- Optimization does not require a positive lower bound on the cell
size or the gradient. -/
theorem optimize {d M b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (test : ∀ t : ℝ, 2*t*d ≤ M*(b^2+t^2*4)) :
    d ≤ 2*M*b := by
  by_cases hz : M = 0
  · have y := test 1
    rw [hz] at y ⊢
    linarith
  have hp : 0 < M := hM.lt_of_ne (Ne.symm hz)
  have key := test (d/(4*M))
  field_simp at key
  by_contra! hh
  have lt : (2*M*b)^2 < d^2 := pow_lt_pow_left₀ hh (by positivity) (by decide)
  nlinarith only [key,lt]

/-- Global discrepancy for a physical partition. The measures ν i are
restricted volumes. The normalization and energy identities split the
unit mass and the gradient square over these restrictions. -/
theorem partition {ι : Type} [Fintype ι] [CompleteSpace V]
    (ν : ι → Measure X) (L : V →L[ℝ] V) (symm : ∀ u v, inner ℝ u (L v) = inner ℝ v (L u))
    (v : X → V) (c : ι → V) (δ : X → ℝ) (g : ι → ℝ) (ell G : ℝ)
    (he : 0 ≤ ell) (hg : 0 ≤ G)
    (energy : ∑ i, g i = G^2)
    (mass : ∑ i, (∫ x, ‖v x‖^2 ∂ν i) = 1)
    (hd : ∀ i, ∀ᵐ x ∂ν i, |δ x| ≤ 1)
    (hi : ∀ i, Integrable δ (ν i)) (balance : ∀ i, ∫ x, δ x ∂ν i = 0)
    (hm : ∀ i, Integrable (fun x => v x-c i) (ν i))
    (avg : ∀ i, ∫ x, v x-c i ∂ν i = 0)
    (hQ : ∀ i, Integrable (fun x => δ x*inner ℝ (v x) (L (v x))) (ν i))
    (hv : ∀ i, Integrable (fun x => ‖v x‖^2) (ν i))
    (hw : ∀ i, Integrable (fun x => ‖v x-c i‖^2) (ν i))
    (poincare : ∀ i, (∫ x, ‖v x-c i‖^2 ∂ν i) ≤ ell^2*g i) :
    -(∑ i, ∫ x, δ x*inner ℝ (v x) (L (v x)) ∂ν i) ≤ 2*‖L‖*(ell*G) := by
  apply optimize (norm_nonneg _) (mul_nonneg he hg)
  intro t
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => integrate
    (ν i) L symm v (c i) δ (g i) ell (hd i) (hi i) (balance i)
    (hm i) (avg i) (hQ i) (hv i) (hw i) (poincare i) t)
  simp only [← Finset.mul_sum,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    energy,mass,mul_one] at H
  rw [mul_pow]
  exact H


/-- Equal physical coverage gives exactly the two conditions on δ. -/
theorem centered (ν : Measure X) [IsFiniteMeasure ν] (E : Set X)
    (me : MeasurableSet E) (h : ℝ) (hp : 0 ≤ h) (hu : h ≤ 1)
    (fraction : ν.real E = h * ν.real univ) :
    let δ := fun x => E.indicator (fun _ => (1:ℝ)) x - h
    (∀ᵐ x ∂ν, |δ x| ≤ 1) ∧ Integrable δ ν ∧ (∫ x, δ x ∂ν) = 0 := by
  dsimp only
  have hi := (integrable_const (μ := ν) (1:ℝ)).indicator me
  refine ⟨ae_of_all _ fun x => ?_,hi.sub (integrable_const _),?_⟩
  · by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem hx,abs_le]
      constructor <;> linarith
  rw [integral_sub hi (integrable_const _),integral_indicator me,setIntegral_const,
    integral_const,smul_eq_mul,smul_eq_mul,fraction]
  ring

/-- The half-diffusion estimate follows from the mean/mean-zero
decomposition. m is the squared mass of the mean. -/
theorem halfDiffusion {H D nu m G Q : ℝ}
    (hd : 0 < D) (hm : m ≤ 1) (small : H ≤ D*nu/2)
    (neumann : nu*(1-m) ≤ G^2) (potential : H*m ≤ Q) :
    H ≤ D/2*G^2 + Q := by
  nlinarith only [potential,mul_le_mul_of_nonneg_left neumann hd.le,
    mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hm)]

/-- Passage from unit-field tests to the variational spectral bottom.
Q is the homogenized potential, d the signed potential discrepancy. -/
theorem bottom {T : Type} (R G Q d : T → ℝ) (lamE H D M ell : ℝ)
    (hd : 0 < D) (hm : 0 ≤ M) (he : 0 ≤ ell)
    (glb : IsGLB (range R) lamE)
    (trial : ∃ u, R u = H)
    (hg : ∀ u, 0 ≤ G u)
    (form : ∀ u, D*(G u)^2 + Q u + d u ≤ R u)
    (half : ∀ u, H ≤ D/2*(G u)^2 + Q u)
    (cells : ∀ u, -d u ≤ 2*M*(ell*G u)) :
    0 ≤ H-lamE ∧ H-lamE ≤ 2*M^2*ell^2/D := by
  refine ⟨sub_nonneg.mpr (glb.1 trial),?_⟩
  rw [sub_le_comm]
  apply glb.2
  rintro _ ⟨u,rfl⟩
  rw [sub_le_comm]
  exact subdivision hd hm (hg u) (mul_nonneg he (hg u))
    (by linarith only [form u,half u,cells u]) le_rfl he le_rfl


/-- Discrepancy over a measurable partition of the domain itself.
The fraction hypothesis concerns restricted volumes, including cells
with zero volume. g is the squared gradient density. -/
theorem physical {ι : Type} [Fintype ι] [CompleteSpace V]
    (μ : Measure X) [IsFiniteMeasure μ] (A : ι → Set X)
    (ha : ∀ i, MeasurableSet (A i)) (apart : Pairwise (fun i j => Disjoint (A i) (A j)))
    (cover : ⋃ i, A i = univ)
    (E : Set X) (me : MeasurableSet E) (h : ℝ) (hp : 0 ≤ h) (hu : h ≤ 1)
    (fraction : ∀ i, (μ.restrict (A i)).real E = h * (μ.restrict (A i)).real univ)
    (L : V →L[ℝ] V) (symm : ∀ u v, inner ℝ u (L v) = inner ℝ v (L u))
    (v : X → V) (c : ι → V) (g : X → ℝ) (ell G : ℝ)
    (he : 0 ≤ ell) (hg : 0 ≤ G) (gint : Integrable g μ)
    (energy : (∫ x, g x ∂μ) = G^2)
    (mass : (∫ x, ‖v x‖^2 ∂μ) = 1)
    (hm : ∀ i, IntegrableOn (fun x => v x-c i) (A i) μ)
    (avg : ∀ i, ∫ x in A i, v x-c i ∂μ = 0)
    (hQ : Integrable (fun x =>
      (E.indicator (fun _ => (1:ℝ)) x-h)*inner ℝ (v x) (L (v x))) μ)
    (hv : Integrable (fun x => ‖v x‖^2) μ)
    (hw : ∀ i, IntegrableOn (fun x => ‖v x-c i‖^2) (A i) μ)
    (poincare : ∀ i, (∫ x in A i, ‖v x-c i‖^2 ∂μ) ≤ ell^2*(∫ x in A i, g x ∂μ)) :
    -(∫ x, (E.indicator (fun _ => (1:ℝ)) x-h)*inner ℝ (v x) (L (v x)) ∂μ) ≤
      2*‖L‖*(ell*G) := by
  have split (f : X → ℝ) (hf : Integrable f μ) :
      (∫ x, f x ∂μ) = ∑ i, ∫ x in A i, f x ∂μ := by
    have H := integral_iUnion_fintype ha apart (fun _ => hf.integrableOn)
    rw [cover,setIntegral_univ] at H
    exact H
  have H i := centered (μ.restrict (A i)) E me h hp hu (fraction i)
  rw [split _ hQ]
  exact partition (fun i => μ.restrict (A i)) L symm v c
    (fun x => E.indicator (fun _ => (1:ℝ)) x-h) (fun i => ∫ x in A i, g x ∂μ)
    ell G he hg ((split _ gint).symm.trans energy) ((split _ hv).symm.trans mass)
    (fun i => (H i).1) (fun i => (H i).2.1) (fun i => (H i).2.2) hm avg
    (fun _ => hQ.integrableOn) (fun _ => hv.integrableOn) hw poincare


end Cell

end SpatialMemory.Strength.Multi
end
