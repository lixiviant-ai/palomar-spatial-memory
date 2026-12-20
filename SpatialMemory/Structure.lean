module
public import Mathlib
@[expose] public section
namespace SpatialMemory.Strength
open Set

/-- Missing coordinates may have distinct labels on distinct pieces.
The subspace includes reaction increments and mobile redistributions. -/
theorem spatialAlternative {ι : Type} [Fintype ι] (Z : Set ι)
    (V : Submodule ℝ (ι → ℝ)) :
    (¬ ∃ v ∈ V, ∀ i ∈ Z, 0 < v i) ↔
      ∃ f : StrongDual ℝ (ι → ℝ), (∀ v ∈ V, f v = 0) ∧
        ∀ v : ι → ℝ, (∀ i ∈ Z, 0 < v i) → 0 < f v := by
  classical
  constructor
  · intro h
    let S : Set (ι → ℝ) := {v | ∀ i ∈ Z, 0 < v i}
    have ho : IsOpen S := by
      rw [show S = ⋂ i : Z, {v : ι → ℝ | 0 < v i} by ext; simp [S]]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i.val))
    have hc : Convex ℝ S := by
      intro x hx y hy a b ha hb hab i hi
      change 0 < a * x i + b * y i
      rcases ha.eq_or_lt with ha'|ha'
      · rw [← ha',zero_mul,zero_add]
        exact mul_pos (by linarith) (hy i hi)
      exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i hi)) (mul_nonneg hb (hy i hi).le)
    obtain ⟨g,u,hs,hv⟩ := geometric_hahn_banach_open hc ho V.convex
      (Set.disjoint_left.mpr (fun {v} h₁ h₂ => h ⟨v,h₂,h₁⟩))
    have hz : u ≤ 0 := by simpa using hv 0 V.zero_mem
    refine ⟨-g,?_,fun v h₁ => neg_pos.mpr ((hs v h₁).trans_le hz)⟩
    intro v h₁
    by_cases he : g v = 0
    · simp [he]
    have hl := hv _ (V.smul_mem ((u-1)/g v) h₁)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ he] at hl
    linarith
  · rintro ⟨f,hf,hp⟩ ⟨v,hv,h⟩
    exact (hp v h).ne' (hf v hv)

/-- The separator has nonnegative coefficients on the missing entries
and vanishes off them, independently of the choice of subspace. -/
theorem signedSupport {ι : Type} (Z : Set ι) (f : StrongDual ℝ (ι → ℝ))
    (h : ∀ v : ι → ℝ, (∀ i ∈ Z, 0 < v i) → 0 < f v)
    (v : ι → ℝ) (hv : ∀ i ∈ Z, 0 ≤ v i) : 0 ≤ f v := by
  by_contra! hn
  let a := (f 1)/(-f v)
  have ha : 0 < a := div_pos (h 1 (by intros; exact one_pos)) (neg_pos.mpr hn)
  have hp := h (1+a • v) (by
    intro i hi
    change 0 < (1:ℝ) + a * v i
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le (hv i hi)))
  rw [map_add,map_smul,smul_eq_mul] at hp
  have he : a * (-f v) = f 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
  linarith

/-- Cancellation through the number of distinct positive diffusivities
forces all grouped projections to vanish, pointwise in each output. -/
theorem groupedCancellation {n : ℕ} {X : Type} (d : Fin n → ℝ)
    (hd : Function.Injective d) (hp : ∀ i, 0 < d i) (g : Fin n → X → ℝ)
    (h : ∀ k : Fin n, ∀ x, ∑ i, g i x / d i ^ (k.val+1) = 0) :
    ∀ i x, g i x = 0 := by
  intro i x
  have hi : Function.Injective (fun j => (d j)⁻¹) := fun _ _ he => hd (inv_injective he)
  have he := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun j => g j x / d j) hi (by
      intro k
      rw [← h k x]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ,inv_pow]
      ring)
  exact (div_eq_zero_iff.mp (congrFun he i)).resolve_right (hp i).ne'

/-- The five reversible fluxes preserve a positive global charge. -/
theorem sixCharge (f l g j : ℝ) :
    (-f + 2*l + 8*(g+j)) + (2*f-l)/2 + 3/2*(-l) + 8*(-j) + 4*(-g-g) = 0 := by
  ring

end SpatialMemory.Strength
