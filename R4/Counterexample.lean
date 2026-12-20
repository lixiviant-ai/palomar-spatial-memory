module
public import R4.Solve
public import R4.Decay

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

open Selection

/-- A single fixed preparation, with a positive equilibrium of the same
charge and all species active almost everywhere, loses its sole mobile.
All equations, including Neumann heat evolution, are proved for this witness. -/
theorem counterexample {A : ℝ} (hA : 0 < A) (ha : A ≤ 1/10^30) :
    (∀ x, Balance src dst (rates (A^2) x) (fun _ => 1)) ∧
    (∀ i, Continuous (fun x => rates (A^2) x i) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, rates (A^2) x i ∈ Ioc (0:ℝ) 1000) ∧
    (∀ w, Invariant src dst univ univ w ↔ w 1 = w 0 / 2 ∧ w 2 = 4*w 0) ∧
    ∃ b y c : Field, Trajectory A b y c ∧
      (∀ t > 0, ∀ x ∈ Ioc (0:ℝ) 1, 0 < b t x ∧ 0 < y t x ∧ 0 < c t x) ∧
      (∀ t ≥ 0, total b y c t = total b y c 0) ∧
      (∃ q : Fin 3 → ℝ, (∀ i, 0 < q i) ∧ q 0 + q 1/2 + 4*q 2 = total b y c 0 ∧
        ∀ x, reaction src dst (rates (A^2) x) q = 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, b t x ≤ 2*A/(clock A t)^3) ∧
      Act vessel active (fields b y c) ∧ ¬ Pers vessel moving (fields b y c) := by
  have h1 : A ≤ 1 := ha.trans (by norm_num)
  obtain ⟨b,y,c,h,hp,hm,ht⟩ := solve hA h1
  obtain ⟨q,hq,he,hr⟩ := positive_target ht
  exact ⟨network_balance _,rate_data (sq_pos_of_pos hA) (pow_le_one₀ hA.le h1),
    invariant_shape,b,y,c,h,hp,hm,⟨q,hq,he,hr _⟩,h.decay hA ha,
    fails h.cb h.cy h.cc hp (h.small hA ha)⟩

/-- A closed negation of the persistence implication for this equation. -/
theorem persistence_false :
    ¬ (∀ (A : ℝ) (_ : 0 < A) (b y c : Field), Trajectory A b y c →
        (∀ t ≥ 0, total b y c t = total b y c 0) →
        (∃ q : Fin 3 → ℝ, (∀ i, 0 < q i) ∧ q 0 + q 1/2 + 4*q 2 = total b y c 0 ∧
          ∀ x, reaction src dst (rates (A^2) x) q = 0) →
        Act vessel active (fields b y c) → Pers vessel moving (fields b y c)) := by
  intro H
  have hp : (0:ℝ) < 1/10^30 := by norm_num
  obtain ⟨_,_,_,b,y,c,h,_,hm,hq,_,ha,hn⟩ := counterexample hp le_rfl
  exact hn (H _ hp b y c h hm hq ha)

end
end SpatialMemory.R4
