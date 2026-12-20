module

public import SpatialMemory.RestartProject

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace SpatialMemory.Restart

variable {S E : Type*} [Fintype S] [Fintype E]
variable {α β : E → S → ℕ}

/-- A common floor for every site network with the same ambient
reaction list, including different enabled reactions and frozen species. -/
theorem common_floor (fixed : ∀ D I, FixedStart (project α D I) (project β D I))
    {r b d U : ℝ} (hr : 0 < r) (hb : 0 < b) (hd : 0 < d) :
    ∃ a > 0, ∀ D I, Cycles α β D →
    ∀ k, (∀ e ∈ D, r ≤ k e ∧ k e ≤ U) →
    ∀ T ≥ 0, ∀ u, Immobile α β D I k u T →
    (∀ i ∈ I, d ≤ u 0 i) → (∀ t ∈ Icc 0 T, ∀ i, u t i ≤ U) →
    (∀ t ∈ Icc 0 T, ∀ e ∈ D, ∀ i ∈ inputs α e, i ∉ I → b ≤ u t i) →
    ∀ i ∈ I, a ≤ u T i := by
  classical
  let L := min r 1
  let l := min b 1
  let W := max U 1
  have hl : 0 < l := lt_min hb one_pos
  have l1 : l ≤ 1 := min_le_right _ _
  have hL : 0 < L := lt_min hr one_pos
  have L1 : L ≤ 1 := min_le_right _ _
  have W1 : 1 ≤ W := le_max_right _ _
  have UW : U ≤ W := le_max_left _ _
  let lo := fun e => L * ∏ i, l ^ α e i
  let hi := fun e => W * ∏ i, W ^ α e i
  have hlow (e) : lo e ≤ 1 := by
    exact (mul_le_of_le_one_right hL.le (Finset.prod_le_one₀
      (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ hl.le l1))).trans L1
  have hhigh (e) : 1 ≤ hi e := one_le_mul_of_one_le_of_one_le W1
    (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ W1)
  let P := fun (p : Set E × Set S) a => Cycles α β p.1 →
    ∀ T ≥ 0, ∀ k v, Solves (project α p.1 p.2) (project β p.1 p.2) lo hi k v T →
      (∀ i, min d 1 ≤ v 0 i) → (∀ t ∈ Icc 0 T, ∀ i, v t i ≤ W) → ∀ i, a ≤ v T i
  have H (p : Set E × Set S) : ∃ a > 0, P p a := by
    by_cases c : Cycles α β p.1
    · obtain ⟨a, ha, h⟩ := uniform_restart (U := W) (projection_cycles c p.2)
        (fixed _ _) (lo := lo) (hi := hi) (fun e => by unfold lo; positivity)
        (fun e => (hlow e).trans (hhigh e)) (lt_min hd one_pos)
      exact ⟨a, ha, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (c h).elim⟩
  choose a ha H using H
  obtain ⟨p, _, hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a p,ha p, fun D I c k hk T hT u h start upper input i hi' => ?_⟩
  have bounds (t) (ht : t ∈ Icc 0 T) (e) :
      lo e ≤ effective α D I k u t e ∧ effective α D I k u t e ≤ hi e := by
    by_cases he : e ∈ D
    · have A := (hk e he).1
      have B := (hk e he).2
      have f (i : S) : l ^ α e i ≤ (if i ∈ I then 1 else u t i) ^ α e i ∧
          (if i ∈ I then 1 else u t i) ^ α e i ≤ W ^ α e i := by
        by_cases hz : 0 < α e i
        · have g : l ≤ if i ∈ I then 1 else u t i := by
            split
            · exact l1
            · exact (min_le_left _ _).trans (input t ht e he i hz ‹_›)
          have h1 : (if i ∈ I then 1 else u t i) ≤ W := by
            split
            · exact W1
            · exact (upper t ht i).trans UW
          exact ⟨pow_le_pow_left₀ hl.le g _, pow_le_pow_left₀ (hl.le.trans g) h1 _⟩
        · simp [Nat.eq_zero_of_not_pos hz]
      simp only [effective,he,↓reduceIte]
      exact ⟨mul_le_mul ((min_le_left _ _).trans A)
        (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (f i).1))
        (by positivity) (hr.le.trans A),
        mul_le_mul (B.trans UW)
          (Finset.prod_le_prod₀ (fun i _ => (pow_nonneg hl.le _).trans (f i).1)
            (fun i _ => (f i).2))
          (Finset.prod_nonneg fun i _ => (pow_nonneg hl.le _).trans (f i).1)
          (zero_le_one.trans W1)⟩
    · simpa [effective,he] using And.intro (hlow e) (hhigh e)
  have Z := H (D,I) c T hT _ _ (projected_equation h lo hi bounds)
    (by
      intro j
      unfold freeze
      split
      · exact (min_le_left _ _).trans (start j ‹_›)
      · exact min_le_right _ _)
    (by
      intro t ht j
      unfold freeze
      split
      · exact (upper t ht j).trans UW
      · exact W1) i
  exact (hmin (D,I) (Finset.mem_univ _)).trans (by simpa [freeze,hi'] using Z)

end SpatialMemory.Restart

