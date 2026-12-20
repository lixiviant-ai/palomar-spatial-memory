module

public import Mathlib

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SpatialMemory.Restart

variable {S E : Type*} [Fintype S] [Fintype E]

/-- Each reaction has a return path, possibly through several complexes. -/
def WeaklyReversible (α β : E → S → ℕ) : Prop :=
  ∀ e, Relation.ReflTransGen (fun x y => ∃ r, α r = x ∧ β r = y) (β e) (α e)

/-- For every height, each decreasing reaction has a rising witness
whose source is strictly below the decreasing source. -/
def Endotactic (α β : E → S → ℕ) : Prop :=
  ∀ l : (S → ℕ) → ℝ, ∀ e, l (β e) < l (α e) →
    ∃ r, l (α r) < l (β r) ∧ l (α r) < l (α e)

omit [Fintype S] [Fintype E] in
theorem endotactic {α β : E → S → ℕ} (hr : WeaklyReversible α β) : Endotactic α β := by
  intro l e h
  by_contra! hbad
  have down (x : S → ℕ) (path : Relation.ReflTransGen
      (fun u v => ∃ r, α r = u ∧ β r = v) (β e) x) : l x < l (α e) := by
    induction path with
    | refl => exact h
    | tail _ edge ih =>
      obtain ⟨r, rfl, rfl⟩ := edge
      by_contra! contra
      exact ih.not_ge (hbad r (ih.trans_le contra))
  exact lt_irrefl _ (down _ (hr e))

/-- The integral mass-action trajectory on the closed observation interval.
The rate bound applies only within this interval. -/
def Solves (α β : E → S → ℕ) (lo hi : E → ℝ)
    (k : ℝ → E → ℝ) (v : ℝ → S → ℝ) (T : ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => v t i) (Icc 0 T)) ∧
  (∀ e, Measurable (fun t : Icc 0 T => k t e)) ∧
  (∀ t ∈ Icc 0 T, ∀ e, lo e ≤ k t e ∧ k t e ≤ hi e) ∧
  ∀ t ∈ Icc 0 T, ∀ i, v t i = v 0 i +
    ∫ s in Icc 0 t, ∑ e, (k s e * ∏ r, v s r ^ (α e r)) *
      ((β e i : ℝ) - α e i)

/-- The fixed-start consequence of uniform endotactic permanence on a
finite prefix bounded by U. This allows arbitrary measurable histories
but only a single specified initial point. -/
def FixedStart (α β : E → S → ℕ) : Prop :=
  Endotactic α β → ∀ lo hi : E → ℝ, (∀ e, 0 < lo e) → (∀ e, lo e ≤ hi e) →
    ∀ (U : ℝ) (x : S → ℝ), (∀ i, 0 < x i) →
    ∃ m > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T → v 0 = x →
      (∀ t ∈ Icc 0 T, ∀ i, 0 < v t i ∧ v t i ≤ U) → ∀ i, m ≤ v T i

theorem tilt {α β : E → S → ℕ} {lo hi : E → ℝ} {k : ℝ → E → ℝ}
    {v : ℝ → S → ℝ} {T : ℝ} (sol : Solves α β lo hi k v T)
    (hl : ∀ e, 0 < lo e) (d : S → ℝ)
    (hd : ∀ t ∈ Icc 0 T, ∀ i,
      0 < v t i + d i ∧ 1/2 ≤ v t i / (v t i + d i) ∧ v t i / (v t i + d i) ≤ 2) :
    ∃ k', Solves α β (fun e => lo e * ∏ i, (1/2:ℝ)^(α e i))
      (fun e => hi e * ∏ i, (2:ℝ)^(α e i)) k' (fun t i => v t i + d i) T := by
  obtain ⟨hc, hm, hk, he⟩ := sol
  refine ⟨fun t e => k t e * ∏ i, (v t i / (v t i + d i))^(α e i),
    fun i => (hc i).add continuousOn_const, ?_, ?_, ?_⟩
  · intro e
    have H : ContinuousOn (fun t => ∏ i, (v t i / (v t i + d i))^(α e i)) (Icc 0 T) := by
      apply continuousOn_finsetProd
      intro i _
      exact ((hc i).div ((hc i).add continuousOn_const)
        (fun t ht => (hd t ht i).1.ne')).pow _
    exact (hm e).mul (continuousOn_iff_continuous_domRestrict.mp H).measurable
  · intro t ht e
    have H := hk t ht e
    have Z (i : S) : 0 ≤ v t i / (v t i + d i) := by linarith [(hd t ht i).2.1]
    exact ⟨mul_le_mul H.1
      (Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (by norm_num) (hd t ht i).2.1 _))
      (by positivity) ((hl e).le.trans H.1),
      mul_le_mul H.2
        (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Z i) _)
          (fun i _ => pow_le_pow_left₀ (Z i) (hd t ht i).2.2 _))
        (Finset.prod_nonneg (fun i _ => pow_nonneg (Z i) _)) (((hl e).le.trans H.1).trans H.2)⟩
  · intro t ht i
    dsimp only
    rw [he t ht i, add_right_comm]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    rw [mul_assoc (k s e), ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    rw [← mul_pow, div_mul_cancel₀ _ (hd s ⟨hs.1, hs.2.trans ht.2⟩ r).1.ne']

end SpatialMemory.Restart

