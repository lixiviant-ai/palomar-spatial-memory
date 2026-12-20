module

public import SpatialMemory.RestartUniform
public import SpatialMemory.Gain
public import SpatialMemory.Persistence

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace SpatialMemory.Restart

variable {S E : Type*} [Fintype S] [Fintype E]

open scoped Classical in
/-- Suppress disabled reactions by zero loops, then forget coordinates
outside the active immobile list. -/
def project (α : E → S → ℕ) (D : Set E) (I : Set S) (e : E) (i : S) : ℕ :=
  if e ∈ D ∧ i ∈ I then α e i else 0

/-- Weak reversibility restricted to the enabled reactions. -/
def Cycles (α β : E → S → ℕ) (D : Set E) : Prop :=
  ∀ e ∈ D, Relation.ReflTransGen
    (fun x y => ∃ r ∈ D, α r = x ∧ β r = y) (β e) (α e)

omit [Fintype E] [Fintype S] in
theorem projection_cycles {α β : E → S → ℕ} {D : Set E}
    (h : Cycles α β D) (I : Set S) :
    WeaklyReversible (project α D I) (project β D I) := by
  classical
  let p := fun x : S → ℕ => fun i => if i ∈ I then x i else 0
  have hp (γ : E → S → ℕ) (e) (he : e ∈ D) : project γ D I e = p (γ e) := by
    ext i
    simp [project, p, he]
  intro e
  by_cases he : e ∈ D
  · rw [hp _ e he, hp _ e he]
    exact (h e he).lift p (by
      rintro a b ⟨r, hr, rfl, rfl⟩
      exact ⟨r, hp _ r hr, hp _ r hr⟩)
  · have eq : project β D I e = project α D I e := by ext; simp [project, he]
    rw [eq]

open scoped Classical in
/-- Hold all unused coordinates at one, an inert dummy value. -/
def freeze (I : Set S) (u : ℝ → S → ℝ) (t : ℝ) (i : S) : ℝ :=
  if i ∈ I then u t i else 1

open scoped Classical in
/-- A mobile reactant contributes to the time-dependent rate. -/
def effective (α : E → S → ℕ) (D : Set E) (I : Set S)
    (k : E → ℝ) (u : ℝ → S → ℝ) (t : ℝ) (e : E) : ℝ :=
  if e ∈ D then k e * ∏ i, (if i ∈ I then 1 else u t i) ^ α e i else 1

open scoped Classical in
/-- Integral equations for active immobile components on a time window.
Other coordinates enter only in the source monomials. -/
def Immobile (α β : E → S → ℕ) (D : Set E) (I : Set S) (k : E → ℝ)
    (u : ℝ → S → ℝ) (T : ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => u t i) (Icc 0 T)) ∧
  ∀ t ∈ Icc 0 T, ∀ i ∈ I, u t i = u 0 i +
    ∫ s in Icc 0 t, ∑ e, if e ∈ D then
      (k e * ∏ r, u s r ^ α e r) * ((β e i : ℝ) - α e i) else 0

theorem projected_equation {α β : E → S → ℕ} {D : Set E} {I : Set S}
    {k : E → ℝ} {u : ℝ → S → ℝ} {T : ℝ} (h : Immobile α β D I k u T)
    (lo hi : E → ℝ)
    (bounds : ∀ t ∈ Icc 0 T, ∀ e, lo e ≤ effective α D I k u t e ∧
      effective α D I k u t e ≤ hi e) :
    Solves (project α D I) (project β D I) lo hi
      (effective α D I k u) (freeze I u) T := by
  classical
  refine ⟨?_, ?_, bounds, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · simpa [freeze, hi] using h.1 i
    · simp [freeze, hi, continuousOn_const]
  · intro e
    have hc : ContinuousOn (fun t => effective α D I k u t e) (Icc 0 T) := by
      by_cases he : e ∈ D
      · simp only [effective, he, ↓reduceIte]
        apply continuousOn_const.mul
        apply continuousOn_finsetProd
        intro i _
        by_cases hi : i ∈ I
        · simp [hi, continuousOn_const]
        · simpa [hi] using! (h.1 i).pow (α e i)
      · simp [effective, he, continuousOn_const]
    exact (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  · intro t ht i
    by_cases hi : i ∈ I
    · rw [show freeze I u t i = u t i by simp [freeze, hi],
        show freeze I u 0 i = u 0 i by simp [freeze, hi], h.2 t ht i hi]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ D
      · simp only [effective, project, he, hi, true_and, ↓reduceIte]
        congr 1
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro r _
        by_cases hr : r ∈ I <;> simp [hr, freeze]
      · simp [he, project]
    · simp [freeze, project, hi]

end SpatialMemory.Restart

