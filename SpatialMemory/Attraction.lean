module

public import Mathlib

@[expose] public section

namespace SpatialMemory

open MeasureTheory Set Filter Topology
noncomputable section

variable {F P V : Type*}

/-- One waiting time for all preparations, at each requested accuracy. -/
def Attracted (H : F → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ f t, T ≤ t → H f t < ε

/-- Integrated dissipation budget. -/
structure Budget (H D : F → ℝ → ℝ) : Prop where
  decreasing : ∀ f, AntitoneOn (H f) (Ici 0)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ f a b, 0 < a → a ≤ b →
    IntegrableOn (D f) (Icc a b) volume ∧ (∫ t in Icc a b, D f t) ≤ B

/-- Choose a common finite horizon first. Then any vanishing family of
omitted volumes also has vanishing leakage up to that horizon. -/
theorem Budget.slice {H D : F → ℝ → ℝ} (h : Budget H D)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, a ≤ T ∧ ∀ f, ∃ t ∈ Icc a T, D f t < d := by
  obtain ⟨B,hB,hbound⟩ := h.bound
  let T := a + (B+1)/d
  have ht : a ≤ T := le_add_of_nonneg_right (by positivity)
  refine ⟨T,ht,?_⟩
  intro f
  by_contra! hb
  obtain ⟨hi,hu⟩ := hbound f a T ha ht
  have hl := setIntegral_mono_on (integrableOn_const (s := Icc a T)
    (μ := volume) (C := d) (isCompact_Icc.measure_lt_top.ne)) hi measurableSet_Icc hb
  rw [setIntegral_const,Real.volume_real_Icc_of_le ht,smul_eq_mul] at hl
  have e : (T-a)*d = B+1 := by
    unfold T
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hd.ne']
  linarith

variable [Fintype P]

/-- Total spatial volume of the types left out of the proposed limit. -/
def omitted (mass : F → P → ℝ) (C : Set P) (f : F) : ℝ :=
  ∑ p, Cᶜ.indicator (mass f) p

/-- Each index v names one permitted normalized charge for a given
collection of types. The index set may be infinite. -/
def Emerging (mass : F → P → ℝ) (allowed : Set P → Set V)
    (Q : F → ℝ → Set P → V → ℝ) : Prop :=
  ∀ C : Set P, C.Nonempty → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f, omitted mass C f < δ → ∀ v ∈ allowed C, |Q f 0 C v| < ε

/-- Positive-volume strata of an arbitrary sequence of preparations. -/
theorem mass_subsequence {mass : F → P → ℝ}
    (hn : ∀ f p, 0 ≤ mass f p) (hs : ∀ f, ∑ p, mass f p = 1)
    (f : ℕ → F) :
    ∃ (φ : ℕ → ℕ) (C : Set P) (r : ℝ), StrictMono φ ∧ C.Nonempty ∧ 0 < r ∧
      (∀ᶠ n in atTop, ∀ p ∈ C, r ≤ mass (f (φ n)) p) ∧
      Tendsto (fun n => omitted mass C (f (φ n))) atTop (𝓝 0) := by
  classical
  have hbox (n : ℕ) : mass (f n) ∈ Icc (0 : P → ℝ) 1 := by
    refine ⟨hn _,fun p => ?_⟩
    exact (Finset.single_le_sum (f := mass (f n)) (fun i _ => hn _ i)
      (Finset.mem_univ p)).trans_eq (hs _)
  obtain ⟨x,hx,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hbox
  have hp (p : P) : Tendsto (fun n => mass (f (φ n)) p) atTop (𝓝 (x p)) :=
    (tendsto_pi_nhds.mp hl p)
  have ht : ∑ p, x p = 1 := by
    have h := tendsto_finsetSum Finset.univ (fun p _ => hp p)
    simp only [hs] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let C := {p | 0 < x p}
  have hc : C.Nonempty := by
    by_contra he
    have hz (p : P) : x p = 0 := le_antisymm (not_lt.mp (fun h => he ⟨p,h⟩)) (hx.1 p)
    simp [hz] at ht
  obtain ⟨p,hp',hmin⟩ := Set.exists_min_image C x C.toFinite hc
  have hpos : 0 < x p := hp'
  refine ⟨φ,C,x p/2,hφ,hc,half_pos hpos,?_,?_⟩
  · apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ C
    · exact ((hp j).eventually (lt_mem_nhds ((half_lt_self hpos).trans_le (hmin j hj)))).mono
        fun _ h _ => h.le
    · exact Eventually.of_forall fun _ h => False.elim (hj h)
  · have ho (j : P) : Tendsto (fun n => Cᶜ.indicator (mass (f (φ n))) j)
        atTop (𝓝 0) := by
      by_cases hj : j ∈ C
      · simp [hj]
      · have hz : x j = 0 := le_antisymm (not_lt.mp hj) (hx.1 j)
        simpa [hj,hz] using hp j
    simpa [omitted] using tendsto_finsetSum Finset.univ (fun j _ => ho j)

end
end SpatialMemory
