module

public import SpatialMemory.TransferDecay

@[expose] public section

namespace SpatialMemory.Transfer.Network

open MeasureTheory Set Finset

noncomputable section

variable {V E Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]
  (G : Network V E) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Componentwise uniform integrated recovery. On the invariant box this is
the L1 distance of each mobile concentration from one. -/
def Recovery (s : F → ℝ → Ω → V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ f t, T ≤ t → ∀ i,
    1 - avg μ (s f t) i < ε

/-- Integrated current along one directed edge, counting transfer multiplicity. -/
def current (p : E → ℕ) (w : Ω → E → ℝ) (s : Ω → V → ℝ) (e : E) : ℝ :=
  ∫ x, p e * w x e * s x (G.src e) ^ p e ∂μ

/-- Weak balance for a test vector constant in space and zero on the reservoir. -/
def MassLaw (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ) : Prop :=
  ∀ b : V → ℝ, b G.ground = 0 →
    ContinuousOn (fun t => ∑ i, b i * avg μ (s t) i) (Ici 0) ∧
    ∀ t, 0 < t → HasDerivAt (fun r => ∑ i, b i * avg μ (s r) i)
      (∑ e, (b (G.dst e) - b (G.src e)) * G.current μ p (w t) (s t) e) t

omit [IsProbabilityMeasure μ] in
theorem cut_mass {p : E → ℕ} {w : ℝ → Ω → E → ℝ} {s : ℝ → Ω → V → ℝ}
    {T K : ℝ} (ht : 0 < T) (law : G.MassLaw μ p w s)
    (hb : ∀ t, 0 < t → t < T → ∀ e,
      G.current μ p (w t) (s t) e ∈ Icc (0:ℝ) (K * avg μ (w 0) e))
    (S : Finset V) (hg : G.ground ∉ S) :
    (∑ i ∈ S, avg μ (s T) i) - (∑ i ∈ S, avg μ (s 0) i) ≤
      K * (∑ e ∈ G.boundary S, avg μ (w 0) e) * T := by
  classical
  let b := fun i => if i ∈ S then (1:ℝ) else 0
  let M := fun t => ∑ i, b i * avg μ (s t) i
  let c := K * ∑ e ∈ G.boundary S, avg μ (w 0) e
  obtain ⟨hM,hD⟩ := law b (by simp [b,hg])
  have hd : ∀ t ∈ interior (Icc 0 T), deriv M t ≤ c := by
    intro t h
    rw [interior_Icc] at h
    unfold M
    rw [(hD t h.1).deriv]
    unfold c boundary
    rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro e _
    obtain ⟨h₁,h₂⟩ := hb t h.1 h.2 e
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
      simp [b,hs,hd] <;> linarith
  have hf : DifferentiableOn ℝ M (interior (Icc 0 T)) := by
    intro t h
    rw [interior_Icc] at h
    exact (hD t h.1).differentiableAt.differentiableWithinAt
  have hm := (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le
    (hM.mono Icc_subset_Ici_self) hf hd 0 (Set.left_mem_Icc.mpr ht.le) T (Set.right_mem_Icc.mpr ht.le) ht.le
  simpa [b,ite_mul,← sum_filter,c] using hm

omit [IsProbabilityMeasure μ] [Fintype V] [Fintype E] in
theorem current_le {p : E → ℕ} {w w₀ : Ω → E → ℝ} {s : Ω → V → ℝ}
    {q : ℕ} {M : ℝ} (hp : ∀ e, p e ≤ q)
    (hn : ∀ x e, 0 ≤ w x e) (hw : ∀ x e, w x e ≤ M * w₀ x e)
    (hs : ∀ x i, s x i ∈ Icc (0:ℝ) 1)
    (hi : ∀ e, Integrable (fun x => w₀ x e) μ)
    (hm : ∀ i, Measurable (fun x => s x i))
    (hme : ∀ e, Measurable (fun x => w x e)) (e : E) :
    G.current μ p w s e ∈ Icc (0:ℝ) (q * M * avg μ w₀ e) := by
  have h₀ (x : Ω) : 0 ≤ p e * w x e * s x (G.src e) ^ p e :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn _ _)) (pow_nonneg (hs _ _).1 _)
  have h₁ (x : Ω) : p e * w x e * s x (G.src e) ^ p e ≤ (q:ℝ) * M * w₀ x e := by
    rw [mul_assoc (q:ℝ)]
    exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hn _ _))
      (pow_le_one₀ (hs _ _).1 (hs _ _).2)).trans
      (mul_le_mul (Nat.cast_le.mpr (hp e)) (hw x e) (hn _ _) (Nat.cast_nonneg _))
  have hh := (hi e).const_mul ((q:ℝ) * M)
  have hj : Integrable (fun x => p e * w x e * s x (G.src e) ^ p e) μ := by
    apply hh.mono' ((measurable_const.mul (hme e)).mul ((hm _).pow_const _)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (h₀ x)]; exact h₁ x
  unfold current avg
  rw [← integral_const_mul]
  exact ⟨integral_nonneg h₀, integral_mono hj hh h₁⟩

omit [IsProbabilityMeasure μ] in
/-- Necessity uses only the availability of an empty mobile preparation with
the same initial weights, and a finite-window bound on catalyst amplification. -/
theorem necessary {p : E → ℕ} {w : F → ℝ → Ω → E → ℝ} {s : F → ℝ → Ω → V → ℝ}
    {q : ℕ} (hq : 0 < q) (hp : ∀ e, p e ≤ q)
    (law : ∀ f, G.MassLaw μ p (w f) (s f))
    (hempty : ∀ f, ∃ j, w j 0 = w f 0 ∧ ∀ i, i ≠ G.ground → ∀ x, s j 0 x i = 0)
    (growth : ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 < M ∧ ∀ f t, 0 < t → t < T →
      ∀ x e, w f t x e ≤ M * w f 0 x e)
    (hn : ∀ f t, 0 < t → ∀ x e, 0 ≤ w f t x e)
    (hs : ∀ f t, 0 < t → ∀ x i, s f t x i ∈ Icc (0:ℝ) 1)
    (hi : ∀ f e, Integrable (fun x => w f 0 x e) μ)
    (hm : ∀ f t, 0 < t → ∀ i, Measurable (fun x => s f t x i))
    (hme : ∀ f t, 0 < t → ∀ e, Measurable (fun x => w f t x e))
    (hr : Recovery μ s) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ f, G.Cuts (avg μ (w f 0)) χ := by
  classical
  obtain ⟨T,ht,ht'⟩ := hr (1/2) (by norm_num)
  obtain ⟨M,hM,hu⟩ := growth T ht
  refine ⟨(1/2)/((q:ℝ)*M*T),by positivity,?_⟩
  intro f S hg hne
  obtain ⟨j,hj,hz⟩ := hempty f
  have hk := G.cut_mass μ ht (law j)
    (fun t ht₀ ht₁ => G.current_le μ hp (hn j t ht₀) (hu j t ht₀ ht₁)
      (hs j t ht₀) (hi j) (hm j t ht₀) (hme j t ht₀)) S hg
  have hzero : (∑ i ∈ S, avg μ (s j 0) i) = 0 := by
    apply sum_eq_zero
    intro i hi'
    have hij : i ≠ G.ground := by rintro rfl; contradiction
    simp [avg,hz i hij]
  rw [hzero,sub_zero,hj] at hk
  obtain ⟨i,hi'⟩ := hne
  have hbound (k : V) : 1/2 ≤ avg μ (s j T) k := by linarith [ht' j T le_rfl k]
  have hsum := single_le_sum (f := fun k => avg μ (s j T) k)
    (fun k _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (hbound k)) hi'
  rw [div_le_iff₀ (by positivity)]
  exact ((hbound i).trans hsum).trans (hk.trans (by exact le_of_eq (by ring)))

end
end SpatialMemory.Transfer.Network

