module

public import SpatialMemory.SelectionMinimum
public import SpatialMemory.Fenchel

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]



theorem entropy_split {r q : S → ℝ} (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i) (v : S → ℝ) :
    entropy q v = entropy r v - entropy r q -
      (fun i => log (q i / r i)) ⬝ᵥ (v-q) := by
  unfold entropy dotProduct
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply]
  by_cases hv : v i = 0
  · rw [hv]; ring
  simp only [log_div hv (hq i).ne', log_div hv (hr i).ne', log_div (hq i).ne' (hr i).ne']
  ring

theorem entropy_positive {q v : S → ℝ} (hq : ∀ i, 0 < q i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ entropy q v ∧ (entropy q v = 0 → v = q) := by
  have hs (i : S) (_ : i ∈ Finset.univ) :
      0 ≤ v i * log (v i / q i) - v i + q i := by
    simpa using scalar_fenchel (hq i) (hv i) 0
  refine ⟨Finset.sum_nonneg hs,?_⟩
  intro he
  ext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg hs).mp he i (Finset.mem_univ i)
  by_contra hn
  rcases (hv i).eq_or_lt with h0 | h0
  · rw [← h0] at h
    simp at h
    exact (hq i).ne h.symm
  have hx : q i / v i ≠ 1 := by
    intro e
    exact hn (((div_eq_one_iff_eq h0.ne').mp e).symm)
  have hlt := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos (hq i) h0) hx) h0
  rw [mul_sub, mul_div_cancel₀ _ h0.ne', log_div (hq i).ne' h0.ne'] at hlt
  rw [log_div h0.ne' (hq i).ne'] at h
  linarith

namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)

/-- Local compatibility and global charge constraints on the padded state. -/
def Compatible (v : Ω → S → ℝ) : Prop :=
  (∀ i, Integrable (fun x => v x i) μ) ∧
  (∀ᵐ x ∂μ, ∀ k ∈ D.K (D.cell x), k ⬝ᵥ (v x - D.m x) = 0) ∧
  (∀ b ∈ D.T, (∫ x, D.L (D.cell x) b ⬝ᵥ v x ∂μ) =
    ∫ x, D.L (D.cell x) b ⬝ᵥ D.m x ∂μ)

/-- The logarithmic variable is a lift of one common weight, modulo local invariants. -/
def Selected (q : Ω → S → ℝ) : Prop :=
  D.Compatible μ q ∧ (∀ᵐ x ∂μ, ∀ i, 0 < q x i) ∧
  ∃ b ∈ D.T, ∀ᵐ x ∂μ, (fun i => log (q x i / D.r i)) - D.L (D.cell x) b ∈ D.K (D.cell x)

theorem splitting {q v : Ω → S → ℝ} (hq : D.Selected μ q) (hv : D.Compatible μ v) :
    ∃ f : Ω → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) = 0 ∧
      ∀ᵐ x ∂μ, entropy (q x) (v x) = entropy D.r (v x) - entropy D.r (q x) - f x := by
  obtain ⟨hc,hp,b,hb,hl⟩ := hq
  let c := fun j => D.L j b
  have hi := (D.integrate μ hv.1 c).1
  have hj := (D.integrate μ hc.1 c).1
  refine ⟨_,hi.sub hj,?_,?_⟩
  · rw [integral_sub' hi hj]
    exact sub_eq_zero.mpr ((hv.2.2 b hb).trans (hc.2.2 b hb).symm)
  · filter_upwards [hc.2.1,hv.2.1,hp,hl] with x h1 h2 h3 h4
    have he := congrArg₂ (fun a b : ℝ => a - b) (h2 _ h4) (h1 _ h4)
    rw [entropy_split D.refPos h3]
    simp only [Pi.sub_apply,c,sub_dotProduct,dotProduct_sub] at he ⊢
    linarith

theorem unique {q v : Ω → S → ℝ} (hq : D.Selected μ q) (hv : D.Selected μ v) :
    q =ᵐ[μ] v := by
  obtain ⟨f,hf,hf0,ef⟩ := D.splitting μ hq hv.1
  obtain ⟨g,hg,hg0,eg⟩ := D.splitting μ hv hq.1
  have hne : ∀ᵐ x ∂μ, 0 ≤ -(f x + g x) := by
    filter_upwards [ef,eg,hq.2.1,hv.2.1] with x h1 h2 h3 h4
    linarith [(entropy_positive h3 (fun i => (h4 i).le)).1,
      (entropy_positive h4 (fun i => (h3 i).le)).1]
  have he : (fun x => -(f x + g x)) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hne (hf.add hg).neg).mp
    rw [integral_neg,integral_add hf hg,hf0,hg0]; ring
  filter_upwards [ef,eg,hq.2.1,hv.2.1,he] with x h1 h2 h3 h4 h5
  change -(f x + g x) = 0 at h5
  apply (entropy_positive h4 (fun i => (h3 i).le)).2
  linarith [(entropy_positive h3 (fun i => (h4 i).le)).1,
    (entropy_positive h4 (fun i => (h3 i).le)).1]

theorem identity {q v : Ω → S → ℝ} (hq : D.Selected μ q) (hv : D.Compatible μ v)
    (hp : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i)
    (hi : Integrable (fun x => entropy D.r (q x)) μ)
    (hj : Integrable (fun x => entropy D.r (v x)) μ) :
    Integrable (fun x => entropy (q x) (v x)) μ ∧
    (∫ x, entropy (q x) (v x) ∂μ) =
      (∫ x, entropy D.r (v x) ∂μ) - (∫ x, entropy D.r (q x) ∂μ) ∧
    (∫ x, entropy D.r (q x) ∂μ) ≤ (∫ x, entropy D.r (v x) ∂μ) := by
  obtain ⟨f,hf,hf0,ef⟩ := D.splitting μ hq hv
  have h1 : Integrable (fun x => entropy (q x) (v x)) μ :=
    ((hj.sub hi).sub hf).congr (Filter.EventuallyEq.symm ef)
  have he : (∫ x, entropy (q x) (v x) ∂μ) =
      (∫ x, entropy D.r (v x) ∂μ) - (∫ x, entropy D.r (q x) ∂μ) := by
    have hd : Integrable (fun x => entropy D.r (v x) - entropy D.r (q x)) μ := hj.sub hi
    rw [integral_congr_ae ef, integral_sub hd hf, hf0,sub_zero,integral_sub hj hi]
  refine ⟨h1,he,sub_nonneg.mp ?_⟩
  rw [← he]
  apply integral_nonneg_of_ae
  filter_upwards [hq.2.1,hp] with x h1 h2
  exact (entropy_positive h1 h2).1

variable [IsProbabilityMeasure μ]

theorem int_entropy (b : S → ℝ) : Integrable (fun x => entropy D.r (D.Q b x)) μ := by
  obtain ⟨R,hR⟩ := D.Q_bound b
  have hc : IsCompact (Icc (0 : S → ℝ) (fun _ => R)) := isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (entropy_continuous D.refPos).continuousOn
  have hM : Measurable (D.Q b) := Measurable.of_eval (D.measQ b)
  exact Integrable.of_bound ((entropy_continuous D.refPos).measurable.comp hM).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun x => hC _ ⟨fun i => (D.positive b x i).le,hR x⟩)

theorem exists_selected :
    ∃ q, D.Selected μ q ∧ (∃ C, ∀ x i, q x i ≤ C) ∧
      Integrable (fun x => entropy D.r (q x)) μ := by
  obtain ⟨a,ha,hlo⟩ := D.minimum μ
  refine ⟨D.Q a,⟨⟨D.intQ μ a,Filter.Eventually.of_forall (D.local_pair a),
    D.charges μ ha hlo⟩,Filter.Eventually.of_forall (D.positive a),a,ha,?_⟩,
    D.Q_bound a,D.int_entropy μ a⟩
  apply Filter.Eventually.of_forall
  intro x
  have he : (fun i => log (D.Q a x i / D.r i)) = D.W a x := by
    ext i
    simp [Q,tilt,mul_div_cancel_left₀ _ (D.refPos i).ne']
  rw [he]
  exact D.Wmem a x

end Data
end
end SpatialMemory.Selection

