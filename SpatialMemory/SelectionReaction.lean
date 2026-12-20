module

public import SpatialMemory.SelectionEntropy

@[expose] public section
namespace SpatialMemory.Selection

open Real Set MeasureTheory
noncomputable section
variable {Ω P S : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype S]


variable {E : Type*} [Fintype E]

def mono (u : S → ℝ) (a : S → ℕ) : ℝ := ∏ i, u i ^ a i

/-- A weight on the active list annihilates each enabled reaction increment.
It is extended by zero off that list. -/
def Invariant (α β : E → S → ℕ) (A : Set S) (F : Set E) (w : S → ℝ) : Prop :=
  (∀ i ∉ A, w i = 0) ∧
    ∀ e ∈ F, (∑ i, (α e i : ℝ)*w i) = ∑ i, (β e i : ℝ)*w i

/-- Local vertex balance written against arbitrary scalar tests on complexes. -/
def Balance (α β : E → S → ℕ) (k : E → ℝ) (r : S → ℝ) : Prop :=
  ∀ ψ : (S → ℕ) → ℝ,
    (∑ e, k e * mono r (α e) * ψ (α e)) = ∑ e, k e * mono r (α e) * ψ (β e)

def reaction (α β : E → S → ℕ) (k : E → ℝ) (u : S → ℝ) (i : S) : ℝ :=
  ∑ e, k e * mono u (α e) * ((β e i : ℝ) - α e i)

open Classical in
def restrictActive (A : Set S) (q : S → ℝ) := fun i => if i ∈ A then q i else 0

theorem stationary {r q : S → ℝ} {α β : E → S → ℕ} {A : Set S} {F : Set E}
    {k : E → ℝ} (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i)
    (he : ∀ e, k e ≠ 0 → e ∈ F) (ha : ∀ e ∈ F, ∀ i ∉ A, α e i = 0)
    (hb : Balance α β k r)
    (hw : Invariant α β A F (fun i => log (q i / r i))) (i : S) :
    reaction α β k (restrictActive A q) i = 0 := by
  classical
  let M := fun a : S → ℕ => exp (∑ j, (a j : ℝ)*log (q j/r j))
  have hm (e : E) (h : e ∈ F) :
      mono (restrictActive A q) (α e) = mono r (α e)*M (α e) := by
    unfold mono M
    rw [Real.exp_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ A
    · rw [Real.exp_nat_mul,exp_log (div_pos (hq j) (hr j)),← mul_pow,
        mul_div_cancel₀ _ (hr j).ne']
      simp [restrictActive,hj]
    simp [ha e h j hj]
  have hbal := hb (fun a => M a * (a i : ℝ))
  unfold reaction
  apply Eq.trans _ (sub_eq_zero.mpr hbal.symm)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hk : k e = 0
  · simp [hk]
  have hM : M (α e) = M (β e) := congrArg exp (hw.2 e (he e hk))
  rw [hm e (he e hk),hM]
  ring

namespace Data
variable (D : Data Ω P S) (μ : Measure Ω)

/-- Algebraic realization of the local and shared spaces on the types of positive volume. -/
structure Realizes (α β : E → S → ℕ) (A : P → Set S) (F : P → Set E) : Prop where
  present : ∀ j, μ {x | D.cell x = j} ≠ 0
  active : ∀ j, D.mobile ⊆ A j
  padded : ∀ x i, i ∉ A (D.cell x) → D.m x i = D.r i
  enabled : ∀ j e, e ∈ F j → ∀ i ∉ A j, α e i = 0 ∧ β e i = 0
  localSpace : ∀ j w, w ∈ D.K j ↔ Invariant α β (A j) (F j) w ∧ ∀ i ∈ D.mobile, w i = 0
  commonSpace : ∀ b, b ∈ D.T ↔ (∀ i ∉ D.mobile, b i = 0) ∧
    ∀ j, ∃ w, Invariant α β (A j) (F j) w ∧ ∀ i ∈ D.mobile, w i = b i
  lifted : ∀ j b, b ∈ D.T → Invariant α β (A j) (F j) (D.L j b)

def Target (α β : E → S → ℕ) (A : P → Set S) (F : P → Set E)
    (q : Ω → S → ℝ) : Prop :=
  D.Compatible μ q ∧ (∀ᵐ x ∂μ, ∀ i, 0 < q x i) ∧
  (∃ c : S → ℝ, ∀ᵐ x ∂μ, ∀ i ∈ D.mobile, q x i = c i) ∧
  (∀ᵐ x ∂μ, Invariant α β (A (D.cell x)) (F (D.cell x)) (fun i => log (q x i / D.r i)))

variable {α β : E → S → ℕ} {A : P → Set S} {F : P → Set E}

omit [Fintype E] in
theorem target_iff (h : D.Realizes μ α β A F) (q : Ω → S → ℝ) :
    D.Target μ α β A F q ↔ D.Selected μ q := by
  classical
  constructor
  · rintro ⟨hc,hp,⟨c,hc'⟩,hi⟩
    let b := fun i => if i ∈ D.mobile then log (c i / D.r i) else 0
    have hb : b ∈ D.T := by
      apply (h.commonSpace b).2
      refine ⟨fun i hi => by simp [b,hi],?_⟩
      intro j
      have hex : ∃ x, D.cell x = j ∧ (∀ i ∈ D.mobile, q x i = c i) ∧
          Invariant α β (A j) (F j) (fun i => log (q x i / D.r i)) := by
        by_contra! hn
        apply h.present j
        have hn' : ∀ᵐ x ∂μ, D.cell x ≠ j := by
          filter_upwards [hc',hi] with x hx hy
          intro he
          exact hn x he hx (by rwa [← he])
        simpa using ae_iff.mp hn'
      obtain ⟨x,_,he,hv⟩ := hex
      exact ⟨_,hv,fun i hi => by simp [b,hi,he i hi]⟩
    refine ⟨hc,hp,b,hb,?_⟩
    filter_upwards [hc',hi] with x hx hy
    apply (h.localSpace _ _).2
    have hl := h.lifted (D.cell x) b hb
    refine ⟨⟨fun i hi => by simp [hy.1 i hi,hl.1 i hi],?_⟩,?_⟩
    · intro e he
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      rw [hy.2 e he,hl.2 e he]
    · intro i hi
      rw [Pi.sub_apply,D.lift _ _ hb i hi,hx i hi]
      simp [b,hi]
  · rintro ⟨hc,hp,b,hb,hl⟩
    refine ⟨hc,hp,⟨fun i => D.r i * exp (b i),?_⟩,?_⟩
    · filter_upwards [hp,hl] with x hx hy
      intro i hi
      have hz := D.noMobile _ _ hy i hi
      rw [Pi.sub_apply,D.lift _ _ hb i hi] at hz
      rw [← sub_eq_zero.mp hz,exp_log (div_pos (hx i) (D.refPos i)),
        mul_div_cancel₀ _ (D.refPos i).ne']
    · filter_upwards [hl] with x hx
      have h1 := ((h.localSpace _ _).mp hx).1
      have h2 := h.lifted (D.cell x) b hb
      constructor
      · intro i hi
        have he := h1.1 i hi
        rw [Pi.sub_apply,h2.1 i hi,sub_zero] at he
        exact he
      · intro e he
        have hv := h1.2 e he
        simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at hv
        rw [h2.2 e he] at hv
        exact sub_left_inj.mp hv

/-- Entropy selection at fixed active lists, with the initial conserved
quantities represented by an arbitrary bounded positive compatible witness. -/
theorem equilibrium [IsProbabilityMeasure μ] (h : D.Realizes μ α β A F) (k : Ω → E → ℝ)
    (he : ∀ᵐ x ∂μ, ∀ e, k x e ≠ 0 → e ∈ F (D.cell x))
    (hb : ∀ᵐ x ∂μ, Balance α β (k x) D.r) :
    ∃ q, D.Target μ α β A F q ∧ (∃ C, ∀ x i, q x i ≤ C) ∧
      Integrable (fun x => entropy D.r (q x)) μ ∧
      (∀ᵐ x ∂μ, ∀ i ∉ A (D.cell x), q x i = D.r i) ∧
      (∀ᵐ x ∂μ, ∀ i, reaction α β (k x) (restrictActive (A (D.cell x)) (q x)) i = 0) ∧
      (∀ u, D.Target μ α β A F u → u =ᵐ[μ] q) ∧
      ∀ v, D.Compatible μ v → (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) →
        Integrable (fun x => entropy D.r (v x)) μ →
        Integrable (fun x => entropy (q x) (v x)) μ ∧
        (∫ x, entropy (q x) (v x) ∂μ) =
          (∫ x, entropy D.r (v x) ∂μ) - (∫ x, entropy D.r (q x) ∂μ) ∧
        (∫ x, entropy D.r (q x) ∂μ) ≤ ∫ x, entropy D.r (v x) ∂μ := by
  obtain ⟨q,hq,hC,hi⟩ := D.exists_selected μ
  have ht := (D.target_iff μ h q).mpr hq
  refine ⟨q,ht,hC,hi,?_,?_,fun u hu => D.unique μ ((D.target_iff μ h u).mp hu) hq,
    fun v hv hp => D.identity μ hq hv hp hi⟩
  · filter_upwards [ht.2.2.2,ht.2.1] with x hx hy
    intro i hi'
    have e := congrArg exp (hx.1 i hi')
    rw [exp_log (div_pos (hy i) (D.refPos i)),exp_zero] at e
    exact (div_eq_one_iff_eq (D.refPos i).ne').mp e
  · filter_upwards [he,hb,ht.2.2.2,ht.2.1] with x hx hy hw hp
    exact stationary D.refPos hp hx (fun e hE i hi' =>
      (h.enabled _ e hE i hi').1) hy hw

end Data
end
end SpatialMemory.Selection

