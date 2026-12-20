module

public import SpatialMemory.Strengthened

@[expose] public section
namespace SpatialMemory.Strength
open Set Filter Topology MeasureTheory
noncomputable section

variable {P I : Type} [Fintype P] [Fintype I]

/-- The index p denotes one piece, so distinct faces of a type have
separate coordinates. Inactive coordinates may be padded by fixed units. -/
def localChanges (R : P → Submodule ℝ (I → ℝ)) : Submodule ℝ (P × I → ℝ) where
  carrier := {v | ∀ p, (fun i => v (p,i)) ∈ R p}
  zero_mem' := fun p => (R p).zero_mem
  add_mem' := fun {_ _} hu hv p => (R p).add_mem (hu p) (hv p)
  smul_mem' := fun a _ hu p => (R p).smul_mem a (hu p)

/-- Redistribute mobiles without altering their weighted means. -/
def exchanges (μ : P → ℝ) (M : Set I) : Submodule ℝ (P × I → ℝ) where
  carrier := {v | (∀ p i, i ∉ M → v (p,i) = 0) ∧ ∀ i, ∑ p, μ p*v (p,i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    refine ⟨fun p i hi => by simp [hu.1 p i hi,hv.1 p i hi],fun i => ?_⟩
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hu.2 i,hv.2 i,add_zero]
  smul_mem' := by
    intro a u hu
    refine ⟨fun p i hi => by simp [hu.1 p i hi],fun i => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (μ _) a,← Finset.mul_sum,hu.2 i,mul_zero]

/-- Local stoichiometric changes plus all conservative mobile exchanges. -/
def patternSpace (μ : P → ℝ) (M : Set I) (R : P → Submodule ℝ (I → ℝ)) :=
  localChanges R ⊔ exchanges μ M

/-- A local reaction invariant supported on the missing coordinates, with
a common mobile coefficient across all positive-volume pieces. -/
def patternCertificate (M : Set I) (R : P → Submodule ℝ (I → ℝ))
    (Z : Set (P × I)) (w : P × I → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∀ j ∉ Z, w j = 0) ∧ (∃ j, 0 < w j) ∧
  (∀ p, ∀ v ∈ R p, ∑ i, w (p,i)*v i = 0) ∧
  (∀ i ∈ M, ∀ p q, w (p,i) = w (q,i))

variable {μ : P → ℝ} {M : Set I} {R : P → Submodule ℝ (I → ℝ)}
    {Z : Set (P × I)}

private theorem dualCertificate (hp : ∀ p, 0 < μ p)
    (f : StrongDual ℝ (P × I → ℝ))
    (hf : ∀ v ∈ patternSpace μ M R, f v = 0)
    (hpos : ∀ v : P × I → ℝ, (∀ i ∈ Z, 0 < v i) → 0 < f v) :
    ∃ w, patternCertificate M R Z w := by
  classical
  let e := fun j l : P × I => if l = j then (1:ℝ) else 0
  let w := fun j : P × I => f (e j)/μ j.1
  have he (j l : P × I) : e j l = if l = j then 1 else 0 := rfl
  have hn (j) : 0 ≤ f (e j) := signedSupport Z f hpos _ (fun i _ => by
    rw [he]; split <;> norm_num)
  have hn' (j) : 0 ≤ w j := div_nonneg (hn j) (hp _).le
  refine ⟨w,hn',?_,?_,?_,?_⟩
  · intro j hj
    have h := signedSupport Z f hpos (-e j) (fun i hi => by
      simp [he,show i ≠ j from ne_of_mem_of_not_mem hi hj])
    rw [map_neg] at h
    unfold w
    rw [show f (e j) = 0 by linarith [hn j],zero_div]
  · by_contra! h
    have h0 (j) : f (e j) = 0 := by
      by_contra hh
      exact (h j).not_gt (div_pos (lt_of_le_of_ne (hn j) (Ne.symm hh)) (hp _))
    have h1 : ∑ j, e j = 1 := by ext; simp [Finset.sum_apply,he]
    have h2 := hpos 1 (fun _ _ => one_pos)
    rw [← h1,map_sum] at h2
    simp [h0] at h2
  · intro p v hv
    let u := ∑ i, v i • e (p,i)
    have hm : u ∈ localChanges R := by
      intro q
      by_cases h : q = p
      · subst q
        convert hv using 1
        ext j
        simp [u,Finset.sum_apply,he]
      convert (R q).zero_mem using 1
      ext j
      simp [u,Finset.sum_apply,he,h]
    have hu := hf u (Submodule.mem_sup_left hm)
    unfold u at hu
    rw [map_sum] at hu
    simp only [map_smul,smul_eq_mul] at hu
    calc
      _ = (∑ i, v i*f (e (p,i)))/μ p := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        change f (e (p,i))/μ p*v i = _
        ring
      _ = 0 := by rw [hu,zero_div]
  · intro i hi p q
    let unit := fun p => (μ p)⁻¹ • e (p,i)
    have hit (p : P) (j : I) :
        ∑ r, μ r*unit p (r,j) = if j = i then 1 else 0 := by
      by_cases hj : j = i
      · subst j
        simp [unit,he,mul_ite,(hp p).ne']
      simp [unit,he,hj]
    have hm : unit p-unit q ∈ exchanges μ M := by
      refine ⟨fun r j hj => ?_,fun j => ?_⟩
      · simp [unit,he,show j ≠ i from ne_of_mem_of_not_mem hi hj |>.symm]
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hit,sub_self]
    have hu := hf _ (Submodule.mem_sup_right hm)
    simp only [unit,map_sub,map_smul,smul_eq_mul] at hu
    simpa only [w,div_eq_inv_mul] using sub_eq_zero.mp hu

/-- A certificate kills every compatible increment in the weighted pairing. -/
theorem certificatePairing {w v : P × I → ℝ}
    (hw : patternCertificate M R Z w) (hv : v ∈ patternSpace μ M R) :
    ∑ p, ∑ i, μ p*w (p,i)*v (p,i) = 0 := by
  obtain ⟨_,_,⟨⟨p₀,i₀⟩,_⟩,hl,hm⟩ := hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have h1 : ∑ p, ∑ i, μ p*w (p,i)*a (p,i) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    simp only [mul_assoc,← Finset.mul_sum,hl p _ (ha p),mul_zero]
  rw [h1,zero_add,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ M
  · calc
      _ = w (p₀,i)*(∑ p, μ p*b (p,i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [hm i hi p p₀]
        ring
      _ = 0 := by rw [hb.2 i,mul_zero]
  simp [hb.1 _ i hi]

private theorem positivePerturbation {J : Type} [Fintype J] {u v : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, u j = 0 → 0 < v j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 0 < u j+δ*v j := by
  have he (j : J) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < u j+δ*v j := by
    rcases (hu j).eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [← h,zero_add]
      exact mul_pos hδ (hv j h.symm)
    have hc : ContinuousAt (fun δ : ℝ => u j+δ*v j) 0 := by fun_prop
    exact (hc.eventually (Ioi_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and (eventually_all.mpr he)).exists

/-- The finite spatial alternative, for every positive choice of piece
volumes. The state u can in particular be the reference cut down to the
survivors. The witness q belongs to its exact compatibility class. -/
theorem patternAlternative (hp : ∀ p, 0 < μ p)
    (u : P × I → ℝ) (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, u j = 0 ↔ j ∈ Z) :
    (¬ ∃ w, patternCertificate M R Z w) ↔
       ∃ q : P × I → ℝ, (∀ j, 0 < q j) ∧ q-u ∈ patternSpace μ M R := by
  classical
  constructor
  · intro hn
    have h : ∃ v ∈ patternSpace μ M R, ∀ j ∈ Z, 0 < v j := by
      by_contra hv
      obtain ⟨f,hf,hpos⟩ := (spatialAlternative Z _).mp hv
      exact hn (dualCertificate hp f hf hpos)
    obtain ⟨v,hv,hv'⟩ := h
    obtain ⟨δ,_,hδ⟩ := positivePerturbation hu (fun j hj => hv' j ((hz j).mp hj))
    refine ⟨u+δ • v,hδ,?_⟩
    rw [add_sub_cancel_left]
    exact (patternSpace μ M R).smul_mem δ hv
  · rintro ⟨q,hq,hv⟩ ⟨w,hw⟩
    have h (p : P) (i : I) : μ p*w (p,i)*(q-u) (p,i) = μ p*w (p,i)*q (p,i) := by
      by_cases hi : (p,i) ∈ Z
      · simp [(hz _).mpr hi]
      simp [hw.2.1 _ hi]
    have hp' := certificatePairing hw hv
    simp only [h] at hp'
    have nn (p : P) (i : I) : 0 ≤ μ p*w (p,i)*q (p,i) :=
      mul_nonneg (mul_nonneg (hp p).le (hw.1 _)) (hq _).le
    obtain ⟨⟨p,i⟩,hi⟩ := hw.2.2.1
    exact (Finset.sum_pos' (fun r _ => Finset.sum_nonneg (fun s _ => nn r s))
      ⟨p,Finset.mem_univ _,Finset.sum_pos' (fun s _ => nn p s)
        ⟨i,Finset.mem_univ _,mul_pos (mul_pos (hp p) hi) (hq _)⟩⟩).ne' hp'

variable {C : Type} [Fintype C]

/-- Balanced reference fluxes, indexed by pairs of complexes.
Zero flux also encodes absent edges. -/
def complexBalanced (F : C → C → ℝ) : Prop :=
  ∀ c, ∑ d, F c d = ∑ d, F d c

/-- A face can be empty on one piece. -/
def closedFace (α : C → I → ℕ) (F : C → C → ℝ) (Z : Set I) : Prop :=
  ∀ c d, F c d ≠ 0 → (∃ i ∈ Z, 0 < α d i) → ∃ i ∈ Z, 0 < α c i

/-- Normalized activity of complex c at a profile u. -/
def faceActivity (α : C → I → ℕ) (r u : I → ℝ) (c : C) :=
  ∏ i, (u i/r i)^(α c i)

/-- A direct argument from complex balance replaces the directed-cycle
step. Weighted activity can only increase on each edge. The total increase
is zero, so at each complex the restricted fluxes still balance. -/
theorem stationaryFace (α : C → I → ℕ) (F : C → C → ℝ) (Z : Set I)
    (r u : I → ℝ) (hr : ∀ i, 0 < r i)
    (hu : ∀ i, (i ∈ Z → u i = 0) ∧ (i ∉ Z → u i = r i))
    (hn : ∀ c d, 0 ≤ F c d) (hb : complexBalanced F) (hz : closedFace α F Z) :
    complexBalanced (fun c d => F c d * faceActivity α r u c) := by
  classical
  let a := faceActivity α r u
  have zero (c) (hc : ∃ i ∈ Z, 0 < α c i) : a c = 0 := by
    obtain ⟨i,hi,h⟩ := hc
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(hu i).1 hi,zero_div,zero_pow h.ne'])
  have one (c) (hc : ¬ ∃ i ∈ Z, 0 < α c i) : a c = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ Z
    · have h : α c i = 0 := Nat.eq_zero_of_not_pos (fun hp => hc ⟨i,hi,hp⟩)
      rw [h,pow_zero]
    rw [(hu i).2 hi,div_self (hr i).ne',one_pow]
  have mono (c d) : F c d*a c ≤ F c d*a d := by
    by_cases h : F c d = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (hn c d)
    by_cases hd : ∃ i ∈ Z, 0 < α d i
    · rw [zero d hd,zero c (hz c d h hd)]
    rw [one d hd]
    by_cases hc : ∃ i ∈ Z, 0 < α c i
    · rw [zero c hc]; exact zero_le_one
    rw [one c hc]
  let b := fun c => (∑ d, F c d*a c) - ∑ d, F d c*a d
  have hn' (c) : 0 ≤ b c := by
    unfold b
    rw [← Finset.sum_mul,hb c,Finset.sum_mul]
    exact sub_nonneg.mpr (Finset.sum_le_sum fun d _ => mono d c)
  have hsum : ∑ c, b c = 0 := by
    unfold b
    rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_self]
  intro c
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hn' d)).mp
    hsum c (Finset.mem_univ c))

omit [Fintype I] in
/-- Mass-action species velocities vanish whenever the complex fluxes
balance, including at the stationary face. -/
theorem balancedVelocity (α : C → I → ℕ) (G : C → C → ℝ)
    (h : complexBalanced G) (i : I) :
    ∑ c, ∑ d, G c d*((α d i : ℝ)-α c i) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul,← Finset.sum_mul,h c]

/-- The spatial siphon alternative on arbitrary finite positive-volume
pieces. Each p can be a different face of the same type. Rates F are
the reference fluxes, so actual flux is F times normalized activity.
The local spaces R can be taken to be the spans of the reaction vectors. -/
theorem spatialSiphonFaces (hp : ∀ p, 0 < μ p)
    (α : P → C → I → ℕ) (F : P → C → C → ℝ) (r : P × I → ℝ)
    (hr : ∀ j, 0 < r j) (hrm : ∀ i ∈ M, ∀ p q, r (p,i) = r (q,i))
    (hn : ∀ p c d, 0 ≤ F p c d) (hb : ∀ p, complexBalanced (F p))
    (hz : ∀ p, closedFace (α p) (F p) {i | (p,i) ∈ Z})
    (hm : ∀ i ∈ M, ∀ p q, (p,i) ∈ Z ↔ (q,i) ∈ Z) :
    (¬ ∃ w, patternCertificate M R Z w) ↔
    ∃ u q : P × I → ℝ,
      (∀ j, (j ∈ Z → u j = 0) ∧ (j ∉ Z → u j = r j)) ∧
      (∀ i ∈ M, ∀ p q, u (p,i) = u (q,i)) ∧
      (∀ p i, ∑ c, ∑ d, F p c d *
        faceActivity (α p) (fun s => r (p,s)) (fun s => u (p,s)) c *
        ((α p d i : ℝ)-α p c i) = 0) ∧
      (∀ j, 0 < q j) ∧ q-u ∈ patternSpace μ M R := by
  classical
  constructor
  · intro h
    let u := fun j => if j ∈ Z then 0 else r j
    have hu (j) : 0 ≤ u j := by unfold u; split; exact le_rfl; exact (hr j).le
    have hz' (j) : u j = 0 ↔ j ∈ Z := by simp [u,(hr j).ne']
    have hu' (j) : (j ∈ Z → u j = 0) ∧ (j ∉ Z → u j = r j) :=
      ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩
    obtain ⟨q,hq,hv⟩ := (patternAlternative hp u hu hz').mp h
    refine ⟨u,q,hu',?_,?_,hq,hv⟩
    · intro i hi p q
      simp only [u,hm i hi p q,hrm i hi p q]
    intro p i
    exact balancedVelocity (α p) _ (stationaryFace (α p) (F p) _ _ _
      (fun s => hr (p,s)) (fun s => hu' (p,s)) (hn p) (hb p) (hz p)) i
  rintro ⟨u,q,hu,_,_,hq,hv⟩
  have h₁ (j) : 0 ≤ u j := by
    by_cases hj : j ∈ Z
    · rw [(hu j).1 hj]
    rw [(hu j).2 hj]; exact (hr j).le
  have h₂ (j) : u j = 0 ↔ j ∈ Z := by
    refine ⟨fun he => ?_,(hu j).1⟩
    by_contra hj
    exact (hr j).ne' ((hu j).2 hj |>.symm.trans he)
  exact (patternAlternative hp u h₁ h₂).mpr ⟨q,hq,hv⟩

end
end SpatialMemory.Strength

namespace SpatialMemory.Strength
open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {B I Ω : Type} [Fintype B] [Fintype I] [MeasurableSpace Ω]

private theorem occupied_ae {D : Type} [Finite D] (ν : Measure Ω) (t : Ω → D) :
    ∀ᵐ x ∂ν, ∃ᵐ y ∂ν, t y = t x := by
  have h : ∀ᵐ x ∂ν, ∀ d, (¬ ∃ᵐ y ∂ν, t y = d) → t x ≠ d := by
    rw [ae_all_iff]
    intro d
    by_cases h : ∃ᵐ y ∂ν, t y = d
    · exact ae_of_all _ (fun _ hn => (hn h).elim)
    filter_upwards [not_frequently.mp h] with x hx _
    exact hx
  filter_upwards [h] with x hx
  exact Classical.byContradiction fun hn => hx _ hn rfl

/-- A pattern lists precisely the occupied pairs of type and face. -/
def lawPattern {C : Type} (M : Set I) (α : B → C → I → ℕ)
    (F : B → C → C → ℝ) (A : Set (B × Set I)) (J : Set I) : Prop :=
  (∀ b, ∃ Z, (b,Z) ∈ A) ∧ (∃ l ∈ A, l.2.Nonempty) ∧
    ∀ l ∈ A, closedFace (α l.1) (F l.1) l.2 ∧ l.2 ∩ M = J

/-- Passing the finite test with respect to a family of allowed mobile
parts. Take all sets for attraction or all nonempty sets for persistence. -/
def passesPatterns {C : Type} (M : Set I) (α : B → C → I → ℕ)
    (F : B → C → C → ℝ) (R : B → Submodule ℝ (I → ℝ)) (allowed : Set (Set I)) : Prop :=
  ∀ (A : Set (B × Set I)) J, J ∈ allowed → lawPattern M α F A J →
    ∃ w, patternCertificate M (fun l : A => R l.val.1) {j | j.2 ∈ j.1.val.2} w

/-- Local inventories and common mobile charges compared against the
target at the same mark. The label t records the reaction type alone. -/
def lawCharges (ν : Measure Ω) (t : Ω → B) (M : Set I)
    (R : B → Submodule ℝ (I → ℝ)) (u q : Ω → I → ℝ) : Prop :=
  (∀ᵐ x ∂ν, ∀ k : I → ℝ, (∀ i ∈ M, k i = 0) →
    (∀ v ∈ R (t x), ∑ i, k i*v i = 0) → ∑ i, k i*(u x i-q x i) = 0) ∧
  (∀ b : B → I → ℝ, (∀ d, ∀ v ∈ R d, ∑ i, b d i*v i = 0) →
    (∀ i ∈ M, ∀ d d', b d i = b d' i) →
    Integrable (fun x => ∑ i, b (t x) i*(u x i-q x i)) ν ∧
    (∫ x, ∑ i, b (t x) i*(u x i-q x i) ∂ν) = 0)

/-- Random choice of resident coordinates is allowed in a limiting law.
A type-level lift is obtained by choosing one occupied face of each type.
All other choices differ from that lift by a resident inventory. -/
theorem excludeLawCertificate (ν : Measure Ω) (t : Ω → B) (M : Set I)
    (R : B → Submodule ℝ (I → ℝ)) (u q : Ω → I → ℝ)
    (hq : ∀ᵐ x ∂ν, ∀ i, 0 < q x i) (charge : lawCharges ν t M R u q)
    (A : Set (B × Set I)) (occ : ∀ l, l ∈ A ↔ ∃ᵐ x ∂ν, (t x,{i | u x i = 0}) = l)
    (full : ∀ d, ∃ Z, (d,Z) ∈ A)
    (w : A × I → ℝ) (hw : patternCertificate M (fun l : A => R l.val.1)
      {j | j.2 ∈ j.1.val.2} w) : False := by
  let tag := fun x => (t x,{i | u x i = 0})
  have ht : ∀ᵐ x ∂ν, tag x ∈ A := by
    filter_upwards [occupied_ae ν tag] with x hx
    exact (occ _).mpr hx
  choose Z hZ using full
  let pick : B → A := fun d => ⟨(d,Z d),hZ d⟩
  let b := fun d i => w (pick d,i)
  let W := fun x i => if h : tag x ∈ A then w (⟨tag x,h⟩,i) else 0
  obtain ⟨nn,supp,⟨⟨l,i⟩,hi⟩,inv,cm⟩ := hw
  obtain ⟨hint,hb⟩ := charge.2 b (fun d => inv (pick d))
    (fun j hj d d' => cm j hj _ _)
  have cert : ∀ᵐ x ∂ν, ∀ j, 0 ≤ W x j ∧ (u x j ≠ 0 → W x j = 0) := by
    filter_upwards [ht] with x hx j
    simp only [W,dite_eq_left hx]
    exact ⟨nn _,fun h => supp _ h⟩
  have seen : ∃ᵐ x ∂ν, ∃ j, W x j ≠ 0 := by
    apply ((occ _).mp l.property).mono
    intro x hx
    change tag x = l.val at hx
    have hm : tag x ∈ A := hx.symm ▸ l.property
    refine ⟨i,?_⟩
    simp only [W,dite_eq_left hm,show (⟨tag x,hm⟩ : A) = l from Subtype.ext hx]
    exact hi.ne'
  have inv' : ∀ᵐ x ∂ν, ∑ j, (W x j-b (t x) j)*(u x j-q x j) = 0 := by
    filter_upwards [ht,charge.1] with x hx h
    apply h (fun j => W x j-b (t x) j)
    · intro j hj
      simp only [W,dite_eq_left hx]
      exact sub_eq_zero.mpr (cm j hj _ _)
    intro v hv
    simp only [W,dite_eq_left hx,b,sub_mul,Finset.sum_sub_distrib,
      inv ⟨tag x,hx⟩ v hv,inv (pick (t x)) v hv,sub_self]
  apply noBlockedLaw ν u q W (fun x => b (t x)) hq cert seen inv' hb
  apply hint.neg.congr
  filter_upwards [cert,inv'] with x hw' hx
  have h0 (j) : W x j*u x j = 0 := by
    by_cases h : u x j = 0
    · simp [h]
    simp [(hw' j).2 h]
  simp only [sub_mul,Finset.sum_sub_distrib] at hx
  change -(∑ j, b (t x) j*(u x j-q x j)) = _
  rw [← sub_eq_zero.mp hx]
  simp only [mul_sub,h0,zero_sub,Finset.sum_neg_distrib,neg_neg]

/-- The finite pattern test rules out the relevant random boundary laws.
With all patterns, every coordinate is positive almost surely. With just
nonempty mobile parts, any vanished mobile yields a contradiction. -/
theorem patternLawPositive {C : Type} {allowed : Set (Set I)}
    (ν : Measure Ω) (t : Ω → B) (M : Set I) (R : B → Submodule ℝ (I → ℝ))
    (α : B → C → I → ℕ) (F : B → C → C → ℝ)
    (u q : Ω → I → ℝ) (r m : I → ℝ)
    (test : passesPatterns M α F R allowed)
    (types : ∀ b, ∃ᵐ x ∂ν, t x = b)
    (hr : ∀ i, 0 < r i) (hq : ∀ᵐ x ∂ν, ∀ i, 0 < q x i)
    (charge : lawCharges ν t M R u q)
    (hn : ∀ᵐ x ∂ν, ∀ i, 0 ≤ u x i)
    (hm : ∀ᵐ x ∂ν, ∀ i ∈ M, u x i = m i)
    (eq : ∀ᵐ x ∂ν, ∀ c d, F (t x) c d ≠ 0 →
      faceActivity (α (t x)) r (u x) c = faceActivity (α (t x)) r (u x) d)
    (ha : {i | m i = 0} ∩ M ∈ allowed) : ∀ᵐ x ∂ν, ∀ i, 0 < u x i := by
  let tag := fun x => (t x,{i | u x i = 0})
  let A : Set (B × Set I) := {l | ∃ᵐ x ∂ν, tag x = l}
  have ht : ∀ᵐ x ∂ν, tag x ∈ A := occupied_ae ν tag
  have full (b) : ∃ Z, (b,Z) ∈ A := by
    obtain ⟨x,hx,ho⟩ := ((types b).and_eventually ht).exists
    subst b
    exact ⟨_,ho⟩
  have face (l : B × Set I) (hl : l ∈ A) :
      closedFace (α l.1) (F l.1) l.2 ∧ l.2 ∩ M = {i | m i = 0} ∩ M := by
    change ∃ᵐ x ∂ν, tag x = l at hl
    obtain ⟨x,hx,h1,h2⟩ := (hl.and_eventually (eq.and hm)).exists
    subst l
    constructor
    · rintro c d he ⟨i,hi,hi'⟩
      obtain ⟨j,hj,hj'⟩ := faceSiphon (fun s => u x s/r s) _ _ (h1 c d he)
        i hi' (by change u x i = 0 at hi; rw [hi,zero_div])
      exact ⟨j,(div_eq_zero_iff.mp hj').resolve_right (hr j).ne',hj⟩
    ext i
    by_cases hi : i ∈ M
    · simp [tag,hi,h2 i hi]
    simp [hi]
  filter_upwards [ht,hn] with x hx h0 i
  apply lt_of_le_of_ne (h0 i)
  intro hi
  obtain ⟨w,hw⟩ := test A _ ha ⟨full,⟨tag x,hx,i,hi.symm⟩,face⟩
  exact excludeLawCertificate ν t M R u q hq charge A (fun _ => Iff.rfl) full w hw

end
end SpatialMemory.Strength
