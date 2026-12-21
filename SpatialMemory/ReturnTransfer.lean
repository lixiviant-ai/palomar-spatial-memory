module

public import SpatialMemory.Strengthened
public import SpatialMemory.TransferLayers
public import SpatialMemory.TransferPhysical

@[expose] public section
namespace SpatialMemory.Strength
open Set MeasureTheory Transfer Transfer.Network
open scoped Classical
noncomputable section

variable {V E L Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]

/-- Directed transfer current with the reservoir held fixed. -/
def edgeField (G : Network V E) (j : E → ℝ) (i : V) : ℝ :=
  if i = G.ground then 0 else
    ∑ e, ((if i = G.dst e then j e else 0) - (if i = G.src e then j e else 0))

/-- Testing the actual vertex field against b gives the edge expression.
Only the reservoir coefficient has to vanish. -/
theorem edgePair (G : Network V E) (j : E → ℝ) (b : V → ℝ) (hb : b G.ground = 0) :
    ∑ i, b i*edgeField G j i = ∑ e, (b (G.dst e)-b (G.src e))*j e := by
  have h (i : V) : b i*edgeField G j i =
      ∑ e, b i*((if i = G.dst e then j e else 0)-(if i = G.src e then j e else 0)) := by
    by_cases hi : i = G.ground
    · simp [hi,hb]
    simp only [edgeField,ite_eq_right hi,Finset.mul_sum]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_sub,Finset.sum_sub_distrib,mul_ite,sub_mul]

def transferField (G : Network V E) (p : E → ℕ) (w : E → ℝ) (s : V → ℝ) :=
  edgeField G (fun e => (p e:ℝ)*w e*s (G.src e)^p e)

omit [Fintype V] in
/-- At a lower face all outgoing currents vanish. At the upper face
the outgoing currents are maximal, and the balanced reference currents
cancel. The entire argument is pointwise in the catalyst loading. -/
theorem transferFaces (G : Network V E) (p : E → ℕ) (w : E → ℝ) (s : V → ℝ)
    (hp : ∀ e, 0 < p e) (hw : ∀ e, 0 ≤ w e) (hb : G.Balanced p w)
    {H : ℝ} (hs : ∀ i, s i ∈ Icc (0:ℝ) H) (i : V) :
    (s i = 0 → 0 ≤ transferField G p w s i) ∧
    (s i = H → transferField G p w s i ≤ 0) := by
  unfold transferField edgeField
  by_cases hi : i = G.ground
  · simp [hi]
  rw [ite_eq_right hi]
  have hn (e) : 0 ≤ (p e:ℝ)*w e := mul_nonneg (Nat.cast_nonneg _) (hw e)
  constructor
  · intro h
    apply Finset.sum_nonneg
    intro e _
    have h0 : (if i = G.src e then (p e:ℝ)*w e*s (G.src e)^p e else 0) = 0 := by
      split
      · rename_i h'
        rw [← h',h,zero_pow (hp e).ne',mul_zero]
      rfl
    rw [h0,sub_zero]
    split
    · exact mul_nonneg (hn e) (pow_nonneg (hs _).1 _)
    exact le_rfl
  intro h
  let B := fun (k : ℕ) (v : V) => if i = v then (k:ℝ)*H^k else 0
  apply le_trans _ (hb B).le
  apply Finset.sum_le_sum
  intro e _
  unfold B
  rw [mul_sub]
  apply sub_le_sub
  · split
    · rw [mul_left_comm (w e),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs _).1 (hs _).2 _) (hn e)
    simp
  split
  · rename_i h'
    dsimp only
    rw [← h',h]; exact le_of_eq (by ring)
  simp

/-- The only comparison input is the ordinary inward-pointing rectangle
principle for the trajectory, including its initial trace. -/
def RectangleComparison (R : ℝ → Ω → (V → ℝ) → V → ℝ)
    (s : ℝ → Ω → V → ℝ) (U : V → ℝ) : Prop :=
  (∀ x i, s 0 x i ∈ Icc (0:ℝ) (U i)) →
  (∀ t > 0, ∀ x v, (∀ i, v i ∈ Icc (0:ℝ) (U i)) → ∀ i,
    (v i = 0 → 0 ≤ R t x v i) ∧ (v i = U i → R t x v i ≤ 0)) →
  ∀ t ≥ 0, ∀ x i, s t x i ∈ Icc (0:ℝ) (U i)

variable (G : Layers V E L)

def layerWeight (J : E → ℝ) (v : V → ℝ) (e : E) :=
  J e*G.factor v (G.layer e)

def layerField (J : E → ℝ) (v : V → ℝ) (i : V) :=
  (G.order i:ℝ)*transferField G.toNetwork (G.power ∘ G.layer)
    (layerWeight G J v) (G.activity v) i

omit [MeasurableSpace Ω] in
theorem layerBox (J : Ω → E → ℝ) (u : ℝ → Ω → V → ℝ)
    (hj : ∀ x e, 0 ≤ J x e) (hb : ∀ x, G.Balanced (J x))
    (hn : ∀ i, 0 < G.order i) (hp : ∀ l, 0 < G.power l) (hr : ∀ i, 0 < G.ref i)
    {U : V → ℝ} {H : ℝ} (box : ∀ i, G.activity U i = H)
    (init : ∀ x i, u 0 x i ∈ Icc (0:ℝ) (U i))
    (compare : RectangleComparison (fun _ x => layerField G (J x)) u U) :
    ∀ t ≥ 0, ∀ x i, u t x i ∈ Icc (0:ℝ) (U i) := by
  apply compare init
  intro t _ x v hv i
  have hs (j) : G.activity v j ∈ Icc (0:ℝ) H := by
    have h₀ := div_nonneg (hv j).1 (hr j).le
    exact ⟨pow_nonneg h₀ _,(pow_le_pow_left₀ h₀
      (div_le_div_of_nonneg_right (hv j).2 (hr j).le) _).trans_eq (box j)⟩
  have hw (e) : 0 ≤ layerWeight G (J x) v e := mul_nonneg (hj x e)
    (Finset.prod_nonneg fun j _ => pow_nonneg (div_nonneg (hv j).1 (hr j).le) _)
  have hbal : G.toNetwork.Balanced (G.power ∘ G.layer) (layerWeight G (J x) v) := by
    intro b
    apply Eq.trans _ (hb x (fun l j => -G.factor v l*b (G.power l) j))
    apply Finset.sum_congr rfl
    intro e _
    dsimp [layerWeight]
    ring
  have h := transferFaces G.toNetwork _ _ _ (fun e => hp (G.layer e)) hw hbal hs i
  constructor
  · intro hi
    apply mul_nonneg (Nat.cast_nonneg _)
    exact h.1 (by unfold Layers.activity; rw [hi,zero_div,zero_pow (hn i).ne'])
  intro hi
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
  apply h.2
  rw [← box i]
  unfold Layers.activity
  rw [hi]

/-- The normalized scalar truncation test of the stoichiometric field
equals the edge sum used by the order descent. -/
theorem layerTestIdentity (J : E → ℝ) (u b : V → ℝ) (hn : ∀ i, 0 < G.order i)
    (ground : b G.ground ≤ u G.ground) :
    -(∑ i, if u i < b i then layerField G J u i / (G.order i:ℝ) else 0) =
      G.test J u b := by
  let c := fun i => if u i < b i then (1:ℝ) else 0
  let j := fun e => ((G.power (G.layer e)):ℝ) * layerWeight G J u e *
    (G.activity u (G.src e))^(G.power (G.layer e))
  have eq (i) : (if u i < b i then layerField G J u i / (G.order i:ℝ) else 0) =
      c i * edgeField G.toNetwork j i := by
    by_cases h : u i < b i
    · have hne : (G.order i:ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
      simp only [h,ite_true,layerField,mul_div_cancel_left₀ _ hne,c,one_mul]
      rfl
    simp [c,h]
  simp only [eq]
  rw [edgePair _ _ _ (by simp [c,not_lt.mpr ground]),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [c,j,layerWeight]
  ring

/-- The weak scalar convex chain inequality on the actual vertex RHS. -/
def VertexTruncation (μ : Measure Ω) (J : Ω → E → ℝ) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) : Prop :=
  ∀ f (b : V → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ G.ref i) →
    let d := fun t x => ∑ i, (A f x).indicator
      (fun j => max 0 (b j - u f t x j) / (G.order j:ℝ)) i
    (∀ t, 0 < t → Integrable (d t) μ) ∧
    ∀ s t, 0 < s → s ≤ t →
      let flux := fun (r : ℝ) (x : Ω) => -(∑ i, if u f r x i < b i then layerField G (J x) (u f r x) i / (G.order i:ℝ) else 0)
      (∀ᵐ r ∂volume.restrict (Icc s t), Integrable (flux r) μ) ∧
      IntegrableOn (fun r => ∫ x, flux r x ∂μ) (Icc s t) volume ∧
      (∫ x, d t x ∂μ) - (∫ x, d s x ∂μ) ≤ ∫ r in Icc s t, ∫ x, flux r x ∂μ

/-- Theorem 5.1, descending orders, starting with finite-window activation.
The diffusion inputs are the scalar truncation test and a unit heat delay
for higher orders. No late lower-tail or persistence assumption is used. -/
theorem layerTail [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : F → Ω → Set V} {u : F → ℝ → Ω → V → ℝ} {J : Ω → E → ℝ}
    (hn : ∀ i, 0 < G.order i) (hr : ∀ i, 0 < G.ref i)
    (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i)
    (hj : ∀ x e, 0 ≤ J x e) (hb : ∀ x, G.Balanced (J x))
    (hg : ∀ f t, ∀ x, G.ref G.ground ≤ u f t x G.ground)
    (ht : VertexTruncation G μ J A u)
    (heat : HigherHeat μ A u G.order)
    (ha : Act μ A u) : Tail μ A u := by
  apply G.activation_to_tail hn hr hu hj hb _ heat ha
  intro f b h
  obtain ⟨hi,hb'⟩ := ht f b h
  refine ⟨hi,?_⟩
  intro s t hs hst
  have eq (r x) := layerTestIdentity G (J x) (u f r x) b hn
    ((h G.ground).2.trans (hg f r x))
  simpa only [eq] using hb' s t hs hst

section Grounded
variable (N : Network V E) (μ : Measure Ω)

/-- Spatially constant tests of the grounded system follow from the
coordinate mass equations. No assumption about cut currents is used. -/
theorem transferMassLaw (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ)
    (cont : ∀ i, ContinuousOn (fun t => avg μ (s t) i) (Ici 0))
    (flux : ∀ t > 0, ∀ e, Integrable (fun x => p e*w t x e*s t x (N.src e)^p e) μ)
    (mass : ∀ t > 0, ∀ i, HasDerivAt (fun r => avg μ (s r) i)
      (∫ x, transferField N p (w t x) (s t x) i ∂μ) t) :
    N.MassLaw μ p w s := by
  intro b hb
  refine ⟨continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (cont i)),?_⟩
  intro t ht
  let j := fun x e => (p e:ℝ)*w t x e*s t x (N.src e)^p e
  have hj (i) : Integrable (fun x => edgeField N (j x) i) μ := by
    unfold edgeField
    by_cases hi : i = N.ground
    · simp [hi]
    simp only [ite_eq_right hi]
    apply integrable_finsetSum
    intro e _
    have sel (k : V) : Integrable (fun x => if i = k then j x e else 0) μ := by
      by_cases hk : i = k
      · simp only [ite_eq_left hk]
        exact flux t ht e
      simp [hk]
    exact (sel (N.dst e)).sub (sel (N.src e))
  have eq : ∑ i, b i*(∫ x, edgeField N (j x) i ∂μ) =
      ∑ e, (b (N.dst e)-b (N.src e))*N.current μ p (w t) (s t) e := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hj i).const_mul (b i))]
    simp_rw [edgePair _ _ _ hb]
    rw [integral_finsetSum _ (fun e _ => (flux t ht e).const_mul (b (N.dst e)-b (N.src e)))]
    simp only [integral_const_mul,current]
  rw [← eq]
  exact HasDerivAt.fun_sum fun i _ => (mass t ht i).const_mul (b i)

theorem transferQuadratic (p : E → ℕ) (w : E → ℝ) (s : V → ℝ)
    (hg : s N.ground = 1) :
    (∑ i, (1-s i)*transferField N p w s i) = N.loss p w s := by
  unfold transferField
  rw [edgePair _ _ (fun i => 1-s i) (by simp [hg])]
  unfold loss
  apply Finset.sum_congr rfl
  intro e _
  ring

open Real in
/-- The power-deficit variance is controlled by the original variance
with the sharp Lipschitz factor. This avoids a separate Sobolev chain rule. -/
theorem powerFluctuation [IsProbabilityMeasure μ]
    (s : Ω → V → ℝ) (hs : ∀ x i, s x i ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, Measurable (fun x => s x i)) {q : ℕ} (hq : 0 < q) :
    fluct μ (fun x => deficit q (s x)) ≤ (((q:ℝ)+1)/2)^2*fluct μ s := by
  let v := fun x => deficit q (s x)
  let c := deficit q (avg μ s)
  let a := (((q:ℝ)+1)/2)^2
  have int (f : Ω → ℝ) (h : Measurable f) (b : ∀ x, f x ∈ Icc (0:ℝ) 1) :
      Integrable f μ ∧ Integrable (fun x => f x^2) μ := by
    constructor
    · refine Integrable.of_bound h.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_eq_abs,abs_of_nonneg (b x).1]
      exact (b x).2
    refine Integrable.of_bound (h.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (b x).1 (b x).2
  have hsi (i) := int _ (hm i) (fun x => hs x i)
  have iv (i) : Integrable (fun x => v x i) μ ∧ Integrable (fun x => v x i^2) μ := by
    apply int _ (measurable_const.sub ((hm i).sqrt.pow_const (q+1)))
    intro x
    obtain ⟨h₁,h₂⟩ := deficit_controls (hs x) hq i
    exact ⟨(sub_nonneg.mpr (hs x i).2).trans h₁,h₂⟩
  have im (f : Ω → ℝ) (h : Integrable f μ ∧ Integrable (fun x => f x^2) μ) (m : ℝ) :
      Integrable (fun x => (m-f x)^2) μ ∧
      (∫ x, (m-f x)^2 ∂μ) = m^2-2*m*(∫ x, f x ∂μ)+(∫ x, f x^2 ∂μ) := by
    simp_rw [sub_sq]
    have h' : Integrable (fun x => m^2-2*m*f x) μ :=
      (integrable_const _).sub (h.1.const_mul _)
    refine ⟨h'.add h.2,?_⟩
    rw [integral_add h' h.2,integral_sub (integrable_const _) (h.1.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
  have av (i) : avg μ s i ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun x => (hs x i).1),?_⟩
    simpa [avg] using integral_mono (hsi i).1 (integrable_const 1) (fun x => (hs x i).2)
  have root {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : √x ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _, by simpa using sqrt_le_sqrt h.2⟩
  change fluct μ v ≤ a*fluct μ s
  unfold fluct
  rw [integral_finsetSum _ (fun i _ => (im _ (iv i) _).1),
    integral_finsetSum _ (fun i _ => (im _ (hsi i) _).1),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hc := im _ (iv i) (c i)
  apply le_trans (b := ∫ x, (c i-v x i)^2 ∂μ)
  · rw [(im _ (iv i) _).2,hc.2]
    unfold avg
    linarith only [sq_nonneg (c i-(∫ x, v x i ∂μ))]
  rw [← integral_const_mul]
  apply integral_mono hc.1 ((im _ (hsi i) _).1.const_mul a)
  intro x
  have h := compare_sq (root (av i)) (root (hs x i)) (p := 2) (q := q+1)
    (by decide) (by omega)
  rw [sq_sqrt (av i).1,sq_sqrt (hs x i).1] at h
  push_cast at h
  dsimp [a,c,v,deficit]
  linarith only [h]

/-- Grounded weak tests from the actual stoichiometric field. The
remaining analytic inputs are rectangle comparison, scalar balances
and traces, the quadratic test and ordinary Poincaré. -/
theorem groundedTests [IsProbabilityMeasure μ] (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ)
    (D : ℝ → ℝ) (q : ℕ) (A : ℝ)
    (hq : 0 < q) (hp : ∀ e, 0 < p e) (hw : ∀ t > 0, ∀ x e, 0 ≤ w t x e)
    (hb : ∀ t > 0, ∀ x, N.Balanced p (w t x))
    (init : ∀ x i, s 0 x i ∈ Icc (0:ℝ) 1)
    (compare : RectangleComparison (fun t x => transferField N p (w t x)) s (fun _ => 1))
    (ground : ∀ t ≥ 0, ∀ x, s t x N.ground = 1)
    (meas : ∀ t ≥ 0, ∀ i, Measurable (fun x => s t x i))
    (cont : ∀ i, ContinuousOn (fun t => avg μ (s t) i) (Ici 0))
    (flux : ∀ t > 0, ∀ e, Integrable (fun x => p e*w t x e*s t x (N.src e)^p e) μ)
    (mass : ∀ t > 0, ∀ i, HasDerivAt (fun r => avg μ (s r) i)
      (∫ x, transferField N p (w t x) (s t x) i ∂μ) t)
    (diff : ∀ t > 0, 0 ≤ D t)
    (poincare : ∀ t > 0, fluct μ (s t) ≤ A * D t)
    (trace : ContinuousOn (fun t => err μ (s t)) (Ici 0))
    (finite : ∀ t > 0, Integrable (fun x =>
      ∑ i, (1-s t x i)*transferField N p (w t x) (s t x) i) μ)
    (energy : ∀ t > 0, HasDerivAt (fun r => err μ (s r))
      (-2*(D t+∫ x, ∑ i, (1-s t x i)*transferField N p (w t x) (s t x) i ∂μ)) t) :
    N.WeakTests μ p w s D q ((((q:ℝ)+1)/2)^2*A) := by
  have eq (t) (ht : 0 < t) (x) :=
    transferQuadratic N p (w t x) (s t x) (ground t ht.le x)
  have box := compare init (fun t ht x v hv => transferFaces N p _ v hp (hw t ht x)
    (hb t ht x) hv)
  refine ⟨box,ground,meas,?_,diff,?_,trace,?_,
    transferMassLaw N μ p w s cont flux mass⟩
  · intro t ht
    simpa only [eq t ht] using finite t ht
  · intro t ht
    rw [mul_assoc]
    exact (powerFluctuation μ (s t) (box t ht.le) (meas t ht.le) hq).trans
      (mul_le_mul_of_nonneg_left (poincare t ht) (sq_nonneg _))
  intro t ht
  simpa only [eq t ht] using energy t ht

end Grounded

/-- Strictly separated cuts suffice even when the scalar truncation
uses a threshold attained by several species. Lower it slightly, keeping
the entire selected set unchanged. The rectangle test supplies the box. -/
theorem strictOrderedCuts [Nonempty V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : F → Ω → Set V) [∀ f x, DecidablePred (· ∈ A f x)]
    (u : F → ℝ → Ω → V → ℝ) (n : V → ℕ) (r : V → ℝ)
    (R : Ω → (V → ℝ) → V → ℝ) (U : V → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (init : ∀ f x i, u f 0 x i ∈ Icc (0:ℝ) (U i))
    (compare : ∀ f, RectangleComparison (fun _ => R) (u f) U)
    (faces : ∀ x v, (∀ i, v i ∈ Icc (0:ℝ) (U i)) → ∀ i,
      (v i = 0 → 0 ≤ R x v i) ∧ (v i = U i → R x v i ≤ 0))
    (cut : ∀ f x (v : V → ℝ), (∀ i, v i ∈ Icc 0 (U i)) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ S : Set V, S ⊆ A f x →
        (∀ i ∈ S, (v i/r i)^(n i) < z) →
        (∀ i ∈ A f x, i ∉ S → z < (v i/r i)^(n i)) →
        0 ≤ ∑ i, if i ∈ S then R x v i / n i else 0)
    (test : ∀ f z, z ∈ Ioo (0:ℝ) 1 →
      (∀ t, 0 < t → Integrable (fun x => shortfall r n z (A f x) (u f t x)) μ) ∧
      ∀ s t, 0 < s → s ≤ t →
        let flux := fun (a : ℝ) (x : Ω) => ∑ i,
          if i ∈ A f x ∧ u f a x i < level r n z i then R x (u f a x) i / n i else 0
        (∀ᵐ a ∂volume.restrict (Ioc s t), Integrable (flux a) μ) ∧
        IntegrableOn (fun a => ∫ x, flux a x ∂μ) (Ioc s t) volume ∧
        budget μ r n z (A f) (u f t) - budget μ r n z (A f) (u f s) ≤
          -(∫ a in Ioc s t, ∫ x, flux a x ∂μ))
    (heat : HigherHeat μ A u n) (ha : Act μ A u) : Tail μ A u := by
  refine orderedCuts μ A u n r R U hn hr
    (fun f t ht => compare f (init f) (fun _ _ => faces) t ht.le) ?_ test heat ha
  intro f x v hv z hz
  let X := fun i => (v i/r i)^(n i)
  let S := {i | i ∈ A f x ∧ X i < z}
  let a := fun i => if i ∈ S then X i else 0
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hp : 0 ≤ a j := by
    unfold a
    split
    · exact pow_nonneg (div_nonneg (hv j).1 (hr j).le) _
    exact le_rfl
  have hlt : a j < z := by
    unfold a
    split
    · rename_i h
      exact h.2
    exact hz.1
  obtain ⟨y,hy,hy'⟩ := exists_between hlt
  have hi (i) (h : i ∈ S) : X i < y := by
    apply lt_of_le_of_lt _ hy
    simpa only [a,ite_eq_left h] using hj i (Finset.mem_univ i)
  have ho (i) (h : i ∈ A f x) (h' : i ∉ S) : y < X i :=
    hy'.trans_le (not_lt.mp fun hh => h' ⟨h,hh⟩)
  have h := cut f x v hv y ⟨hp.trans_lt hy,hy'.trans hz.2⟩ S (fun _ hi => hi.1) hi ho
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  have hfi : v i < level r n z i ↔ X i < z := by
    unfold level X
    rw [mul_comm,← div_lt_iff₀ (hr i)]
    have hz0 := hz.1
    have hx := Real.rpow_inv_natCast_pow hz0.le (hn i).ne'
    exact ⟨fun h => (pow_lt_pow_left₀ h (div_nonneg (hv i).1 (hr i).le) (hn i).ne').trans_eq hx,
      fun h => lt_of_not_ge fun h' => h.not_ge (hx.ge.trans
        (pow_le_pow_left₀ (by positivity) h' _))⟩
  simp [S,hfi]

/-- Analytic data at the vertex level, independent of cuts and powers
used in the decay estimate. -/
structure GroundedPDE (G : Network V E) (μ : Measure Ω)
    (p : E → ℕ) (w : ℝ → Ω → E → ℝ) (s : ℝ → Ω → V → ℝ)
    (D : ℝ → ℝ) (A : ℝ) : Prop where
  init : ∀ x i, s 0 x i ∈ Icc (0:ℝ) 1
  compare : RectangleComparison (fun t x => transferField G p (w t x)) s (fun _ => 1)
  ground : ∀ t ≥ 0, ∀ x, s t x G.ground = 1
  meas : ∀ t ≥ 0, ∀ i, Measurable (fun x => s t x i)
  cont : ∀ i, ContinuousOn (fun t => avg μ (s t) i) (Ici 0)
  flux : ∀ t > 0, ∀ e, Integrable (fun x => p e*w t x e*s t x (G.src e)^p e) μ
  mass : ∀ t > 0, ∀ i, HasDerivAt (fun r => avg μ (s r) i)
      (∫ x, transferField G p (w t x) (s t x) i ∂μ) t
  diff : ∀ t > 0, 0 ≤ D t
  poincare : ∀ t > 0, fluct μ (s t) ≤ A * D t
  trace : ContinuousOn (fun t => err μ (s t)) (Ici 0)
  finite : ∀ t > 0, Integrable (fun x =>
      ∑ i, (1-s t x i)*transferField G p (w t x) (s t x) i) μ
  energy : ∀ t > 0, HasDerivAt (fun r => err μ (s r))
      (-2*(D t+∫ x, ∑ i, (1-s t x i)*transferField G p (w t x) (s t x) i ∂μ)) t

open SpatialMemory.Catalyst in
/-- Grounded recovery criterion for logistic catalyst fields, starting
from the scalar PDE tests and initial conditions. -/
theorem groundedRecovery {K : Type} [Fintype K] (G : Network V E)
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty E] (hnv : 1 < Fintype.card V)
    (layer : E → L) (m : L → K → ℕ) (γ : K → ℝ) (p : L → ℕ)
    (J : Ω → E → ℝ) (c : F → Ω → K → ℝ)
    (s : F → ℝ → Ω → V → ℝ) (D : F → ℝ → ℝ)
    {q : ℕ} {α W A Γ : ℝ} (ha : 0 < α) (hw : 0 ≤ W) (hg : 0 ≤ Γ)
    (hq : 0 < q) (hp : ∀ l, 0 < p l ∧ p l ≤ q)
    (hc : ∀ l, α ≤ (p l:ℝ) * ((p l:ℝ)+1) / ((q:ℝ)+1)^2)
    (hγ : ∀ a, 0 ≤ γ a) (hΓ : ∀ l, (∑ a, m l a * γ a) ≤ Γ)
    (hJ : ∀ x e, 0 ≤ J x e) (hm : ∀ e, Measurable (fun x => J x e))
    (hb : ∀ x (b : L → V → ℝ), (∑ e, J x e * (b (layer e) (G.dst e) -
      b (layer e) (G.src e))) = 0)
    (hseed : ∀ f x a, c f x a ∈ Icc (0:ℝ) 1)
    (hcm : ∀ f a, Measurable (fun x => c f x a))
    (hd : ∀ f x i, i ≠ G.ground → G.degree (weight layer m γ J (c f) 0 x) i ≤ W)
    (hi : ∀ f e, Integrable (fun x => weight layer m γ J (c f) 0 x e) μ)
    (tests : ∀ f, GroundedPDE G μ (p ∘ layer) (weight layer m γ J (c f)) (s f) (D f) A)
    (hempty : ∀ f, ∃ j, c j = c f ∧ ∀ i, i ≠ G.ground → ∀ x, s j 0 x i = 0) :
    Recovery μ s ↔ ∃ χ : ℝ, 0 < χ ∧ ∀ f, G.Cuts (avg μ (weight layer m γ J (c f) 0)) χ := by
  refine G.logistic_recovery μ hnv layer m γ p J c s D
    (A := (((q:ℝ)+1)/2)^2*A) ha hw hg hq hp hc hγ hΓ hJ hm hb hseed hcm hd hi ?_ hempty
  intro f
  have hn (t : ℝ) (_ : 0 < t) (x : Ω) (e : E) : 0 ≤ weight layer m γ J (c f) t x e :=
    mul_nonneg (hJ x e) (Finset.prod_nonneg fun a _ =>
      pow_nonneg (logistic_bounds (hseed f x a) _ _).1 _)
  obtain ⟨init,comp,ground,meas,cont,flux,mass,diff,poincare,trace,fin,energy⟩ := tests f
  exact groundedTests G μ _ _ _ _ q A hq (fun e => (hp (layer e)).1) hn
    (fun t _ x => G.weight_balance layer m γ p J (c f) t x (hb x))
    init comp ground meas cont flux mass diff poincare trace fin energy

end
end SpatialMemory.Strength
