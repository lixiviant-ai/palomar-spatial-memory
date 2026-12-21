module

public import SpatialMemory.TransferOrders
public import SpatialMemory.TransferGraph

@[expose] public section

namespace SpatialMemory.Transfer

open MeasureTheory Set
noncomputable section

variable {V E L Ω F : Type} [Fintype V] [Fintype E] [MeasurableSpace Ω]

/-- Finite catalyzed transfer graph. The ground vertex represents the empty
complex. It is held at its reference concentration. -/
structure Layers (V E L : Type) extends Network V E where
  layer : E → L
  power : L → ℕ
  catalyst : L → V → ℕ
  order : V → ℕ
  ref : V → ℝ

namespace Layers

variable (G : Layers V E L)

/-- Concentration activity. -/
def activity (u : V → ℝ) (i : V) := (u i / G.ref i) ^ G.order i

/-- Catalytic factor, common to all transfers in a layer. -/
def factor (u : V → ℝ) (l : L) := ∏ i, (u i / G.ref i) ^ G.catalyst l i

/-- For a concentration cutoff b, test the negative of the reaction field
against the indicator of depleted coordinates divided by species order.
Transfer multiplicities cancel those divisors. -/
def test (J : E → ℝ) (u b : V → ℝ) :=
  ∑ e, let l := G.layer e
       J e * (G.power l * G.factor u l * (G.activity u (G.src e)) ^ G.power l *
       ((if u (G.src e) < b (G.src e) then (1:ℝ) else 0) -
        (if u (G.dst e) < b (G.dst e) then (1:ℝ) else 0)))

/-- Vertex flux balance within each layer before multiplying by the catalyst. -/
def Balanced (J : E → ℝ) :=
  ∀ B : L → V → ℝ, (∑ e, J e * (B (G.layer e) (G.src e) - B (G.layer e) (G.dst e))) = 0

omit [Fintype V] [Fintype E] in
private theorem cutoff {u : V → ℝ} {z : ℝ} (hz : 0 < z)
    (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 < G.ref i) (hn : ∀ i, 0 < G.order i)
    (i : V) : u i < level G.ref G.order z i ↔ G.activity u i < z := by
  unfold level activity
  rw [mul_comm, ← div_lt_iff₀ (hr i)]
  have hh := Real.rpow_inv_natCast_pow hz.le (hn i).ne'
  exact ⟨fun h => (pow_lt_pow_left₀ h (div_nonneg (hu i) (hr i).le) (hn i).ne').trans_eq hh,
    fun h => lt_of_not_ge fun h' => h.not_ge (hh.ge.trans
      (pow_le_pow_left₀ (by positivity) h' _))⟩

/-- The activity cutoff makes every layer dissipative by balanced flux across the cut. -/
theorem test_nonpos {u : V → ℝ} {z : ℝ} {J : E → ℝ} (hz : 0 < z)
    (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 < G.ref i) (hn : ∀ i, 0 < G.order i)
    (hj : ∀ e, 0 ≤ J e) (hb : G.Balanced J) :
    G.test J u (level G.ref G.order z) ≤ 0 := by
  let C (l : L) := G.power l * G.factor u l
  let B (l : L) (i : V) := C l * z ^ G.power l *
    (if G.activity u i < z then (1:ℝ) else 0)
  refine le_trans ?_ (hb B).le
  apply Finset.sum_le_sum
  intro e _
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (hj e)
  have hC : 0 ≤ C (G.layer e) := mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hu i) (hr i).le) _)
  have hX : 0 ≤ G.activity u (G.src e) :=
    pow_nonneg (div_nonneg (hu _) (hr _).le) _
  simp only [G.cutoff hz hu hr hn, B, ← mul_sub]
  by_cases hs : G.activity u (G.src e) < z <;>
    by_cases hd : G.activity u (G.dst e) < z <;> simp [hs,hd]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hs.le _) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (le_of_not_gt hs) _) hC

/-- Generic integrated truncation inequality for arbitrary concentration cutoffs.
Inactive species remain zero so their contributions to increments vanish.
The tested flux is spatially integrable at almost every time on each window,
and its spatial integral is time integrable. The reservoir has no deficit. -/
def WeakTruncation (μ : Measure Ω) (J : Ω → E → ℝ) (A : F → Ω → Set V)
    (u : F → ℝ → Ω → V → ℝ) : Prop :=
  ∀ f (b : V → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ G.ref i) →
    let d := fun t x => ∑ i, (A f x).indicator
      (fun j => max 0 (b j - u f t x j) / (G.order j:ℝ)) i
    (∀ t, 0 < t → Integrable (d t) μ) ∧
    ∀ s t, 0 < s → s ≤ t →
      let flux := fun (r : ℝ) (x : Ω) => G.test (J x) (u f r x) b
      (∀ᵐ r ∂volume.restrict (Icc s t), Integrable (flux r) μ) ∧
      IntegrableOn (fun r => ∫ x, flux r x ∂μ) (Icc s t) volume ∧
      (∫ x, d t x ∂μ) - (∫ x, d s x ∂μ) ≤ ∫ r in Icc s t, ∫ x, flux r x ∂μ

/-- Theorem 5.1, descending orders, starting with finite-window activation.
The diffusion inputs are the scalar truncation test and a unit heat delay
for higher orders. No late lower-tail or persistence assumption is used. -/
theorem activation_to_tail [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : F → Ω → Set V} {u : F → ℝ → Ω → V → ℝ} {J : Ω → E → ℝ}
    (hn : ∀ i, 0 < G.order i) (hr : ∀ i, 0 < G.ref i)
    (hu : ∀ f t, 0 < t → ∀ x i, 0 ≤ u f t x i)
    (hj : ∀ x e, 0 ≤ J x e) (hb : ∀ x, G.Balanced (J x))
    (ht : G.WeakTruncation μ J A u)
    (heat : HigherHeat μ A u G.order)
    (ha : Act μ A u) : Tail μ A u := by
  classical
  apply tail_of_comparison hn hr hu _ heat ha
  intro f z hz hz'
  have hlevel (i : V) : level G.ref G.order z i ∈ Icc (0:ℝ) (G.ref i) := by
    have h := hr i
    exact ⟨mul_nonneg h.le (by positivity),mul_le_of_le_one_right h.le
      (Real.rpow_le_one hz.le hz'.le (by positivity))⟩
  have h := ht f (level G.ref G.order z) hlevel
  simp only [Set.indicator, shortfall] at h ⊢
  refine ⟨h.1,?_⟩
  intro s hs t _ hst
  apply sub_nonpos.mp
  refine (h.2 s t hs hst).2.2.trans ?_
  apply setIntegral_nonpos measurableSet_Icc
  intro v hv
  apply integral_nonpos
  intro x
  exact G.test_nonpos hz (hu f v (lt_of_lt_of_le hs hv.1) x) hr hn (hj x) (hb x)

end Layers
end
end SpatialMemory.Transfer

