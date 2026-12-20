module

public import SpatialMemory.BoundarySlice
public import SpatialMemory.BoundaryEntropy

@[expose] public section
open MeasureTheory Set Real Filter Topology
noncomputable section
namespace SpatialMemory

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def expect (f : C(K,ℝ)) (p : ProbabilityMeasure K) := ∫ x, f x ∂(p : Measure K)

theorem expect_cont (f : C(K,ℝ)) : Continuous (expect f) :=
  ProbabilityMeasure.continuous_integral_continuousMap f

def variance (f : C(K,ℝ)) (p : ProbabilityMeasure K) :=
  expect (f*f) p - (expect f p)^2

theorem variance_cont (f : C(K,ℝ)) : Continuous (variance f) :=
  (expect_cont (f*f)).sub ((expect_cont f).pow 2)

theorem vanishing (f : C(K,ℝ)) (p : ProbabilityMeasure K)
    (hn : ∀ x, 0 ≤ f x) (h : expect f p ≤ 0) :
    ∀ᵐ x ∂(p : Measure K), f x = 0 := by
  have hfi : Integrable f (p : Measure K) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_eq_zero_iff_of_nonneg hn hfi).mp (h.antisymm (integral_nonneg hn))

theorem const_of_variance (f : C(K,ℝ)) (p : ProbabilityMeasure K)
    (h : variance f p ≤ 0) :
    ∀ᵐ x ∂(p : Measure K), f x = expect f p := by
  let a := expect f p
  let g : C(K,ℝ) := ⟨fun x => (f x-a)^2, by fun_prop⟩
  have int (r : C(K,ℝ)) : Integrable r (p : Measure K) :=
    r.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H : expect g p = variance f p := by
    change (∫ x, (f x-a)^2 ∂(p : Measure K)) =
      (∫ x, f x * f x ∂(p : Measure K)) - a^2
    simp_rw [show ∀ x, (f x - a)^2 = f x * f x - (2*a)*f x + a^2 by intro; ring]
    have fi : Integrable (fun x => f x * f x) (p : Measure K) := int (f*f)
    have hh : Integrable (fun x => f x * f x - 2*a*f x) (p : Measure K) :=
      fi.sub ((int f).const_mul (2*a))
    rw [integral_add hh (integrable_const _),
      integral_sub fi ((int f).const_mul (2*a)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, f x * f x ∂(p : Measure K)) - 2*a*a + a^2 = _
    ring
  filter_upwards [vanishing g p (fun x => sq_nonneg (f x-a)) (H.trans_le h)] with x hx
  change (f x-a)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

variable {S Ω F : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} {u : F → ℝ → Ω → S → ℝ}
    {H D : F → ℝ → ℝ} {M : Set S}

/-- Failure of persistence forces a limiting joint law. All common
continuous moments are preserved, including moments of marks, charges
and squared residuals of local constraints. The function loss is the
nonnegative reaction dissipation on the marked state space. -/
theorem boundary_law
    (fail : ¬ Pers μ (fun _ => M) u)
    (budget : Budget H D)
    (back : ∀ L > 0, ∃ c > 0, ∀ f i, i ∈ M → ∀ t > L,
      ∀ s ∈ Icc (t-L) t, (∫ x, u f s x i ∂μ) ≤ c * (∫ x, u f t x i ∂μ))
    (law : F → ℝ → ProbabilityMeasure K)
    (state : S → C(K,ℝ)) (loss cost : C(K,ℝ)) (Q : S → ℝ)
    (hn : ∀ i ∈ M, ∀ x, 0 ≤ state i x) (hl : ∀ x, 0 ≤ loss x)
    (means : ∀ f t, 0 < t → ∀ i ∈ M, expect (state i) (law f t) = ∫ x, u f t x i ∂μ)
    (energy : ∀ f t, 0 < t → expect cost (law f t) = H f t)
    (reaction : ∀ f t, 0 < t → expect loss (law f t) ≤ D f t)
    (poincare : ∃ C > 0, ∀ f t, 0 < t → ∀ i ∈ M, variance (state i) (law f t) ≤ C * D f t)
    (lower : ∀ f t, 0 < t → ∀ i ∈ M, ∀ L : ℝ,
      Q i * (1 - exp (-L)) - L * (∫ x, u f t x i ∂μ) ≤ H f t) :
    ∃ i ∈ M, ∃ p : ProbabilityMeasure K,
      (∃ a : ℕ → F, ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
        Tendsto (fun n => law (a n) (b n)) atTop (𝓝 p)) ∧
      (∀ g : C(K,ℝ), ∀ c : ℝ, (∀ f t, 0 < t → expect g (law f t) = c) → expect g p = c) ∧
      (∀ j ∈ M, ∀ᵐ x ∂(p : Measure K), state j x = expect (state j) p) ∧
      (∀ᵐ x ∂(p : Measure K), state i x = 0) ∧
      (∀ᵐ x ∂(p : Measure K), loss x = 0) ∧ Q i ≤ expect cost p := by
  obtain ⟨i,hi,h⟩ := boundary_slices fail budget back
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  choose f t ht hd hm using fun n => h (ε n) (by unfold ε; positivity)
  let P := fun n => law (f n) (t n)
  obtain ⟨p,_,s,hmono,hp⟩ := isCompact_univ.tendsto_subseq (x := P) (fun _ => Set.mem_univ _)
  have L : Tendsto (ε ∘ s) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hmono.tendsto_atTop
  have W (g : C(K,ℝ)) : Tendsto (fun n => expect g (P (s n))) atTop (𝓝 (expect g p)) :=
    (expect_cont g).continuousAt.tendsto.comp hp
  have Z : expect (state i) p ≤ 0 := le_of_tendsto_of_tendsto (W _) L
    (.of_forall fun n => by
      dsimp only [P]
      rw [means _ _ (ht (s n)) i hi]
      exact (hm _).le)
  refine ⟨i,hi,p,⟨f ∘ s,t ∘ s,fun n => ht _,hp⟩,?_,?_,vanishing _ p (hn i hi) Z,?_,?_⟩
  · intro g c hg
    exact tendsto_nhds_unique (W g)
      (tendsto_const_nhds.congr (fun n => (hg _ _ (ht (s n))).symm))
  · intro j hj
    obtain ⟨C,hC,hpoin⟩ := poincare
    refine const_of_variance _ _ ?_
    have LC : Tendsto (fun n => C * ε (s n)) atTop (𝓝 0) := by simpa using L.const_mul C
    exact le_of_tendsto_of_tendsto ((variance_cont (state j)).continuousAt.tendsto.comp hp) LC
      (.of_forall fun n => (hpoin _ _ (ht _) j hj).trans
        (mul_le_mul_of_nonneg_left (hd _).le hC.le))
  · exact vanishing _ p hl (le_of_tendsto_of_tendsto (W _) L
      (.of_forall fun n => (reaction _ _ (ht _)).trans (hd _).le))
  · have V : expect (state i) p = 0 := Z.antisymm (integral_nonneg (hn i hi))
    have lim : Tendsto (fun l : ℝ => Q i * (1 - exp (-l))) atTop (𝓝 (Q i)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).const_mul (Q i)
    apply le_of_tendsto lim
    refine .of_forall fun l => ?_
    have A := (tendsto_const_nhds (x := Q i * (1-exp (-l)))).sub ((W (state i)).const_mul l)
    rw [V,mul_zero,sub_zero] at A
    apply le_of_tendsto_of_tendsto A (W cost)
    refine .of_forall fun n => ?_
    dsimp only [P]
    rw [energy _ _ (ht (s n)), means _ _ (ht (s n)) i hi]
    exact lower _ _ (ht _) i hi l

end SpatialMemory

