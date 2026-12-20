module

public import Mathlib

@[expose] public section

open Filter Topology Real
noncomputable section
namespace SpatialMemory.Projection

/-- Time profile of the degree-j contribution rescaled to its own decay time. -/
def peak (j : ℕ) (x : ℝ) : ℝ := x ^ j * Real.exp (-x)

theorem peak_optimal {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x) :
    peak j x ≤ peak j j := by
  have J : (0 : ℝ) < j := by exact_mod_cast hj
  have B : x / j ≤ Real.exp (x / j - 1) := by
    linarith [Real.add_one_le_exp (x / j - 1)]
  have C := pow_le_pow_left₀ (by positivity) B j
  rw [div_pow, ← Real.exp_nat_mul, show (j : ℝ) * (x / j - 1) = x - j by
    field_simp] at C
  have D := (div_le_iff₀ (by positivity : 0 < (j : ℝ) ^ j)).mp C
  unfold peak
  calc
    _ ≤ Real.exp (x - j) * j ^ j * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right D (by positivity)
    _ = _ := by
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem peak_value (j : ℕ) : peak j j = ((j : ℝ) / Real.exp 1) ^ j := by
  rw [peak, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]

theorem scaled_decay (j : ℕ) {d : ℝ} (hd : 0 < d) (C : ℝ) :
    Tendsto (fun t : ℝ => t ^ j * (C * Real.exp (-(t * d)))) atTop (𝓝 0) := by
  have A := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.atTop_mul_const hd)
  convert A.const_mul (C / d ^ j) using 1
  · ext t
    simp only [Function.comp_apply, id_eq, mul_pow]
    field_simp
  · simp

/-- If a shrinking family of modes has a uniform amplitude estimate at low
frequency and a path realizes its limiting coefficient, the full supremum
has an exact algebraic asymptotic even with an exponentially decaying tail. -/
theorem family_limit {I : Type*} [Nonempty I] {j : ℕ} (hj : 0 < j)
    (rate amp : I → ℝ) (err : ℝ → I → ℝ) (M C ν : ℝ)
    (hr : ∀ i, 0 < rate i) (ha : ∀ i, |amp i| ≤ C) (hn : 0 < ν)
    (hsmall : ∀ b > M, ∃ d > 0, ∀ i, rate i < d → |amp i / rate i ^ j| ≤ b)
    (hl : ∀ t ≥ 0, ∀ i, |amp i| * Real.exp (-(t * rate i)) ≤ err t i)
    (hu : ∀ t ≥ 0, ∀ i, err t i ≤
      |amp i| * Real.exp (-(t * rate i)) + C * Real.exp (-(t * ν)))
    (path : ℝ → I)
    (hs : Tendsto (fun t => t * rate (path t)) atTop (𝓝 (j : ℝ)))
    (hp : Tendsto (fun t => |amp (path t) / rate (path t) ^ j|) atTop (𝓝 M)) :
    Tendsto (fun t : ℝ => t ^ j * ⨆ i, err t i) atTop
      (𝓝 (((j : ℝ) / Real.exp 1) ^ j * M)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (ha (path 0))
  have eq (i : I) (t : ℝ) :
      t ^ j * (|amp i| * Real.exp (-(t * rate i))) =
        peak j (t * rate i) * |amp i / rate i ^ j| := by
    have r := hr i
    rw [abs_div, abs_of_pos (pow_pos r j), peak, mul_pow]
    field_simp
  rw [← peak_value]
  have P : 0 < peak j j := by unfold peak; positivity
  apply tendsto_order.2
  constructor
  · intro b hb
    have H : Continuous (peak j) := by unfold peak; fun_prop
    have K := ((H.continuousAt.tendsto.comp hs).mul hp).eventually (lt_mem_nhds hb)
    filter_upwards [K, eventually_ge_atTop (0 : ℝ)] with t ht t0
    have bd : BddAbove (Set.range (err t)) := by
      refine ⟨C + C * Real.exp (-(t * ν)), ?_⟩
      rintro _ ⟨i, rfl⟩
      have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t0 (hr i).le))
      exact (hu t t0 i).trans (add_le_add_left ((mul_le_of_le_one_right (abs_nonneg _) h).trans (ha i)) _)
    change b < peak j (t * rate (path t)) * |amp (path t) / rate (path t) ^ j| at ht
    rw [← eq] at ht
    exact ht.trans_le (mul_le_mul_of_nonneg_left
      ((hl t t0 _).trans (le_ciSup bd (path t))) (by positivity))
  · intro b hb
    obtain ⟨b', h1, h2⟩ := exists_between hb
    have M0 : 0 ≤ M := ge_of_tendsto hp (Eventually.of_forall fun _ => abs_nonneg _)
    obtain ⟨d, hd, small⟩ := hsmall (b' / peak j j) ((lt_div_iff₀ P).mpr
      (by rwa [mul_comm]))
    have b0 : 0 ≤ b' := (mul_nonneg P.le M0).trans h1.le
    have L := ((scaled_decay j hd C).add (scaled_decay j hn C)).const_add b'
    simp only [add_zero] at L
    filter_upwards [L.eventually (gt_mem_nhds h2), eventually_gt_atTop (0 : ℝ)] with t ht t0
    apply lt_of_le_of_lt _ ht
    rw [← le_div_iff₀' (by positivity : 0 < t ^ j)]
    apply ciSup_le
    intro i
    rw [le_div_iff₀' (by positivity : 0 < t ^ j)]
    apply (mul_le_mul_of_nonneg_left (hu t t0.le i) (by positivity)).trans
    rw [mul_add, ← add_assoc]
    apply add_le_add_left
    by_cases H : rate i < d
    · rw [eq]
      have R := hr i
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      have h := mul_le_mul (peak_optimal hj (mul_nonneg t0.le R.le)) (small i H)
        (abs_nonneg _) P.le
      rwa [mul_div_cancel₀ _ P.ne'] at h
    · apply le_trans _ (le_add_of_nonneg_left b0)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_gt H) t0.le)))
        (by positivity) C0) (by positivity)

end SpatialMemory.Projection

