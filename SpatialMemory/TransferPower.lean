module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SpatialMemory.Transfer

/-- Elementary two-point estimate used for the reaction potential, in root coordinates. -/
theorem root_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    ((p:ℝ) + 2) * a ^ p * b ^ 2 ≤ 2 * b ^ (p+2) + p * a ^ (p+2) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hs : 0 ≤ (b - a) * (2 * b ^ (p+2) - a ^ (p+1) * (b+a)) := by
      rw [show b ^ (p+2) = b ^ (p+1) * b from pow_succ b (p+1)]
      rcases le_total a b with hl | hl
      · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl (p+1))
          (show 0 ≤ b+a by positivity)
        exact mul_nonneg (sub_nonneg.mpr hl) (by nlinarith [mul_nonneg (pow_nonneg hb (p+1)) (sub_nonneg.mpr hl)])
      · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hl (p+1))
          (show 0 ≤ b+a by positivity)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (by nlinarith [mul_nonneg (pow_nonneg hb (p+1)) (sub_nonneg.mpr hl)])
    push_cast
    simp only [pow_succ] at ih hs ⊢
    linarith [mul_le_mul_of_nonneg_left ih ha]

private theorem increments {a b : ℝ} (h : b ≤ a) (hb : 0 ≤ b)
    (ha : a ≤ 1) (k : ℕ) :
    k * (a ^ (k+1) - b ^ (k+1)) ≤ ((k:ℝ)+1) * (a ^ k - b ^ k) := by
  have hlow (i : ℕ) : i * ((a-b) * b ^ i) ≤ a ^ i - b ^ i := by
    induction i with
    | zero => simp
    | succ i hi =>
      push_cast
      rw [pow_succ, pow_succ]
      have h1 := mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (pow_le_pow_left₀ hb h i))
      have h2 := mul_nonneg (sub_nonneg.mpr (h.trans ha))
        (mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hb i))
      linarith [mul_le_mul_of_nonneg_left hi hb]
  rw [pow_succ,pow_succ]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (pow_le_pow_left₀ hb h k)))
  linarith [hlow k]

private theorem compareAux {a b : ℝ} (h : b ≤ a) (hb : 0 ≤ b)
    (ha : a ≤ 1) {p q : ℕ} (hp : 0 < p) (hq : p ≤ q) :
    p * (a ^ q - b ^ q) ≤ q * (a ^ p - b ^ p) := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by exact_mod_cast hp.trans_le hq)
    push_cast
    linarith [mul_le_mul_of_nonneg_left (increments h hb ha q) (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (q:ℝ)+1 by positivity)]


/-- Difference of integer powers, normalized by order, contracts on the unit interval. -/
theorem compare_sq {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {p q : ℕ} (hp : 0 < p) (hq : p ≤ q) :
    (p:ℝ)^2 * (a ^ q - b ^ q)^2 ≤ (q:ℝ)^2 * (a ^ p - b ^ p)^2 := by
  rw [← mul_pow, ← mul_pow]
  rcases le_total b a with h|h
  · exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (pow_le_pow_left₀ hb.1 h _))) (compareAux h hb.1 ha.2 hp hq) _
  · rw [← neg_sq, ← neg_sq ((q:ℝ) * _), ← mul_neg, ← mul_neg, neg_sub, neg_sub]
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (pow_le_pow_left₀ ha.1 h _))) (compareAux h ha.1 hb.2 hp hq) _

/-- Bregman divergence for the monomial transfer law. -/
noncomputable def potential (p : ℕ) (y x : ℝ) : ℝ :=
  (y ^ (p+1) - x ^ (p+1)) / ((p:ℝ)+1) - x ^ p * (y-x)

theorem potential_root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 0 < p) :
    (a ^ (p+1) - b ^ (p+1))^2 ≤ ((p:ℝ)+1) * potential p (b^2) (a^2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  unfold potential
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (k.succ:ℝ)+1 ≠ 0)]
  have h := mul_le_mul_of_nonneg_left (root_tangent ha hb k) (pow_nonneg ha (k+2))
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_right_comm _ 2] at *
  simp only [pow_succ] at h ⊢
  linarith


/-- The common-power estimate for any layer up to order q. The root power
is the continuous extension to zero of x raised to (q+1)/2. -/
theorem common_power {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    {p q : ℕ} (hp : 0 < p) (hq : p ≤ q) :
    ((p:ℝ)*((p:ℝ)+1) / ((q:ℝ)+1)^2) *
      (Real.sqrt x ^ (q+1) - Real.sqrt y ^ (q+1))^2 ≤ p * potential p y x := by
  have root {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : Real.sqrt a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt h.2⟩
  have hc := compare_sq (root hx) (root hy) (Nat.succ_pos p) (Nat.succ_le_succ hq)
  have ht := potential_root (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) hp
  rw [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1] at ht
  push_cast at hc
  simp only [Nat.succ_eq_add_one] at hc
  have hk := hc.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)+1)
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) p)]

end SpatialMemory.Transfer

