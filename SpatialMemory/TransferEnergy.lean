module

public import SpatialMemory.TransferGraph
public import SpatialMemory.TransferPower

@[expose] public section

namespace SpatialMemory.Transfer.Network

open Finset
noncomputable section

variable {V E : Type} [Fintype E] (G : Network V E)

/-- Balance at each vertex in each order, in test-function form. -/
def Balanced (p : E → ℕ) (w : E → ℝ) : Prop :=
  ∀ F : ℕ → V → ℝ, (∑ e, w e * (F (p e) (G.dst e) - F (p e) (G.src e))) = 0

/-- Flux contribution to minus the derivative of half the squared error. -/
def loss (p : E → ℕ) (w : E → ℝ) (s : V → ℝ) : ℝ :=
  ∑ e, w e * (p e * s (G.src e) ^ p e * (s (G.src e) - s (G.dst e)))

/-- Activity deficit at the common order. -/
def deficit (q : ℕ) (s : V → ℝ) (i : V) : ℝ := 1 - Real.sqrt (s i) ^ (q+1)

/-- Cancellation uses only vertex balance, with no detailed balance assumption. -/
theorem loss_eq {p : E → ℕ} {w : E → ℝ} (hw : G.Balanced p w) (s : V → ℝ) :
    G.loss p w s = ∑ e, w e * (p e * potential (p e) (s (G.dst e)) (s (G.src e))) := by
  have h := hw (fun k i => k * (s i ^ (k+1) / ((k:ℝ)+1)))
  unfold loss
  rw [← add_zero (∑ e, w e * (p e * s (G.src e) ^ p e * (s (G.src e) - s (G.dst e)))), ← h, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold potential
  rw [sub_div]
  ring

/-- Grounded energy control from the physical flux and initial edge weights. -/
theorem form_le_loss {p : E → ℕ} {w w₀ : E → ℝ} {s : V → ℝ}
    {q : ℕ} {α : ℝ} (ha : 0 < α)
    (hp : ∀ e, 0 < p e ∧ p e ≤ q)
    (hc : ∀ e, α ≤ (p e:ℝ) * ((p e:ℝ)+1) / ((q:ℝ)+1)^2)
    (hw : G.Balanced p w) (hw₀ : ∀ e, 0 ≤ w₀ e) (hle : ∀ e, w₀ e ≤ w e)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    α * G.form w₀ (deficit q s) ≤ G.loss p w s := by
  rw [G.loss_eq hw]
  unfold form
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [mul_left_comm]
  simp only [deficit,sub_sub_sub_cancel_left]
  rw [sub_sq_comm]
  exact mul_le_mul (hle e) ((mul_le_mul_of_nonneg_right (hc e) (sq_nonneg _)).trans
    (common_power (hs _) (hs _) (hp e).1 (hp e).2)) (by positivity) ((hw₀ e).trans (hle e))

variable [Fintype V]

/-- Total incident weight. A loop counts twice. -/
def degree (w : E → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ e, w e * ((if G.src e = i then 1 else 0) + (if G.dst e = i then 1 else 0))

theorem incidence_sum (w : E → ℝ) (u : V → ℝ) :
    (∑ e, w e * (u (G.src e) + u (G.dst e))) = ∑ i, G.degree w i * u i := by
  classical
  unfold degree
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro e _
  simp [mul_assoc, add_mul, ← mul_sum, sum_add_distrib]

theorem compare_form {w : E → ℝ} {W : ℝ} (hw : ∀ e, 0 ≤ w e)
    (hd : ∀ i, i ≠ G.ground → G.degree w i ≤ W)
    (z v : V → ℝ) (hg : z G.ground = v G.ground) :
    G.form w z ≤ 2 * G.form w v + 4 * W * ∑ i, (z i - v i)^2 := by
  calc
    _ ≤ 2 * G.form w v + 4 * ∑ e, w e *
        ((z (G.src e) - v (G.src e))^2 + (z (G.dst e) - v (G.dst e))^2) := by
      unfold form
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro e _
      rw [mul_left_comm (2:ℝ), mul_left_comm (4:ℝ), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw e)
      let a := z (G.src e) - v (G.src e)
      let b := z (G.dst e) - v (G.dst e)
      have h1 := sq_nonneg (a+b)
      have h2 := sq_nonneg ((v (G.src e)-v (G.dst e)) - (a-b))
      unfold a b at h1 h2
      linarith only [h1,h2]
    _ ≤ _ := by
      rw [G.incidence_sum w (fun i => (z i - v i)^2), mul_assoc (4:ℝ)]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      by_cases h : i = G.ground
      · simp [h,hg]
      · exact mul_le_mul_of_nonneg_right (hd i h) (sq_nonneg _)

end
end SpatialMemory.Transfer.Network

