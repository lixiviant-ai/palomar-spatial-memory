module

public import SpatialMemory.RestartHit

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SpatialMemory.Restart

variable {S E : Type*} [Fintype S] [Fintype E]

theorem local_floor {α β : E → S → ℕ} (hr : WeaklyReversible α β)
    (fixed : FixedStart α β) {lo hi : E → ℝ} (hl : ∀ e, 0 < lo e)
    (hle : ∀ e, lo e ≤ hi e) {δ U : ℝ} (hδ : 0 < δ)
    (x : S → ℝ) (hx : ∀ i, δ ≤ x i) :
    ∃ a > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T →
      dist (v 0) x < a → (∀ t ∈ Icc 0 T, ∀ i, v t i ≤ U) → ∀ i, a ≤ v T i := by
  let low := fun e => lo e * ∏ i, (1/2:ℝ)^(α e i)
  let high := fun e => hi e * ∏ i, (2:ℝ)^(α e i)
  have hp (e) : 0 < low e := by
    have := hl e
    unfold low
    positivity
  have hb (e) : low e ≤ high e := mul_le_mul (hle e)
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ =>
      pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (by positivity)
    ((hl e).le.trans (hle e))
  obtain ⟨m, hm, F⟩ := fixed (endotactic hr) low high hp hb (U+1) x
    (fun i => hδ.trans_le (hx i))
  let a := min (min δ m) 1 / 4
  have ap : 0 < a := by unfold a; positivity
  have ad : 4 * a ≤ δ := by
    unfold a
    linarith [min_le_left (min δ m) (1:ℝ), min_le_left δ m]
  have am : 4 * a ≤ m := by
    unfold a
    linarith [min_le_left (min δ m) (1:ℝ), min_le_right δ m]
  have au : 4 * a ≤ 1 := by unfold a; linarith [min_le_right (min δ m) (1:ℝ)]
  refine ⟨a, ap, fun T hT k v sol hdist upper i => ?_⟩
  let d := fun r => x r - v 0 r
  have H (r : S) : -a < d r ∧ d r < a := by
    have Z := (dist_le_pi_dist (x : S → ℝ) (v 0) r).trans_lt (by rwa [dist_comm] : dist x (v 0) < a)
    rw [Real.dist_eq] at Z
    exact abs_lt.mp Z
  have h0 (r) : 2*a < v 0 r := by
    have j := (H r).2
    unfold d at j
    linarith [hx r]
  by_contra! bad
  obtain ⟨t, ht, ht', r, hhit⟩ := first_hit hT sol.1 h0 ⟨i, by linarith⟩
  have L (s) (hs : s ∈ Icc 0 t) (b) : 0 < v s b + d b := by
    linarith [ht' s hs b, (H b).1]
  obtain ⟨k', hk⟩ := tilt (restrict_sol sol ht.2) hl d (by
    intro s hs b
    refine ⟨L s hs b, (le_div_iff₀ (L s hs b)).2 ?_, (div_le_iff₀ (L s hs b)).2 ?_⟩
    · linarith [ht' s hs b, (H b).2]
    · linarith [ht' s hs b, (H b).1])
  have Z := F t ht.1 k' _ hk (by ext; simp [d]) (by
    intro s hs b
    exact ⟨L s hs b, by linarith [upper s ⟨hs.1, hs.2.trans ht.2⟩ b, (H b).2]⟩) r
  change m ≤ v t r + d r at Z
  linarith [(H r).2]

/-- Uniform restart over the full initial box, allowing the stoichiometric
class, rate history and length of the observation interval all to vary. -/
theorem uniform_restart {α β : E → S → ℕ} (hr : WeaklyReversible α β)
    (fixed : FixedStart α β) {lo hi : E → ℝ} (hl : ∀ e, 0 < lo e)
    (hle : ∀ e, lo e ≤ hi e) {δ U : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∀ (T : ℝ), 0 ≤ T → ∀ k v, Solves α β lo hi k v T →
      (∀ i, δ ≤ v 0 i) → (∀ t ∈ Icc 0 T, ∀ i, v t i ≤ U) → ∀ i, a ≤ v T i := by
  classical
  let Q := Icc (fun _ : S => δ) (fun _ => U)
  have cq : IsCompact Q := isCompact_Icc
  choose a ha F using fun x : Q =>
    local_floor (U := U) hr fixed hl hle hδ x.val x.property.1
  obtain ⟨s, hs⟩ := cq.elim_finite_subcover (fun x : Q => Metric.ball x.val (a x))
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (ha _)⟩)
  have small : ∃ b > 0, ∀ x ∈ s, b ≤ a x := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨min b (a x), lt_min hb (ha x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h y hy)
  obtain ⟨b,hb,h⟩ := small
  refine ⟨b,hb, fun T hT k v sol start bound i => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (show v 0 ∈ Q from ⟨start, bound 0 ⟨le_rfl,hT⟩⟩))
  obtain ⟨xs,hd⟩ := mem_iUnion.mp hx
  exact (h x xs).trans (F x T hT k v sol hd bound i)

end SpatialMemory.Restart

