module

public import SpatialMemory.PlacementPhase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace SpatialMemory.Placement

open Real Finset

noncomputable section

/-- Signed patch coordinates. In a patch the logarithmic derivative is
`p tanh(p x)`; the coordinate increases at unit speed. The initial and final
gaps run from and to zero. Zero lengths permit padding. -/
structure Walk (N : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  init : b 0 = 0
  patch : ∀ i < N, a i ≤ b (i+1)
  gap : ∀ i < N, a i ≤ b i
  terminal : 0 ≤ b N

variable {N : ℕ} {p s h : ℝ}

def Walk.gain (w : Walk N) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range N, (f (w.b (i+1)) - f (w.a i))

theorem Walk.tilt_gain (w : Walk N) (r : ℝ) :
    w.gain (tilt p s r) = w.gain (phase p s) - speed p s r * w.gain id := by
  simp only [gain, tilt, id_eq, mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem Walk.gain_max (w : Walk N) (hp : 0 < p) (hs : 0 < s)
    (hn : 0 < N) (hh : 0 < h) (hw : w.gain id = h) :
    let r := h / (2*N)
    w.gain (phase p s) ≤ 2*N*phase p s r ∧
    (w.gain (phase p s) = 2*N*phase p s r ↔
      ∀ i < N, w.a i = -r ∧ w.b (i+1) = r) := by
  let r := h / (2*N)
  have hr : 0 < r := by unfold r; positivity
  have hr' : (2*N : ℝ)*r = h := by
    unfold r
    field_simp
  let f := tilt p s r
  have hu (i) (hi : i ∈ range N) :
      f (w.b (i+1)) - f (w.a i) ≤ 2*f r := by
    by_cases he : w.a i = -r ∧ w.b (i+1) = r
    · unfold f; rw [he.1, he.2, tilt_neg]; linarith
    exact (tilt_pair hp hs hr (w.patch i (mem_range.mp hi)) he).le
  have hv : w.gain f ≤ ∑ _i ∈ range N, 2*f r := sum_le_sum hu
  have heq : (∑ _i ∈ range N, 2*f r) =
      2*N*phase p s r - speed p s r*h := by
    rw [sum_const, card_range, nsmul_eq_mul]
    unfold f tilt
    linear_combination -speed p s r * hr'
  have hw' : w.gain f = w.gain (phase p s) - speed p s r*h := by
    rw [show f = tilt p s r from rfl, tilt_gain, hw]
  refine ⟨by rw [hw', heq] at hv; exact (sub_le_sub_iff_right _).mp hv, ?_⟩
  change w.gain (phase p s) = 2*N*phase p s r ↔ _
  rw [← sub_left_inj (a := speed p s r*h), ← hw', ← heq]
  unfold gain
  rw [sum_eq_sum_iff_of_le hu]
  constructor
  · intro he i hi
    by_contra hn'
    exact (tilt_pair hp hs hr (w.patch i hi) hn').ne (he i (mem_range.mpr hi))
  · intro he i hi
    obtain ⟨h1,h2⟩ := he i (mem_range.mp hi)
    unfold f
    rw [h1, h2, tilt_neg]
    ring

theorem Walk.bounds (w : Walk N) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hpatch : ∀ i < N, f (w.a i) ≤ f (w.b (i+1)))
    (hgap : ∀ i < N, f (w.a i) ≤ f (w.b i))
    (ht : 0 ≤ f (w.b N)) (i : ℕ) (hi : i < N) :
    f (w.b (i+1)) ≤ w.gain f ∧ -f (w.a i) ≤ w.gain f := by
  let g (n : ℕ) := ∑ j ∈ range n, (f (w.b (j+1)) - f (w.a j))
  have step (n) : g (n+1) = g n + (f (w.b (n+1)) - f (w.a n)) :=
    sum_range_succ _ _
  have mono (j k) (hj : j ≤ k) (hk : k ≤ N) :
      g j ≤ g k ∧ g j - f (w.b j) ≤ g k - f (w.b k) := by
    induction k, hj using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n _ ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      rw [step]
      exact ⟨by linarith [hpatch n hk], by linarith [hgap n hk]⟩
  have h1 := mono 0 (i+1) (by omega) hi
  have h2 := mono (i+1) N hi le_rfl
  have h3 := mono 0 i (by omega) hi.le
  have hg : g 0 = 0 := by simp [g]
  change f (w.b (i+1)) ≤ g N ∧ -f (w.a i) ≤ g N
  have h4 : f (w.b 0) = 0 := by rw [w.init, h0]
  constructor <;> linarith [step i]

/-- The end-patch inequality without a rearrangement theorem. Tilt the phase by
the derivative at the largest interface excursion. The tilted phase is monotone
over the entire visited range, and a single excursion already costs its maximum. -/
theorem Walk.gain_min (w : Walk N) (hp : 0 < p) (hs : 0 < s)
    (hn : 0 < N) (hw : w.gain id = h) :
    phase p s h ≤ w.gain (phase p s) := by
  let m (i : ℕ) := max (w.b (i+1)) (-w.a i)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range N) m (nonempty_range_iff.mpr hn.ne')
  let r := m j
  have hb (i) (hi : i < N) : w.b (i+1) ≤ r :=
    (le_max_left _ _).trans (hmax i (mem_range.mpr hi))
  have ha (i) (hi : i < N) : -r ≤ w.a i := by
    have : -w.a i ≤ r := (le_max_right _ _).trans (hmax i (mem_range.mpr hi))
    linarith
  have hr : 0 ≤ r := by linarith [hb 0 hn, ha 0 hn, w.patch 0 hn]
  have hbb (i) (hi : i ≤ N) : w.b i ≤ r := by
    cases i with
    | zero => rw [w.init]; exact hr
    | succ n => exact hb n hi
  have hj' := mem_range.mp hj
  have rh : r ≤ h := by
    rw [← hw]
    exact max_le_iff.mpr (w.bounds id rfl w.patch w.gap w.terminal j hj')
  let f := tilt p s r
  have mono (x y : ℝ) (hx : -r ≤ x) (hxy : x ≤ y) (hy : y ≤ r) : f x ≤ f y := by
    rcases hxy.eq_or_lt with e | h
    · rw [e]
    exact (tilt_inc hp hs hx h hy).le
  have hz : f 0 = 0 := tilt_zero _
  have ht : 0 ≤ f (w.b N) := hz ▸ mono 0 _ (by linarith) w.terminal (hbb N le_rfl)
  have hbnd := w.bounds f hz
    (fun i hi => mono _ _ (ha i hi) (w.patch i hi) (hb i hi))
    (fun i hi => mono _ _ (ha i hi) (w.gap i hi) (hbb i hi.le)) ht j hj'
  have hm : f r ≤ w.gain f := by
    unfold r m
    rcases le_total (-w.a j) (w.b (j+1)) with e | e
    · rw [max_eq_left e]; exact hbnd.1
    · rw [max_eq_right e]
      exact (tilt_neg r (w.a j)).trans_le hbnd.2
  have hle : f h ≤ f r := by
    rcases rh.eq_or_lt with e | e
    · rw [e]
    exact (tilt_dec hp hs hr le_rfl e).le
  have hg := hle.trans hm
  unfold f at hg
  rw [tilt_gain, hw, tilt] at hg
  linarith
end
end SpatialMemory.Placement

