module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpatialMemory.Placement

open Real Set

noncomputable section

def phase (p s x : ℝ) : ℝ := arctan (p / s * tanh (p*x))

def speed (p s x : ℝ) : ℝ :=
  (p^2/s) / (1 + (1 + (p/s)^2) * sinh (p*x)^2)

variable {p s : ℝ}

@[simp] theorem phase_zero : phase p s 0 = 0 := by
  simp [phase, tanh_eq_sinh_div_cosh]

theorem phase_neg (x : ℝ) : phase p s (-x) = -phase p s x := by
  simp [phase, tanh_eq_sinh_div_cosh, mul_neg, neg_div]

theorem phase_deriv (hs : 0 < s) (x : ℝ) :
    HasDerivAt (phase p s) (speed p s x) x := by
  have hd : HasDerivAt (fun t : ℝ => p*t) p x := by
    simpa using (hasDerivAt_id' x).const_mul p
  have hc := Real.cosh_pos (p*x)
  have hh := ((hd.sinh.div hd.cosh hc.ne').const_mul (p/s)).arctan
  convert hh using 1
  · funext t
    simp [phase, tanh_eq_sinh_div_cosh]
  · simp only [speed, Pi.div_apply]
    field_simp
    rw [Real.cosh_sq]
    ring

theorem speed_lt (hp : 0 < p) (hs : 0 < s) {x y : ℝ} (h : |x| < |y|) :
    speed p s y < speed p s x := by
  have eq (t : ℝ) : sinh (p*t)^2 = sinh (p*|t|)^2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, sinh_neg, neg_sq]
  unfold speed
  rw [eq x, eq y]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have h1 := Real.sinh_strictMono (mul_lt_mul_of_pos_left h hp)
  have h2 : 0 ≤ sinh (p*|x|) := by
    simpa using Real.sinh_strictMono.monotone (show 0 ≤ p * |x| by positivity)
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by nlinarith) (by positivity)) _

def tilt (p s r x : ℝ) : ℝ := phase p s x - speed p s r * x

theorem tilt_deriv (hs : 0 < s) (r x : ℝ) :
    HasDerivAt (tilt p s r) (speed p s x - speed p s r) x := by
  convert (phase_deriv (p := p) hs x).sub ((hasDerivAt_id' x).const_mul (speed p s r)) using 1
  · funext t; simp [tilt]
  · simp

theorem tilt_inc (hp : 0 < p) (hs : 0 < s) {r x y : ℝ}
    (hl : -r ≤ x) (h : x < y) (hr : y ≤ r) : tilt p s r x < tilt p s r y := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun t _ => (tilt_deriv (p := p) hs r t).continuousAt.continuousWithinAt)
    (fun t _ => tilt_deriv (p := p) hs r t)
  have hc' : |c| < |r| := (abs_lt.mpr ⟨hl.trans_lt hc.1, hc.2.trans_le hr⟩).trans_le (le_abs_self _)
  have hpos := sub_pos.mpr (speed_lt hp hs hc')
  rw [he] at hpos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hpos)

theorem tilt_dec (hp : 0 < p) (hs : 0 < s) {r x y : ℝ}
    (hr : 0 ≤ r) (hl : r ≤ x) (h : x < y) : tilt p s r y < tilt p s r x := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun t _ => (tilt_deriv (p := p) hs r t).continuousAt.continuousWithinAt)
    (fun t _ => tilt_deriv (p := p) hs r t)
  have hc' : |r| < |c| := by
    rw [abs_of_nonneg hr]
    exact (hl.trans_lt hc.1).trans_le (le_abs_self _)
  have hneg := sub_neg.mpr (speed_lt hp hs hc')
  rw [he] at hneg
  have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp hneg
  linarith
@[simp] theorem tilt_neg (r x : ℝ) : tilt p s r (-x) = -tilt p s r x := by
  unfold tilt
  rw [phase_neg, mul_neg]
  ring

theorem tilt_max (hp : 0 < p) (hs : 0 < s) {r x : ℝ} (hr : 0 < r)
    (hl : -r ≤ x) (hne : x ≠ r) : tilt p s r x < tilt p s r r := by
  rcases hne.lt_or_gt with h | h
  · exact tilt_inc hp hs hl h le_rfl
  · exact tilt_dec hp hs hr.le le_rfl h

theorem tilt_pair (hp : 0 < p) (hs : 0 < s) {r a b : ℝ} (hr : 0 < r)
    (hab : a ≤ b) (hne : ¬ (a = -r ∧ b = r)) :
    tilt p s r b - tilt p s r a < 2 * tilt p s r r := by
  have h0 : 0 < tilt p s r r := by
    have h := tilt_inc hp hs (show -r ≤ 0 by linarith) hr le_rfl
    simpa [tilt] using h
  by_cases hx : r < a
  · rcases hab.eq_or_lt with e | h
    · rw [e]; linarith
    · linarith [tilt_dec hp hs hr.le hx.le h]
  by_cases hy : b < -r
  · rcases hab.eq_or_lt with e | h
    · rw [e]; linarith
    · have h' := tilt_dec hp hs hr.le (show r ≤ -b by linarith) (neg_lt_neg h)
      rw [tilt_neg, tilt_neg] at h'
      linarith
  rcases eq_or_ne a (-r) with h | h
  · have h' := tilt_max hp hs hr (le_of_not_gt hy) (fun e => hne ⟨h,e⟩)
    rw [h, tilt_neg]
    linarith
  · have h' := tilt_max hp hs hr (show -r ≤ -a by linarith) (by intro e; apply h; linarith)
    rw [tilt_neg] at h'
    rcases eq_or_ne b r with e | e
    · rw [e]; linarith
    · linarith [tilt_max hp hs hr (le_of_not_gt hy) e]

theorem phase_inc (hs : 0 < s) (hp : 0 < p) : StrictMono (phase p s) := by
  intro x y h
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun t _ => (phase_deriv (p := p) hs t).continuousAt.continuousWithinAt)
    (fun t _ => phase_deriv (p := p) hs t)
  have hpos : 0 < speed p s c := by unfold speed; positivity
  rw [he] at hpos
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp hpos)

theorem phase_pos (hs : 0 < s) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    0 < phase p s x := by
  simpa using phase_inc hs hp hx

@[simp] theorem tilt_zero (r : ℝ) : tilt p s r 0 = 0 := by simp [tilt]

end
end SpatialMemory.Placement

