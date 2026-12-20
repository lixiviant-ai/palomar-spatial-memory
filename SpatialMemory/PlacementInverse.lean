module

public import SpatialMemory.PlacementModel
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace SpatialMemory.Placement

open Real Set Filter Topology

noncomputable section
variable {β h t m n : ℝ} {N : ℕ}

theorem residual_subdivide (hh : 0 < h) (ht : t ∈ Ioo 0 β)
    (hm : 0 < m) (hmn : m < n) :
    residual β h n t < residual β h m t := by
  let p := √(β-t)
  let s := √t
  have hp : 0 < p := sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hs : 0 < s := sqrt_pos.mpr ht.1
  have hn := hm.trans hmn
  let x := h/n
  let y := h/m
  have hx : 0 < x := div_pos hh hn
  have hxy : x < y := div_lt_div_of_pos_left hh hm hmn
  have h1 := tilt_dec hp hs hx.le le_rfl hxy
  have h2 : 0 < tilt p s x x := by
    simpa using tilt_inc hp hs (show -x ≤ 0 by linarith) hx le_rfl
  have h3 := mul_lt_mul_of_pos_left h1 hm
  have h4 := mul_lt_mul_of_pos_right hmn h2
  unfold tilt at h3 h4
  have h5 : m*y = n*x := by unfold x y; field_simp
  change s*(1-h) - n*phase p s x < s*(1-h) - m*phase p s y
  linarith [congrArg (fun u => speed p s x * u) h5]

theorem residual_bracket (hh : 0 < h) (ht : t ∈ Ioo 0 β) (hm : 0 < m) :
    let s := √t
    let p := √(β-t)
    (t-β*h)/s < residual β h m t ∧
      residual β h m t < s*(1-h) - h*speed p s (h/m) := by
  let p := √(β-t)
  let s := √t
  have hp : 0 < p := sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hs : 0 < s := sqrt_pos.mpr ht.1
  have hx := div_pos hh hm
  have h1 := tilt_dec hp hs le_rfl le_rfl hx
  have h2 := tilt_inc hp hs (show -(h/m) ≤ 0 by linarith) hx le_rfl
  rw [tilt_zero,tilt] at h1 h2
  have he (c : ℝ) : m * (c*(h/m)) = c*h := by field_simp
  have h3 := mul_lt_mul_of_pos_left h1 hm
  have h4 := mul_lt_mul_of_pos_left h2 hm
  rw [mul_sub, he, mul_zero] at h3 h4
  have heq : (t-β*h)/s = s*(1-h) - speed p s 0 * h := by
    have he1 : s^2 = t := sq_sqrt ht.1.le
    have he2 : p^2 = β-t := sq_sqrt (sub_nonneg.mpr ht.2.le)
    simp [speed,he2]
    field_simp
    nlinarith [congrArg (fun u => h*u) he1]
  change (t-β*h)/s < s*(1-h) - m*phase p s (h/m) ∧
    s*(1-h) - m*phase p s (h/m) < s*(1-h) - h*speed p s (h/m)
  rw [heq]
  constructor <;> linarith

theorem residual_limit (hh : 0 < h) (ht : t ∈ Ioo 0 β) :
    Tendsto (fun k : ℕ => residual β h (2*k) t) atTop (𝓝 ((t-β*h)/√t)) := by
  let s := √t
  let p := √(β-t)
  have hs : 0 < s := sqrt_pos.mpr ht.1
  have hc : Continuous (speed p s) := by
    unfold speed
    fun_prop (disch := intros; positivity)
  have hz : Tendsto (fun k : ℕ => h/(2*k)) atTop (𝓝 0) := by
    have e (k : ℕ) : h/(2*k) = h/2/k := by simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    simp_rw [e]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  have hu := tendsto_const_nhds (x := s*(1-h)) |>.sub
    ((hc.continuousAt.tendsto.comp hz).const_mul h)
  have heq : s*(1-h) - h*speed p s 0 = (t-β*h)/√t := by
    have he1 : s^2 = t := sq_sqrt ht.1.le
    have he2 : p^2 = β-t := sq_sqrt (sub_nonneg.mpr ht.2.le)
    change _ = (t-β*h)/s
    simp [speed,he2]
    field_simp
    nlinarith [congrArg (fun u => h*u) he1]
  rw [heq] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (residual_bracket hh ht (by positivity : 0 < (2:ℝ)*k)).1.le
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (residual_bracket hh ht (by positivity : 0 < (2:ℝ)*k)).2.le

theorem inverse_design (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    (ht : 0 < t) :
    (∃ L : Layout N h, ∃ x, L.Mode β x ∧ t ≤ x) ↔
      residual β h (2*N) t ≤ 0 := by
  have hm : 0 < (2:ℝ)*N := by positivity
  constructor
  · rintro ⟨L,x,hx,htx⟩
    have hk := (hx.bounds hn hh).2.1
    rcases htx.eq_or_lt with rfl | hlt
    · exact hk
    · exact (residual_strict hh hu hm ht hlt).le.trans hk
  · intro hres
    obtain ⟨x,hx,_⟩ := root_exists hb hh hu hm
    obtain ⟨L,hL⟩ := centered_exists hn hh hu
    exact ⟨L,x,hL.mode hn hh hx.1 hx.2,residual_order hh hu hm hx.1.1
      (hres.trans_eq hx.2.symm)⟩

theorem finite_design (hb : 0 < β) (hh : 0 < h) (hu : h < 1) (ht : 0 < t) :
    (∃ N : ℕ, 0 < N ∧ ∃ L : Layout N h, ∃ x, L.Mode β x ∧ t ≤ x) ↔ t < β*h := by
  constructor
  · rintro ⟨n,hn,L,x,hx,htx⟩
    have h1 := (residual_bracket hh hx.1 (by positivity : 0 < (2:ℝ)*n)).1
    have h2 := h1.trans_le (hx.bounds hn hh).2.1
    have h3 := (div_lt_iff₀ (sqrt_pos.mpr hx.1.1)).mp h2
    linarith
  · intro hlt
    have ht' : t ∈ Ioo 0 β := ⟨ht, hlt.trans (by nlinarith)⟩
    have ev := (residual_limit hh ht').eventually
      (gt_mem_nhds (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sqrt_pos.mpr ht)))
    obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and ev).exists
    exact ⟨n,hn,(inverse_design hn hb hh hu ht).mpr (le_of_lt he)⟩

theorem optimal_sequence (hb : 0 < β) (hh : 0 < h) (hu : h < 1)
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → a n ∈ Ioo 0 β ∧ residual β h (2*n) (a n) = 0) :
    StrictMonoOn a (Ioi 0) ∧ Tendsto a atTop (𝓝 (β*h)) := by
  have mono : StrictMonoOn a (Ioi 0) := by
    intro i hi j hj hij
    change 0 < i at hi
    change 0 < j at hj
    have h1 := residual_subdivide hh (ha i hi).1 (by positivity : 0 < (2:ℝ)*i)
      (show (2:ℝ)*i < 2*j by gcongr)
    rw [(ha i hi).2, ← (ha j hj).2] at h1
    by_contra! he
    rcases he.eq_or_lt with e | e
    · rw [e] at h1; exact lt_irrefl _ h1
    · exact (residual_strict hh hu (by positivity) (ha j hj).1.1 e).not_ge h1.le
  refine ⟨mono,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    by_cases hx' : 0 < x
    · obtain ⟨n,hn,L,t,ht,hxt⟩ := (finite_design hb hh hu hx').mpr hx
      have h1 := (ht.bounds hn hh).2.1.trans_eq (ha n hn).2.symm
      have h2 := residual_order hh hu (by positivity) (ha n hn).1.1 h1
      filter_upwards [eventually_gt_atTop n] with j hj
      exact (hxt.trans h2).trans_lt (mono hn (hn.trans hj) hj)
    · filter_upwards [eventually_gt_atTop 0] with j hj
      exact (le_of_not_gt hx').trans_lt (ha j hj).1.1
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with j hj
    obtain ⟨L,hL⟩ := centered_exists hj hh hu
    exact ((finite_design hb hh hu (ha j hj).1.1).mp
      ⟨j,hj,L,a j,hL.mode hj hh (ha j hj).1 (ha j hj).2,le_rfl⟩).trans hx

end
end SpatialMemory.Placement

