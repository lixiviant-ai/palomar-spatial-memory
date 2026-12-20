module

public import SpatialMemory.PlacementRoot

@[expose] public section
namespace SpatialMemory.Placement

open Real Finset Set

noncomputable section

/-- A physical layout, read left to right as a gap, a patch, another gap,
another patch, and so on, closing with a final gap. Only indices below N
are read in either array. Length zero implements an unused patch. -/
structure Layout (N : ℕ) (h : ℝ) where
  length : ℕ → ℝ
  gap : ℕ → ℝ
  tail : ℝ
  nonneg : ∀ i < N, 0 ≤ length i ∧ 0 ≤ gap i
  right : 0 ≤ tail
  patches : ∑ i ∈ range N, length i = h
  gaps : (∑ i ∈ range N, gap i) + tail = 1-h

variable {N : ℕ} {β h t : ℝ}

def Layout.Centered (L : Layout N h) : Prop :=
  (∀ i < N, L.length i = h/N ∧
    L.gap i = if i = 0 then (1-h)/(2*N) else (1-h)/N) ∧
    L.tail = (1-h)/(2*N)

/-- Exact positive-mode transfer for a binary Neumann well. The independent
coordinate on a patch is the signed distance to the minimum of the continued
hyperbolic cosine. In a gap the phase falls with slope `-√t`. -/
def Layout.Mode (L : Layout N h) (β t : ℝ) : Prop :=
  t ∈ Ioo 0 β ∧ ∃ w : Walk N,
    let f := phase (√(β-t)) (√t)
    (∀ i < N, w.b (i+1) - w.a i = L.length i ∧
      f (w.b i) - f (w.a i) = √t * L.gap i) ∧
      f (w.b N) = √t * L.tail

theorem Walk.total {L : Layout N h} (w : Walk N) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hw : ∀ i < N, w.b (i+1) - w.a i = L.length i ∧ f (w.b i) - f (w.a i) = √t * L.gap i)
    (hend : f (w.b N) = √t * L.tail) :
    w.gain id = h ∧ w.gain f = √t * (1-h) := by
  constructor
  · exact (sum_congr rfl fun i hi => (hw i (mem_range.mp hi)).1).trans L.patches
  · rw [← L.gaps, mul_add, mul_sum, ← hend]
    have ht := sum_range_sub (fun n => f (w.b n)) N
    rw [w.init, hf, sub_zero] at ht
    unfold gain
    rw [← ht, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    linarith [(hw i (mem_range.mp hi)).2]

theorem Layout.Mode.bounds {L : Layout N h} (hm : L.Mode β t) (hn : 0 < N)
    (hh : 0 < h) : 0 ≤ residual β h 1 t ∧ residual β h (2*N) t ≤ 0 ∧
      (residual β h (2*N) t = 0 → L.Centered) := by
  obtain ⟨ht,w,hw,he⟩ := hm
  have hs := sqrt_pos.mpr ht.1
  have hp := sqrt_pos.mpr (sub_pos.mpr ht.2)
  let f := phase (√(β-t)) (√t)
  obtain ⟨hc,hg⟩ := w.total (L := L) f phase_zero hw he
  have hu := w.gain_max hp hs hn hh hc
  have hl := w.gain_min hp hs hn hc
  change w.gain f ≤ 2*N*f (h/(2*N)) ∧ _ at hu
  change f h ≤ w.gain f at hl
  rw [hg] at hl
  unfold residual
  refine ⟨by simpa using sub_nonneg.mpr hl, sub_nonpos.mpr (hg.symm.trans_le hu.1), ?_⟩
  intro hz
  let r := h/(2*N)
  have ha := hu.2.mp (hg.trans (sub_eq_zero.mp hz))
  have hfr : f r = √t * ((1-h)/(2*N)) := by
    rw [← mul_div_assoc, eq_div_iff (by positivity : (2:ℝ)*N ≠ 0)]
    exact (mul_comm _ _).trans (sub_eq_zero.mp hz).symm
  have hb (i) (hi : i ≤ N) : f (w.b i) = if i = 0 then 0 else f r := by
    cases i with
    | zero => simp [w.init,f]
    | succ i => rw [(ha i hi).2, ite_eq_right (Nat.succ_ne_zero _)]
  constructor
  · intro i hi
    obtain ⟨h1,h2⟩ := hw i hi
    rw [(ha i hi).1, (ha i hi).2] at h1
    change f (w.b i) - f (w.a i) = _ at h2
    rw [hb i hi.le, (ha i hi).1, show f (-r) = -f r from phase_neg _, hfr] at h2
    constructor
    · rw [← h1]; field_simp; ring
    · apply mul_left_cancel₀ hs.ne'
      split <;> rename_i e
      · rw [ite_eq_left e] at h2; linarith
      · rw [ite_eq_right e] at h2
        rw [← h2]
        field_simp
        ring
  · apply mul_left_cancel₀ hs.ne'
    exact he.symm.trans ((hb N le_rfl).trans ((ite_eq_right hn.ne').trans hfr))

theorem Layout.Centered.mode {L : Layout N h} (hc : L.Centered) (hn : 0 < N)
    (hh : 0 < h) (ht : t ∈ Ioo 0 β) (hz : residual β h (2*N) t = 0) :
    L.Mode β t := by
  let r := h/(2*N)
  have hr : 0 ≤ r := by unfold r; positivity
  let w : Walk N := {
    a := fun _ => -r
    b := fun i => if i = 0 then 0 else r
    init := by simp
    patch := by intro i _; simp; linarith
    gap := by intro i _; split <;> linarith
    terminal := by simp [hn.ne',hr] }
  let f := phase (√(β-t)) (√t)
  have hfr : f r = √t * ((1-h)/(2*N)) := by
    rw [← mul_div_assoc, eq_div_iff (by positivity : (2:ℝ)*N ≠ 0)]
    exact (mul_comm _ _).trans (sub_eq_zero.mp hz).symm
  refine ⟨ht,w,?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := hc.1 i hi
    simp only [w, h1, h2, Nat.succ_ne_zero, ite_false, phase_neg]
    constructor
    · unfold r; field_simp; ring
    · change f (if i = 0 then 0 else r) - -f r = _
      rw [hfr]
      split
      · simp [f]
      · rw [hfr]; field_simp; ring
  · simpa [w, hn.ne', hc.2] using hfr

theorem centered_exists (hn : 0 < N) (hh : 0 < h) (hu : h < 1) :
    ∃ L : Layout N h, L.Centered := by
  let g := (1-h)/(2*N)
  have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hu.le) (by positivity)
  let L : Layout N h := {
    length := fun _ => h/N
    gap := fun i => if i = 0 then g else (1-h)/N
    tail := g
    nonneg := by
      intro i _
      refine ⟨by positivity,?_⟩
      split
      · exact hg
      · exact div_nonneg (sub_nonneg.mpr hu.le) (by positivity)
    right := hg
    patches := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    gaps := by
      have he (i : ℕ) : (if i = 0 then g else (1-h)/N) =
          (1-h)/N - (if i = 0 then g else 0) := by
        split
        · unfold g; field_simp; ring
        · ring
      simp_rw [he]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      simp [hn]
      field_simp }
  exact ⟨L, fun _ _ => ⟨rfl,rfl⟩,rfl⟩

def Layout.EndPatch (L : Layout N h) : Prop :=
  (∀ i < N, L.length i = (if i = N-1 then h else 0) ∧ L.gap i = 0) ∧
    L.tail = 1-h

theorem end_exists (hn : 0 < N) (hh : 0 < h) (hu : h < 1)
    (ht : t ∈ Ioo 0 β) (hz : residual β h 1 t = 0) :
    ∃ L : Layout N h, L.EndPatch ∧ L.Mode β t := by
  let L : Layout N h := {
    length := fun i => if i = N-1 then h else 0
    gap := fun _ => 0
    tail := 1-h
    nonneg := by intro i _; split <;> simp [hh.le]
    right := sub_nonneg.mpr hu.le
    patches := by simp [show N-1 < N by omega]
    gaps := by simp }
  let w : Walk N := {
    a := fun _ => 0
    b := fun i => if i = N then h else 0
    init := by simp [hn.ne]
    patch := by intro i _; split <;> simp [hh.le]
    gap := by intro i _; split <;> simp [hh.le]
    terminal := by simp [hh.le] }
  refine ⟨L, ⟨fun _ _ => ⟨rfl,rfl⟩,rfl⟩,ht,w,?_,?_⟩
  · intro i hi
    simp [L,w,hi.ne,show i+1 = N ↔ i = N-1 by omega]
  · simpa [L,w] using (show phase (√(β-t)) (√t) h = √t * (1-h) by
      simpa [residual] using (sub_eq_zero.mp hz).symm)

theorem optimal_array (hn : 0 < N) (hb : 0 < β) (hh : 0 < h) (hu : h < 1) :
    ∃ lo hi : ℝ, (lo ∈ Ioo 0 β ∧ residual β h 1 lo = 0) ∧
      (hi ∈ Ioo 0 β ∧ residual β h (2*N) hi = 0) ∧
      (∃ L : Layout N h, L.EndPatch ∧ L.Mode β lo) ∧
      (∃ L : Layout N h, L.Centered ∧ L.Mode β hi) ∧
      (∀ L : Layout N h, L.Mode β hi ↔ L.Centered) ∧
      (∀ L : Layout N h, ∀ t, L.Mode β t → lo ≤ t ∧ t ≤ hi) := by
  obtain ⟨lo,hl,_⟩ := root_exists hb hh hu (show (0 : ℝ) < 1 by norm_num)
  have hm : 0 < (2:ℝ)*N := by positivity
  obtain ⟨hi,hr,_⟩ := root_exists hb hh hu hm
  obtain ⟨L,hL⟩ := centered_exists hn hh hu
  refine ⟨lo,hi,hl,hr,end_exists hn hh hu hl.1 hl.2,
    ⟨L,hL,hL.mode hn hh hr.1 hr.2⟩,?_,?_⟩
  · intro K
    exact ⟨fun hk => (hk.bounds hn hh).2.2 hr.2,fun hc => hc.mode hn hh hr.1 hr.2⟩
  · intro K t hk
    obtain ⟨h1,h2,_⟩ := hk.bounds hn hh
    exact ⟨residual_order hh hu zero_lt_one hk.1.1 (hl.2.trans_le h1),
      residual_order hh hu hm hr.1.1 (h2.trans_eq hr.2.symm)⟩

end
end SpatialMemory.Placement

