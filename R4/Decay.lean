module
public import R4.Trajectory
public import R4.Surface
public import R4.Release
public import R4.Mild

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

variable {A T : ℝ} {b y c : Field}

private theorem strict_load {s x u v w : ℝ} (hA : 0 < A) (ha : A ≤ 1/10^30)
    (hs : 1 ≤ s) (hx : x ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) (hu : u = W A s x)
    (hl : (s*x)^4 ≤ 2 → x^3/9 ≤ w/A^2)
    (hr : 1000*(w/A^2)*v^2 + 4*A^2*x^4*(w/A^2) ≤ A/(10*s^7)) :
    -1000*w*(u-v^2)+4*(A^2*x^4)*(w-u^4) < Ws A s x*(A^2/(4*s^3))-Wxx A s x := by
  have hp := zero_lt_one.trans_le hs
  have h := W_barrier hA ha hs hx (div_nonneg hw (sq_nonneg A)) hl
  have h1 := mul_lt_mul_of_pos_right h (show 0 < A^2/(4*s^3) by positivity)
  rw [hu]
  calc
    _ ≤ A^2*((1000*(w/A^2)*v^2 + 4*A^2*x^4*(w/A^2)) - 1000*(w/A^2)*W A s x) := by
      field_simp
      nlinarith only [show 0 ≤ A^2*x^4*(W A s x)^4 by positivity]
    _ ≤ A^2*(A/(10*s^7) - 1000*(w/A^2)*W A s x) := mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) (sq_nonneg _)
    _ < _ := by
      rw [lt_sub_iff_add_lt]
      apply lt_of_eq_of_lt _ h1
      field_simp
      ring

theorem Trajectory.decay (h : Trajectory A b y c) (hA : 0 < A) (ha : A ≤ 1/10^30)
    (T : ℝ) (hT : 0 ≤ T) (X : ℝ) (hX : X ∈ Icc (0:ℝ) 1) :
    b T X ≤ 2*A/(clock A T)^3 := by
  have hi (x) (hx : x ∈ Icc (0:ℝ) 1) : A/2 < roof A 0 x := by
    simpa [roof,clock] using W_init hA ha hx
  apply le_trans _ (W_bounds hA ha (clock_one hT) hX).2
  change b T X ≤ roof A T X
  by_contra! bad
  have cb : Cont T b := h.cb.mono fun _ p => ⟨p.1.1,p.2⟩
  obtain ⟨a,hat,x,hx,he,pre⟩ := contact (f := fun t x => b t x - roof A t x) hT
    (cb.sub (roof_cont A T)) (fun z hz => sub_neg.mpr ((h.init z hz).1.trans_lt (hi z hz)))
    ⟨X,hX,sub_nonneg.mpr bad.le⟩
  have hs := (h.mobile a hat.1).below (roof_test hA a) (loadW_cont A a)
    (fun z hz => sub_pos.mpr (hi z hz)) (by
      intro t ht z hz hv
      have eq : b t z = roof A t z := le_antisymm
        (sub_nonpos.mp (pre t ⟨ht.1.le,ht.2⟩ z hz)) (by linarith only [hv])
      have box (r) (hr : r ∈ Icc 0 t) :
          b r z ∈ Icc 0 (2*A/(clock A r)^3) ∧ 0 ≤ c r z ∧ 0 ≤ y r z := by
        obtain ⟨hb,hy,hc⟩ := h.box r hr.1 z hz
        exact ⟨⟨hb.1,(sub_nonpos.mp (pre r ⟨hr.1,hr.2.trans ht.2⟩ z hz)).trans
          (W_bounds hA ha (clock_one hr.1) hz).2⟩,hc.1,hy.1⟩
      have rel := release (b := b) (c := c) (y := y) hA ha ht.1.le hz box
        ⟨(h.init z hz).2.2,(h.init z hz).2.1⟩ (h.cc.mono fun _ p => ⟨p.1.1,p.2⟩)
        (h.cy.mono fun _ p => ⟨p.1.1,p.2⟩)
        (fun s hs => h.catalyst s hs.1 z hz) (fun s hs => h.store s hs.1 z hz)
      exact strict_load hA ha (clock_one ht.1.le) hz (h.box t ht.1.le z hz).2.2.1 eq
        rel.1 rel.2) a ⟨hat.1.le,le_rfl⟩ x hx
  linarith only [hs,he]

theorem Trajectory.small (h : Trajectory A b y c) (hA : 0 < A) (ha : A ≤ 1/10^30)
    (a η : ℝ) (hp : 0 < a) (he : 0 < η) :
    ∃ t ≥ a, ∀ x ∈ Icc (0:ℝ) 1, b t x ≤ η := by
  let s := max (clock A a) (2*A/η)
  have hs : clock A a ≤ s := le_max_left _ _
  have hs1 : 1 ≤ s := (clock_one hp.le).trans hs
  have ht : a ≤ unclock A s := by
    calc
      a = unclock A (clock A a) := (unclock_clock hA hp.le).symm
      _ ≤ _ := by
        have : 0 < clock A a := zero_lt_one.trans_le (clock_one hp.le)
        unfold unclock
        gcongr
  refine ⟨_,ht,fun x hx => (h.decay hA ha _ (hp.le.trans ht) x hx).trans ?_⟩
  rw [clock_unclock hA hs1,div_le_iff₀ (by have := zero_lt_one.trans_le hs1; positivity),mul_comm η]
  apply (div_le_iff₀ he).mp
  exact (le_max_right _ _ : 2*A/η ≤ s).trans (by rw [pow_succ]; exact le_mul_of_one_le_left (zero_le_one.trans hs1) (one_le_pow₀ hs1))

end
end SpatialMemory.R4
