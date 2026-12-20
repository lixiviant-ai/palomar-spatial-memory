module
public import R4.Trajectory
public import R4.Box
public import R4.CosGlobal
public import R4.FlowMild
public import R4.ResidentFlow
public import R4.KineticsClass

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

theorem solve {A : ℝ} (hA : 0 < A) (ha : A ≤ 1) :
    ∃ b y c : Field, Trajectory A b y c ∧
      (∀ t > 0, ∀ x ∈ Ioc (0:ℝ) 1, 0 < b t x ∧ 0 < y t x ∧ 0 < c t x) ∧
      (∀ t ≥ 0, total b y c t = total b y c 0) ∧ 0 < total b y c 0 := by
  obtain ⟨b,y,c,hb,hy,hc,_,hm,eq⟩ :=
    flow_mild hA ha heat (fun _ hf _ hT => (heat_mild hf hT).1)
  have box (t : ℝ) (ht : 0 ≤ t) (x) (hx : x ∈ Icc (0:ℝ) 1) : b t x ∈ Ioc (0:ℝ) 1 := by
    have H := hm (t+1) (by linarith)
    exact ⟨mobile_positive hA ha H t ⟨ht,by linarith⟩ x hx,
      mobile_upper ha H t ⟨ht,by linarith⟩ x hx⟩
  have init (x) (hx : x ∈ Icc (0:ℝ) 1) : b 0 x = A/2 :=
    sub_eq_zero.mp ((hm 1 one_pos).initial zero_le_one hx)
  obtain ⟨rb,rp,ri,rd⟩ := resident_flow hA ha hb hy hc box
    (fun t ht x hx => (eq t ht x hx).1) (fun t ht x hx => (eq t ht x hx).2)
  have charge := physical_class hA hb hy hc init
    (fun t ht x hx => (eq t ht x hx).1) (fun t ht x hx => (eq t ht x hx).2)
    (fun t ht => (hm (t+1) (by linarith)).moment (by linarith) t ⟨ht,by linarith⟩)
  have bb (t : ℝ) (ht : 0 ≤ t) (x) (hx : x ∈ Icc (0:ℝ) 1) : b t x ∈ Icc (0:ℝ) 1 :=
    ⟨(box t ht x hx).1.le,(box t ht x hx).2⟩
  refine ⟨b,y,c,⟨hb,hy,hc,fun t ht x hx => ⟨bb t ht x hx,rb t ht x hx⟩,
    fun x hx => ⟨init x hx,ri x hx⟩,?_,?_,?_⟩,fun t ht x hx =>
      ⟨(box t ht.le x ⟨hx.1.le,hx.2⟩).1,rp t ht x hx⟩,charge⟩
  · intro T hT
    have H := hm T hT
    have E (t : ℝ) (ht : 0 ≤ t) (x) (hx : x ∈ Icc (0:ℝ) 1) :
        -1000*c t x*(b t x-y t x^2)+4*(A^2*x^4)*(c t x-b t x^4) =
        FB A x (b t x) (y t x) (c t x) := by
      rw [FB,clip_id (bb t ht x hx),clip_id (rb t ht x hx).1,clip_id (rb t ht x hx).2]
    refine ⟨H.1,H.2.1.congr (fun p hp => E p.1 hp.1.1 p.2 hp.2),?_⟩
    intro δ hd
    obtain ⟨w,g,hw,he⟩ := H.2.2 δ hd
    refine ⟨w,g,hw,?_⟩
    intro t ht x hx
    dsimp only
    rw [E t ht.1 x hx]
    exact he t ht x hx
  · intro t ht x hx
    simpa only [show (2:ℝ)*1000 = 2000 by norm_num] using (rd t ht x hx).1
  · intro t ht x hx
    rw [neg_mul,← mul_neg,neg_sub]
    exact (rd t ht x hx).2

end
end SpatialMemory.R4
