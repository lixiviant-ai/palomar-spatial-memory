module
public import R4.CosPoly
public import R4.Compare
public import R4.Trajectory

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology MeasureTheory
noncomputable section

/-- Graph of the Duhamel integral on finite sums of Neumann modes. -/
inductive Modes : Field → Field → Prop
  | single (n : ℤ) (k : ℝ → ℝ) (hk : Continuous k) :
      Modes (wave n (modeAmp n k)) (wave n k)
  | add {u v f g} (hu : Modes u f) (hv : Modes v g) : Modes (u+v) (f+g)

/-- Uniform extension from the dense subspace of finite cosine sums. -/
def Duhamel (T : ℝ) (u f : Field) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ v g : Field, Modes v g ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0:ℝ) 1, |v t x-u t x| ≤ δ ∧ |g t x-f t x| ≤ δ

theorem CosForce.modes {g : Field} (h : CosForce g) (T : ℝ) :
    ∃ v, Modes v g ∧ Heat T v g := by
  induction h with
  | wave n k hk => exact ⟨_,.single n k hk,mode_heat T n hk⟩
  | add _ _ ih jh =>
    obtain ⟨_,hm,hh⟩ := ih
    obtain ⟨_,hn,hv⟩ := jh
    exact ⟨_,.add hm hn,heat_sum hh hv⟩

theorem Mild.duhamel {T : ℝ} {u f : Field} (h : Mild T u f) (hT : 0 < T) :
    Duhamel T u f := by
  intro δ hd
  let d := δ/(2*T+1)
  have dp : 0 < d := by unfold d; positivity
  have eq : d*(2*T+1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g,hg,hgf⟩ := cos_dense h.2.1 dp
  obtain ⟨v,hm,hv⟩ := hg.modes T
  obtain ⟨w,k,hw,hwk⟩ := h.2.2 d dp
  have hdiff (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      |g t x-k t x| ≤ d+d := by
    refine (abs_sub_le _ (f t x) _).trans (add_le_add (hgf t ht x hx) ?_)
    exact (abs_sub_comm _ _).trans_le (hwk t ht x hx).2
  refine ⟨v,g,hm,?_⟩
  intro t ht x hx
  refine ⟨(abs_sub_le _ (w t x) _).trans ?_,(hgf t ht x hx).trans (by nlinarith)⟩
  have hl := hv.stability hw (add_nonneg dp.le dp.le) hdiff t ht x hx
  nlinarith [(hwk t ht x hx).1,ht.2]

end
end SpatialMemory.R4
