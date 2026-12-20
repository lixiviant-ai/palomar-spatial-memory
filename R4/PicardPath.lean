module
public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4
open Set Filter Topology Real
noncomputable section

abbrev X := Fin 3 → Field

def Paths (f : X) : Prop :=
  ∀ i, ContinuousOn (Function.uncurry (f i)) (Ici 0 ×ˢ Icc 0 1)

theorem Paths.cont {f : X} (h : Paths f) (T : ℝ) (i : Fin 3) : Cont T (f i) :=
  (h i).mono fun _ ht => ⟨ht.1.1,ht.2⟩

theorem Paths.of_slabs {f : X} (h : ∀ T : ℝ, 0 < T → ∀ i, Cont T (f i)) :
    Paths f := by
  intro i p hp
  have h0 : 0 ≤ p.1 := hp.1
  have ht : 0 < p.1 + 1 := by linarith
  apply (h _ ht i p ⟨⟨h0,by linarith⟩,hp.2⟩).mono_of_mem_nhdsWithin
  have hu : ∀ᶠ y in 𝓝[Ici 0 ×ˢ Icc 0 1] p, y.1 < p.1+1 :=
    (continuous_fst.continuousWithinAt (x := p)).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hu,self_mem_nhdsWithin] with q hq hx
  exact ⟨⟨hx.1,hq.le⟩,hx.2⟩

theorem Paths.slab_bound {f : X} (h : Paths f) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, t ∈ Icc 0 T → ∀ x ∈ Icc (0:ℝ) 1, |f i t x| ≤ C := by
  have hs : IsCompact (slab T) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun z : ℝ × ℝ => ∑ i, |f i z.1 z.2|) (slab T) :=
    continuousOn_finsetSum _ fun i _ => (h.cont T i).abs
  obtain ⟨C,hC⟩ := hs.bddAbove_image hc
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro i t ht x hx
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (hC (mem_image_of_mem _ (show (t,x) ∈ slab T from ⟨ht,hx⟩)))
  exact Finset.single_le_sum (f := fun i => |f i t x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

def PicardStep (L : ℝ) (F : X → X) : Prop :=
  ∀ f g, Paths f → Paths g → ∀ T D : ℝ, 0 < T → 0 ≤ D →
    (∀ i t, t ∈ Icc 0 T → ∀ x ∈ Icc (0:ℝ) 1,
      |f i t x - g i t x| ≤ D * exp (L*t)) →
    ∀ i t, t ∈ Icc 0 T → ∀ x ∈ Icc (0:ℝ) 1,
      |F f i t x - F g i t x| ≤ D/2 * exp (L*t)

end
end SpatialMemory.R4
