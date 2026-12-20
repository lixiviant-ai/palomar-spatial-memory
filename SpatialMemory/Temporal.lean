module

public import SpatialMemory.Attraction

@[expose] public section
namespace SpatialMemory

open Filter Topology Set
noncomputable section
variable {F P V : Type*} [Fintype P]
    {mass : F → P → ℝ} {allowed : Set P → Set V} {Q : F → ℝ → Set P → V → ℝ}
    {H D : F → ℝ → ℝ}

/-- The early-slice reduction. A charge on omitted types can leak over long
times. First select a finite time horizon using the retained volume scale
and the entropy budget. Only then send the omitted volume to zero. -/
theorem attraction_of_slices
    (hn : ∀ f p, 0 ≤ mass f p) (hs : ∀ f, ∑ p, mass f p = 1)
    (budget : Budget H D) (hem : Emerging mass allowed Q)
    (leak : ∀ T : ℝ, 0 < T → ∃ L : ℝ, 0 < L ∧ ∀ f t, t ∈ Icc 0 T →
      ∀ C, ∀ v ∈ allowed C, |Q f t C v - Q f 0 C v| ≤ L * omitted mass C f)
    (small : ∀ C : Set P, C.Nonempty → ∀ r ε : ℝ, 0 < r → 0 < ε →
      ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ f t, a ≤ t → (∀ p ∈ C, r ≤ mass f p) →
        omitted mass C f < d → D f t < d →
        (∀ v ∈ allowed C, |Q f t C v| < d) → H f t < ε) : Attracted H := by
  unfold Attracted
  by_contra! h
  obtain ⟨ε,he,hfail⟩ := h
  have hbad (n : ℕ) := hfail ((n:ℝ)+1) (by positivity)
  choose f t ht hgap using hbad
  obtain ⟨φ,C,r,hφ,hC,hr,hm,ho⟩ := mass_subsequence hn hs f
  obtain ⟨a,d,ha,hd,Hs⟩ := small C hC r ε hr he
  obtain ⟨T,hT,hslice⟩ := budget.slice ha hd
  have hT0 := ha.trans_le hT
  obtain ⟨L,hL,hl⟩ := leak T hT0
  obtain ⟨δ,hδ,hq⟩ := hem C hC (d/2) (half_pos hd)
  have hlate : ∀ᶠ n in atTop, T ≤ (φ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop T)
  obtain ⟨n,hrn,htn,hod,hoδ,hoL⟩ := (hm.and (hlate.and
    ((ho.eventually (gt_mem_nhds hd)).and ((ho.eventually (gt_mem_nhds hδ)).and
    (ho.eventually (gt_mem_nhds (div_pos (half_pos hd) hL))))))).exists
  obtain ⟨s,hst,hsd⟩ := hslice (f (φ n))
  have hs0 := ha.le.trans hst.1
  have hq' (v : V) (hv : v ∈ allowed C) : |Q (f (φ n)) s C v| < d := by
    have hh := hl (f (φ n)) s ⟨hs0,hst.2⟩ C v hv
    have hb := hq (f (φ n)) hoδ v hv
    have hdt := (lt_div_iff₀ hL).mp hoL
    rw [abs_lt] at hb ⊢
    exact ⟨by linarith [(neg_le_abs _).trans hh],by linarith [(le_abs_self _).trans hh]⟩
  have hs' := Hs (f (φ n)) s hst.1 hrn hod hsd hq'
  have htime : s ≤ t (φ n) := by linarith [hst.2,ht (φ n)]
  exact hs'.not_ge ((hgap (φ n)).trans
    (budget.decreasing _ hs0 (hs0.trans htime) htime))

/-- A fixed observation time controls initial discrepancies on every
nearly conserved direction, including families with changing supports. -/
theorem emerging_of_attraction (att : Attracted H)
    (test : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ f t, 0 < t →
      H f t < d → ∀ C, ∀ v ∈ allowed C, |Q f t C v| < ε)
    (leak : ∀ T : ℝ, 0 < T → ∃ L : ℝ, 0 < L ∧ ∀ f t, t ∈ Icc 0 T →
      ∀ C, ∀ v ∈ allowed C, |Q f t C v - Q f 0 C v| ≤ L * omitted mass C f) :
    Emerging mass allowed Q := by
  intro C _ ε he
  obtain ⟨d,hd,htest⟩ := test _ (half_pos he)
  obtain ⟨T,hT,Ht⟩ := att d hd
  obtain ⟨L,hL,hl⟩ := leak T hT
  refine ⟨ε/2/L,div_pos (half_pos he) hL,?_⟩
  intro f hf v hv
  have h1 := htest f T hT (Ht f T le_rfl) C v hv
  have h2 := hl f T ⟨hT.le,le_rfl⟩ C v hv
  have h3 := (lt_div_iff₀ hL).mp hf
  rw [abs_lt] at h1 ⊢
  exact ⟨by linarith [(le_abs_self _).trans h2],by linarith [(neg_le_abs _).trans h2]⟩

end
end SpatialMemory
