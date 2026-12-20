module

public import SpatialMemory.SixLimit

@[expose] public section

namespace SpatialMemory.Strength.Six
open MeasureTheory Set Filter Topology
noncomputable section

open scoped unitInterval

/-- A smooth conserved difference on the reflecting interval. -/
def square (x : I) := (x:ℝ)^2

theorem squareBand : ∀ᶠ h : ℝ in 𝓝[>] 0,
    (1/3:ℝ)*h^((2:ℝ)-3/2) ≤ volume.real {x : I | h ≤ square x ∧ square x ≤ 2*h} := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with h h0 hh
  change 0 < h at h0
  change h ≤ 1/4 at hh
  have r := Real.sqrt_nonneg h
  have r2 := Real.sq_sqrt h0.le
  have small : Real.sqrt h ≤ 1/2 := by nlinarith
  let x : I := ⟨Real.sqrt h,r,by linarith⟩
  let y : I := ⟨4/3*Real.sqrt h,by linarith,by linarith⟩
  have sub : Icc x y ⊆ {w : I | h ≤ square w ∧ square w ≤ 2*h} := by
    intro w hw
    have h1 : Real.sqrt h ≤ (w:ℝ) := hw.1
    have h2 : (w:ℝ) ≤ 4/3*Real.sqrt h := hw.2
    exact ⟨r2.ge.trans (pow_le_pow_left₀ r h1 2),
      (pow_le_pow_left₀ w.2.1 h2 2).trans (by nlinarith)⟩
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_def,unitInterval.volume_Icc,ENNReal.toReal_ofReal
    (show (0:ℝ) ≤ (y:ℝ)-x by change (0:ℝ) ≤ 4/3*Real.sqrt h-Real.sqrt h; linarith),
    show (2:ℝ)-3/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  change (1/3:ℝ)*Real.sqrt h ≤ 4/3*Real.sqrt h-Real.sqrt h
  linarith

/-- Theorem 4.7 with a concrete smooth difference and no geometric input. -/
theorem squareExtinction {L H : ℝ} (hL : 12 ≤ L) (hH : 0 ≤ H) :
    ∀ᶠ K : ℝ in atTop, ∀ P : ℝ → Fields I → Prop,
      LocalTheory volume square 2 8 2 K L (3/2) H P →
      ∀ᶠ A : ℝ in 𝓝[>] 0, Compatible volume square 2 8 A ∧
        ∃ (u : Flow volume square 2 8 2 A K L (3/2) H) (M D : ℝ),
          P A u.toFields ∧ 1 ≤ M ∧ 2 ≤ D ∧
          u.life = Ici 1 ∧ u.toFields.bounded u.life ∧ Decay u.toFields square M D := by
  refine extinction (by unfold square; fun_prop) (fun x =>
    ⟨sq_nonneg _,pow_le_one₀ x.2.1 x.2.2⟩) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num; linarith) (by norm_num : (0:ℝ) < 1/3) ?_ hH
  simpa only [Nat.cast_ofNat] using squareBand

end
end SpatialMemory.Strength.Six
