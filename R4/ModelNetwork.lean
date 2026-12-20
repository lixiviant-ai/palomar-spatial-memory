module

public import R4.Model
public import SpatialMemory.SelectionReaction

@[expose] public section

namespace SpatialMemory.R4

open MeasureTheory Set Selection
noncomputable section

/-- Complexes on the two reversible pairs in species order B,Y,C. -/
def src : Fin 4 → Fin 3 → ℕ :=
  ![![1,0,1], ![0,2,1], ![0,0,1], ![4,0,0]]

def dst : Fin 4 → Fin 3 → ℕ :=
  ![![0,2,1], ![1,0,1], ![4,0,0], ![0,0,1]]

def rates (ε x : ℝ) : Fin 4 → ℝ := ![1000,1000,ε*x^4,ε*x^4]

theorem rate_data {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (i : Fin 4) :
    Continuous (fun x => rates ε x i) ∧ ∀ x ∈ Ioc (0:ℝ) 1, rates ε x i ∈ Ioc (0:ℝ) 1000 := by
  constructor
  · fin_cases i <;> simp [rates] <;> fun_prop
  · intro x hx
    have h := pow_le_one₀ hx.1.le hx.2 (n := 4)
    have hl : 0 < ε*x^4 := mul_pos he (pow_pos hx.1 _)
    have hu : ε*x^4 ≤ 1000 := ((mul_le_of_le_one_right he.le h).trans he').trans (by norm_num)
    fin_cases i <;> norm_num [rates,hl,hu]

/-- The unit reference balances each reversible pair, even at the endpoint. -/
theorem network_balance (ε x : ℝ) : Balance src dst (rates ε x) (fun _ => 1) := by
  intro ψ
  simp [Fin.sum_univ_four,mono,rates,src,dst]
  ring

/-- Signed physical fluxes, with positive sign from left to right. -/
theorem network_reaction (ε x b y c : ℝ) :
    reaction src dst (rates ε x) ![b,y,c] =
      ![-1000*c*(b-y^2)+4*(ε*x^4)*(c-b^4), 2*1000*c*(b-y^2), -(ε*x^4)*(c-b^4)] := by
  ext i
  fin_cases i <;> norm_num [reaction,mono,Fin.sum_univ_four,Fin.prod_univ_three,src,dst,rates] <;> ring

/-- A local invariant is determined entirely by its mobile coefficient.
In particular there is no independent pointwise resident constraint. -/
theorem invariant_shape (w : Fin 3 → ℝ) :
    Invariant src dst univ univ w ↔ w 1 = w 0 / 2 ∧ w 2 = 4 * w 0 := by
  constructor
  · intro h
    have h₁ := h.2 0 (mem_univ _)
    have h₂ := h.2 2 (mem_univ _)
    norm_num [src,dst,Fin.sum_univ_three] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨by simp,?_⟩
    intro i _
    fin_cases i <;> norm_num [src,dst,Fin.sum_univ_three,h₁,h₂] <;> ring

/-- The sole conserved total is the mean of B + Y/2 + 4C. -/
def total (b y c : ℝ → ℝ → ℝ) (t : ℝ) :=
  (∫ x, b t x ∂vessel) + (∫ x, y t x ∂vessel) / 2 + 4 * (∫ x, c t x ∂vessel)

theorem conserved (b y c : ℝ → ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → ∃ g j : ℝ, (∫ x, b t x ∂vessel) - (∫ x, b 0 x ∂vessel) = -g+4*j ∧
      (∫ x, y t x ∂vessel) - (∫ x, y 0 x ∂vessel) = 2*g ∧
      (∫ x, c t x ∂vessel) - (∫ x, c 0 x ∂vessel) = -j) :
    ∀ t, 0 ≤ t → total b y c t = total b y c 0 := by
  intro t ht
  obtain ⟨g,j,h₁,h₂,h₃⟩ := h t ht
  unfold total
  linarith

/-- Every positive charge admits a positive homogeneous compatible equilibrium.
Parameterizing by Y avoids fractional exponents. -/
theorem positive_target {H : ℝ} (hH : 0 < H) :
    ∃ q : Fin 3 → ℝ, (∀ i, 0 < q i) ∧ q 0 + q 1 / 2 + 4 * q 2 = H ∧
      ∀ ε x, reaction src dst (rates ε x) q = 0 := by
  let F := fun s : ℝ => s^2 + s/2 + 4*(s^2)^4
  have hf : Continuous F := by unfold F; fun_prop
  have hm : H ∈ Icc (F 0) (F (2*H)) := by
    unfold F
    constructor
    · simpa using hH.le
    · nlinarith [sq_nonneg (2*H),show 0 ≤ ((2*H)^2)^4 by positivity]
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 2*H)
    hf.continuousOn hm
  have hpos : 0 < s := hs.1.lt_of_ne (by rintro rfl; simp [F] at h; linarith)
  refine ⟨![s^2,s,(s^2)^4],?_,h,?_⟩
  · intro i
    fin_cases i <;> simp <;> positivity
  · intro ε x
    rw [network_reaction]
    ext i
    fin_cases i <;> simp

end
end SpatialMemory.R4
