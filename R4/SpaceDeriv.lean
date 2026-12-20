module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace SpatialMemory.R4
open Set
noncomputable section

def φ (t : ℝ) := t^5/(1+t^4)
def φx (t : ℝ) := t^4*(5+t^4)/(1+t^4)^2
def φxx (t : ℝ) := 4*t^3*(5-3*t^4)/(1+t^4)^3

def W (A s x : ℝ) := A * (1/s^3 + 2*A^2*(1/s^8*φ (s*x) - 1/s^7*x^2/2))
def Wx (A s x : ℝ) := 2*A^3/s^7*(φx (s*x) - x)
def Wxx (A s x : ℝ) := 2*A^3/s^7*(s*φxx (s*x) - 1)
def Ws (A s x : ℝ) := A * (-3/s^4 + 2*A^2/s^9 *
  (-8*φ (s*x) + s*x*φx (s*x) + 7*s*x^2/2))

theorem φ_deriv (t : ℝ) : HasDerivAt φ (φx t) t := by
  have h := hasDerivAt_id' t
  convert ((h.pow 5).div ((h.pow 4).const_add 1) (by dsimp; positivity)) using 1 <;> try rfl
  unfold φx
  dsimp
  field_simp
  ring

theorem φx_deriv (t : ℝ) : HasDerivAt φx (φxx t) t := by
  have h := hasDerivAt_id' t
  convert (((h.pow 4).mul ((h.pow 4).const_add 5)).div
    (((h.pow 4).const_add 1).pow 2) (by dsimp; positivity)) using 1 <;> try rfl
  unfold φxx
  dsimp
  field_simp
  ring

theorem W_deriv_x (A s x : ℝ) (_hs : 1 ≤ s) : HasDerivAt (W A s) (Wx A s x) x := by
  have h := hasDerivAt_id' x
  have h1 := (φ_deriv (s*x)).comp x (h.const_mul s)
  convert (((h1.const_mul (1/s^8)).sub (((h.pow 2).const_mul (1/s^7)).div_const 2)).const_mul
    (2*A^2) |>.const_add (1/s^3) |>.const_mul A) using 1 <;> try rfl
  have hp : 0 < s := by linarith
  unfold Wx
  field_simp
  ring

theorem W_deriv_xx (A s x : ℝ) (_hs : 1 ≤ s) : HasDerivAt (Wx A s) (Wxx A s x) x := by
  have h := hasDerivAt_id' x
  have h1 := (φx_deriv (s*x)).comp x (h.const_mul s)
  convert ((h1.sub h).const_mul (2*A^3/s^7)) using 1 <;> try rfl
  unfold Wxx
  ring

theorem W_deriv_s (A s x : ℝ) (hs : 1 ≤ s) :
    HasDerivAt (fun r => W A r x) (Ws A s x) s := by
  have hp : 0 < s := by linarith
  have h := hasDerivAt_id' s
  have hi (n : ℕ) := (hasDerivAt_const s (1 : ℝ)).div (h.pow n) (by dsimp; positivity)
  have h1 := (φ_deriv (s*x)).comp s (h.mul_const x)
  convert (((hi 3).add ((((hi 8).mul h1).sub (((hi 7).mul_const (x^2)).div_const 2)).const_mul
    (2*A^2))).const_mul A) using 1 <;> try rfl
  unfold Ws
  dsimp
  field_simp
  ring

end
end SpatialMemory.R4
