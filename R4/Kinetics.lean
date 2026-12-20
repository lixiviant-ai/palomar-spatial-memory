module

public import R4.ModelNetwork
public import R4.Defs

@[expose] public section
namespace SpatialMemory.R4

open MeasureTheory Set
noncomputable section

def clip (v : ℝ) := max 0 (min 1 v)

def FB (A x b y c : ℝ) :=
  -1000*clip c*(clip b-clip y^2)+4*(A^2*x^4)*(clip c-clip b^4)

def FY (_A _x b y c : ℝ) := 2*1000*clip c*(clip b-clip y^2)

def FC (A x b _y c : ℝ) := -(A^2*x^4)*(clip c-clip b^4)

theorem clip_mem (v : ℝ) : clip v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_id {v : ℝ} (h : v ∈ Icc (0:ℝ) 1) : clip v = v := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem clip_low {v : ℝ} (h : v ≤ 0) : clip v = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clip_high {v : ℝ} (h : 1 ≤ v) : clip v = 1 := by
  rw [clip,min_eq_left h,max_eq_right zero_le_one]

theorem physical_rates (A x : ℝ) {b y c : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    Selection.reaction src dst (rates (A^2) x) ![b,y,c] =
      ![FB A x b y c,FY A x b y c,FC A x b y c] := by
  rw [network_reaction,FB,FY,FC,clip_id hb,clip_id hy,clip_id hc]

theorem FB_low (A x b y c : ℝ) (h : b ≤ 0) : 0 ≤ FB A x b y c := by
  have hc := (clip_mem c).1
  rw [FB,clip_low h]
  ring_nf
  positivity

theorem FB_high (A x b y c : ℝ) (h : 1 ≤ b) : FB A x b y c ≤ 0 := by
  have hy := pow_le_one₀ (clip_mem y).1 (clip_mem y).2 (n := 2)
  rw [FB,clip_high h,one_pow]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (clip_mem c).1) (sub_nonneg.mpr hy))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (clip_mem c).2))

theorem rate_small {A x : ℝ} (ha : 0 < A) (ha' : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    A^2*x^4 ≤ 1 :=
  (mul_le_of_le_one_right (sq_nonneg A) (pow_le_one₀ hx.1 hx.2)).trans
    (pow_le_one₀ ha.le ha')

theorem FB_floor {A x b y c : ℝ} (ha : 0 < A) (ha' : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b) : -20000*b ≤ FB A x b y c := by
  have h₁ : clip b ≤ b := max_le hb (min_le_right _ _)
  have h₂ : clip c * clip b ≤ b :=
    (mul_le_of_le_one_left (clip_mem b).1 (clip_mem c).2).trans h₁
  have h₃ : A^2*x^4*clip b^4 ≤ b :=
    (mul_le_of_le_one_left (by positivity) (rate_small ha ha' hx)).trans
      ((pow_le_of_le_one (clip_mem b).1 (clip_mem b).2 (by decide : (4:ℕ) ≠ 0)).trans h₁)
  have hc := (clip_mem c).1
  unfold FB
  linarith only [hb,h₂,h₃,show 0 ≤ clip c * clip y^2 by positivity,
    show 0 ≤ A^2*x^4*clip c by positivity]

end
end SpatialMemory.R4
