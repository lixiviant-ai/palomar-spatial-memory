module

public import R4.Kinetics

@[expose] public section
namespace SpatialMemory.R4
open Set
noncomputable section

variable {A x b y c b' y' c' L : ℝ}

theorem clip_lip (h : |b-b'| ≤ L) : |clip b - clip b'| ≤ L := by
  have h0 := (abs_nonneg _).trans h
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) h)

private theorem mul_lip {u v u' v' M : ℝ} (hu : |u| ≤ 1) (hv : |v'| ≤ 1)
    (h : |u-u'| ≤ L) (h' : |v-v'| ≤ M) : |u*v-u'*v'| ≤ L+M := by
  rw [show u*v-u'*v' = (u-u')*v'+u*(v-v') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans h
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h'

private theorem ab (v : ℝ) : |clip v| ≤ 1 := by
  rw [abs_of_nonneg (clip_mem v).1]
  exact (clip_mem v).2

private theorem sqab (v : ℝ) : |clip v ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (ab v)

private theorem sq_lip (h : |b-b'| ≤ L) : |clip b ^ 2 - clip b' ^ 2| ≤ L+L := by
  rw [sq,sq]
  exact mul_lip (ab b) (ab b') (clip_lip h) (clip_lip h)

private theorem g_lip (hb : |b-b'| ≤ L) (hy : |y-y'| ≤ L) (hc : |c-c'| ≤ L) :
    |clip c*(clip b-clip y^2)-clip c'*(clip b'-clip y'^2)| ≤ 5*L := by
  have h₁ := mul_lip (ab c) (ab b') (clip_lip hc) (clip_lip hb)
  have h₂ := mul_lip (ab c) (sqab y') (clip_lip hc) (sq_lip hy)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private theorem j_lip (ha : 0 < A) (ha' : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : |b-b'| ≤ L) (hc : |c-c'| ≤ L) :
    |A^2*x^4*((clip c-clip b^4)-(clip c'-clip b'^4))| ≤ 5*L := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ A^2*x^4 by positivity)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (rate_small ha ha' hx)).trans
  have h₁ := clip_lip hc
  have h₂ := mul_lip (sqab b) (sqab b') (sq_lip hb) (sq_lip hb)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem FB_lip (ha : 0 < A) (ha' : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : |b-b'| ≤ L) (hy : |y-y'| ≤ L) (hc : |c-c'| ≤ L) :
    |FB A x b y c - FB A x b' y' c'| ≤ 20000*L := by
  have h₁ := g_lip hb hy hc
  have h₂ := j_lip ha ha' hx hb hc
  unfold FB
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem FY_lip (_ha : 0 < A) (_ha' : A ≤ 1) (_hx : x ∈ Icc (0:ℝ) 1)
    (hb : |b-b'| ≤ L) (hy : |y-y'| ≤ L) (hc : |c-c'| ≤ L) :
    |FY A x b y c - FY A x b' y' c'| ≤ 20000*L := by
  have h₁ := g_lip hb hy hc
  unfold FY
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith

theorem FC_lip (ha : 0 < A) (ha' : A ≤ 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : |b-b'| ≤ L) (_hy : |y-y'| ≤ L) (hc : |c-c'| ≤ L) :
    |FC A x b y c - FC A x b' y' c'| ≤ 20000*L := by
  have h₂ := j_lip ha ha' hx hb hc
  unfold FC
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith

end
end SpatialMemory.R4
