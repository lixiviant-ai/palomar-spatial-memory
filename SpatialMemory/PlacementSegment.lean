module

public import SpatialMemory.PlacementInverse
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
namespace SpatialMemory.Placement

open Real Set
noncomputable section

/-- A positive classical solution of u'' = q u over length l, specified by
its initial and final logarithmic derivatives. Each piece is independently
scaled. Full derivatives at endpoints use the continuation of that piece. -/
def Segment (q l a b : ℝ) : Prop :=
  0 ≤ l ∧ ∃ u v : ℝ → ℝ,
    v 0 / u 0 = a ∧ v l / u l = b ∧
    ∀ x ∈ Icc 0 l, 0 < u x ∧ HasDerivAt u (v x) x ∧ HasDerivAt v (q*u x) x

variable {l q a b q' a' b' p s : ℝ}

theorem Segment.compare (hf : Segment q l a b) (hg : Segment q' l a' b')
    (hq : q ≤ q') :
    (a ≤ a' → b ≤ b') ∧ (a < a' → b < b') ∧
    (a ≤ a' → q < q' → 0 < l → b < b') := by
  obtain ⟨hl,u,v,rfl,rfl,hu⟩ := hf
  obtain ⟨_,f,g,rfl,rfl,hf⟩ := hg
  let W := fun x => g x*u x-v x*f x
  let d := fun x => (q'-q)*u x*f x
  have hd (x : ℝ) (hx : x ∈ Icc 0 l) : HasDerivAt W (d x) x := by
    obtain ⟨_,hu1,hu2⟩ := hu x hx
    obtain ⟨_,hf1,hf2⟩ := hf x hx
    convert (hf2.mul hu1).sub (hu2.mul hf1) using 1
    unfold d; ring
  rw [div_le_div_iff₀ (hu 0 ⟨le_rfl,hl⟩).1 (hf 0 ⟨le_rfl,hl⟩).1,
      div_le_div_iff₀ (hu l ⟨hl,le_rfl⟩).1 (hf l ⟨hl,le_rfl⟩).1,
      div_lt_div_iff₀ (hu 0 ⟨le_rfl,hl⟩).1 (hf 0 ⟨le_rfl,hl⟩).1,
      div_lt_div_iff₀ (hu l ⟨hl,le_rfl⟩).1 (hf l ⟨hl,le_rfl⟩).1]
  rcases hl.eq_or_lt with rfl | hl
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope W d hl
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at he
  have huc := (hu c (Ioo_subset_Icc_self hc)).1
  have hfc := (hf c (Ioo_subset_Icc_self hc)).1
  unfold d W at he
  have he' := sub_nonneg.mpr hq
  have hnd : 0 ≤ (q'-q)*u c*f c*(l-0) := by positivity
  refine ⟨by intro; linarith,by intro; linarith,?_⟩
  intro _ hq' _
  have hd' := sub_pos.mpr hq'
  have hpd : 0 < (q'-q)*u c*f c*(l-0) := by positivity
  linarith

theorem Segment.unique (hf : Segment q l a b) (hg : Segment q l a b') : b = b' :=
  le_antisymm ((hf.compare hg le_rfl).1 le_rfl) ((hg.compare hf le_rfl).1 le_rfl)

theorem exp_segment (hl : 0 ≤ l) (p : ℝ) : Segment (p^2) l p p := by
  refine ⟨hl, fun x => exp (p*x),fun x => exp (p*x)*p,?_,?_,?_⟩
  · simp
  · exact mul_div_cancel_left₀ p (exp_pos _).ne'
  intro x _
  have he : HasDerivAt (fun t => exp (p*t)) (exp (p*x)*p) x := by
    simpa using ((hasDerivAt_id' x).const_mul p).exp
  exact ⟨exp_pos _,he,by convert he.mul_const p using 1; ring⟩

def rho (p x : ℝ) := p*tanh (p*x)

theorem patch_segment (hl : 0 ≤ l) (p x : ℝ) :
    Segment (p^2) l (rho p x) (rho p (x+l)) := by
  refine ⟨hl, fun t => cosh (p*(x+t)),fun t => sinh (p*(x+t))*p,?_,?_,?_⟩
  · simp [rho, tanh_eq_sinh_div_cosh]; ring
  · simp [rho, tanh_eq_sinh_div_cosh]; ring
  intro t _
  have hd : HasDerivAt (fun z => p*(x+z)) p t := by
    simpa using ((hasDerivAt_id' t).const_add x).const_mul p
  exact ⟨cosh_pos _,hd.cosh,by convert hd.sinh.mul_const p using 1; ring⟩

def angle (s a : ℝ) := arctan (a/s)

theorem gap_law (hs : 0 < s) (hg : Segment (-(s^2)) l a b) :
    angle s a - angle s b = s*l := by
  obtain ⟨hl,u,v,rfl,rfl,hu⟩ := hg
  rcases hl.eq_or_lt with rfl | hl
  · ring
  let f := fun x => angle s (v x/u x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 l) : HasDerivAt f (-s) x := by
    obtain ⟨hp,hu1,hu2⟩ := hu x hx
    convert ((hu2.div hu1 hp.ne').div_const s).arctan using 1
    · funext t; simp [f, angle]
    · simp only [Pi.div_apply]
      field_simp
      ring
  obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => -s) hl
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at he
  unfold f at he
  linarith

theorem angle_mono (hs : 0 < s) : StrictMono (angle s) := by
  intro x y h
  exact arctan_strictMono (div_lt_div_of_pos_right h hs)

theorem gap_segment (hs : 0 < s) (hl : 0 ≤ l)
    (he : angle s a - angle s b = s*l) : Segment (-(s^2)) l a b := by
  let g := fun t => angle s a-s*t
  have eg : g l = angle s b := by unfold g; linarith
  have ez : g 0 = angle s a := by unfold g; ring
  have e (x y : ℝ) (hx : g x = angle s y) :
      sin (g x)*s/cos (g x) = y := by
    rw [hx,show sin (angle s y)*s/cos (angle s y) =
      tan (angle s y)*s by rw [tan_eq_sin_div_cos];ring,angle,tan_arctan,div_mul_cancel₀ _ hs.ne']
  refine ⟨hl,fun t => cos (g t),fun t => sin (g t)*s,e _ _ ez,e _ _ eg,?_⟩
  intro t ht
  have hd : HasDerivAt g (-s) t := by
    simpa [g] using ((hasDerivAt_id' t).const_mul s).const_sub (angle s a)
  have hg : g t ∈ Ioo (-(π/2)) (π/2) := by
    have h1 : -(π/2) < angle s b := neg_pi_div_two_lt_arctan _
    have h2 : angle s a < π/2 := arctan_lt_pi_div_two _
    unfold g at eg ⊢
    constructor <;> nlinarith [ht.1,ht.2]
  exact ⟨cos_pos_of_mem_Ioo hg,by convert hd.cos using 1;ring,
    by convert hd.sin.mul_const s using 1;ring⟩

def coord (p a : ℝ) := artanh (a/p)/p

theorem rho_coord (hp : 0 < p) (ha : -p < a) (hb : a < p) :
    rho p (coord p a) = a := by
  have h : a/p ∈ Ioo (-1) 1 := ⟨(lt_div_iff₀ hp).mpr (by linarith),
    (div_lt_iff₀ hp).mpr (by linarith)⟩
  rw [rho,coord,mul_div_cancel₀ _ hp.ne',tanh_artanh h,mul_div_cancel₀ _ hp.ne']

theorem coord_rho (hp : 0 < p) (x : ℝ) : coord p (rho p x) = x := by
  rw [coord,rho,mul_div_cancel_left₀ _ hp.ne',artanh_tanh,mul_div_cancel_left₀ _ hp.ne']

theorem rho_strict (hp : 0 < p) : StrictMono (rho p) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (tanh_increases (mul_lt_mul_of_pos_left h hp)) hp

theorem angle_rho (s p x : ℝ) : angle s (rho p x) = phase p s x := by
  unfold angle rho phase
  congr 1
  ring

theorem patch_law (hp : 0 < p) (ha : -p < a) (hb : a < p)
    (hf : Segment (p^2) l a b) : coord p b - coord p a = l := by
  have he := patch_segment hf.1 p (coord p a)
  rw [rho_coord hp ha hb] at he
  rw [hf.unique he,coord_rho hp]
  ring

end
end SpatialMemory.Placement

