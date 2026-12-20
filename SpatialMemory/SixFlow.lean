module

public import SpatialMemory.SixBounds
public import SpatialMemory.SixTarget
public import SpatialMemory.ResidentClock
public import SpatialMemory.Return

@[expose] public section

namespace SpatialMemory.Strength.Six
open MeasureTheory Set Filter Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]

structure Fields (Ω : Type) where
  b : ℝ → Ω → ℝ
  c : ℝ → Ω → ℝ
  e : ℝ → Ω → ℝ
  y : ℝ → Ω → ℝ
  z : ℝ → Ω → ℝ

def Fields.forcing (u : Fields Ω) (a : Ω → ℝ) (m n k : ℕ) (A K L θ t : ℝ) (x : Ω) :=
  source m n k A K L θ (a x) (u.b t x) (u.c t x) (u.e t x) (u.y t x) (u.z t x)

def Fields.bounded (u : Fields Ω) (life : Set ℝ) :=
  ∃ U : ℝ, ∀ t ∈ life, ∀ x, u.b t x ≤ U ∧ u.c t x ≤ U ∧ u.e t x ≤ U ∧
    u.y t x ≤ U ∧ u.z t x ≤ U

/-- Scaled classical solution on its maximal interval. Time starts at 1.
The only PDE consequences used for the diffusing field are the mass
identity, mean-free heat estimate, regularity and continuation. -/
structure Flow (μ : Measure Ω) (a : Ω → ℝ) (m n k : ℕ) (A K L θ H : ℝ)
    extends Fields Ω where
  life : Set ℝ
  start : 1 ∈ life
  lower : life ⊆ Ici 1
  down : ∀ {T}, T ∈ life → Icc 1 T ⊆ life
  init : ∀ x, b 1 x = 1 ∧ c 1 x = 1 ∧ e 1 x = 1 ∧ y 1 x = 1 ∧ z 1 x = 1
  pos : ∀ t ∈ life, ∀ x, 0 < b t x ∧ 0 < c t x ∧ 0 < e t x ∧ 0 < y t x ∧ 0 < z t x
  cont : ∀ x, ContinuousOn (fun t => b t x) life ∧ ContinuousOn (fun t => c t x) life ∧
    ContinuousOn (fun t => e t x) life ∧ ContinuousOn (fun t => y t x) life ∧
    ContinuousOn (fun t => z t x) life
  space : ∀ t ∈ life, Continuous (b t)
  mean : ContinuousOn (fun t => ∫ x, b t x ∂μ) life
  extrema : ContinuousOn (fun t => ⨆ x, b t x) life ∧
    ContinuousOn (fun t => ⨆ x, |z t x-1|) life ∧
    ∀ t ∈ life, (∃ x, (⨆ w, b t w) = b t x) ∧ (∃ x, (⨆ w, |z t w-1|) = |z t x-1|) ∧
      BddAbove (range (b t)) ∧ BddAbove (range fun x => |z t x-1|)
  mass : ∀ t ∈ life, 1 < t → Integrable (toFields.forcing a m n k A K L θ t) μ ∧
    Integrable (c t) μ ∧ HasDerivAt (fun s => ∫ x, b s x ∂μ)
      (∫ x, toFields.forcing a m n k A K L θ t x ∂μ) t
  heat : ∀ T ∈ life, 2 ≤ T → HeatEstimate μ H b (toFields.forcing a m n k A K L θ) T
  de : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => e s x)
    (-e t x*(e t x+a x)+A^(n-4)*b t x^n) t
  dc : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => c s x)
    (-(θ*e t x+(e t x+a x)^k)*(c t x-A^(n-2)*b t x^n)) t
  dy : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => y s x)
    (2*K*c t x*(b t x-A*y t x^2)-L*e t x*(y t x*z t x-A^(m-1)*b t x^m)) t
  dz : ∀ t ∈ life, 1 < t → ∀ x, HasDerivAt (fun s => z s x)
    (-A*L*e t x*(y t x*z t x-A^(m-1)*b t x^m)) t
  extend : toFields.bounded life → life = Ici 1

def Clock (k : ℕ) (θ d D : ℝ) := ∀ (T a : ℝ) (e c f g : ℝ → ℝ),
    1 ≤ T → a ∈ Icc 0 1 → ContinuousOn e (Icc 1 T) → ContinuousOn c (Icc 1 T) →
    (∀ t ∈ Icc 1 T, 0 < e t) → (∀ t ∈ Icc 1 T, 0 < c t) → e 1 = 1 → c 1 = 1 →
    (∀ t ∈ Ioo 1 T, HasDerivAt e (-e t*(e t+a)+f t) t) →
    (∀ t ∈ Ioo 1 T, HasDerivAt c (-(θ*e t+(e t+a)^k)*(c t-g t)) t) →
    (∀ t ∈ Ioo 1 T, f t ∈ Icc 0 (1/t^(3*(k:ℝ)/4+4))) →
    (∀ t ∈ Ioo 1 T, g t ∈ Icc 0 (1/t^(3*(k:ℝ)/4+4))) →
    e T ≤ 2/T ∧ a*e T ≤ 2/T^2 ∧ (a*T ≤ 1 → 1/(Real.exp 1*T) ≤ e T) ∧
    (a*T ≤ 1 → c T ≤ D/T^(3*(k:ℝ)/4)) ∧
    (1 ≤ a*T → c T ≤ D*a^(3*(k:ℝ)/4)/(1+a^k*T)^2) ∧
    c T ≤ D/T^((3:ℝ)/4) ∧ a^k*c T ≤ D/T^((7:ℝ)/4) ∧
    (1/T^(1/(k:ℝ)) ≤ a → a^k*T ≤ (2:ℝ)^k → d/T^(θ/(k:ℝ)) ≤ c T)

structure Setup (a : Ω → ℝ) (m n k : ℕ) (A K L θ M d D : ℝ) : Prop where
  ha : ∀ x, a x ∈ Icc 0 1
  hk : 2 ≤ k
  hm : 2 ≤ m
  hn : k+6 ≤ n
  hkm : 2*k ≤ 3*m
  hθ : 0 ≤ θ
  hK : 0 < K
  hL : 0 < L
  hα : (k:ℝ)/2 < L/(2*Real.exp 1)
  hM : 1 ≤ M
  hD : 2 ≤ D
  hA : A ∈ Ioc 0 1
  hs : A*(2*M) ≤ 1
  hs' : A*(2*M)^max m n ≤ 1
  clock : Clock k θ d D

variable {μ : Measure Ω} {a : Ω → ℝ} {m n k : ℕ} {A K L θ H M d D T : ℝ}

def Prefix (u : Fields Ω) (M T : ℝ) :=
  ∀ t ∈ Icc 1 T, ∀ x, u.b t x ≤ 2*M/t^((3:ℝ)/4) ∧ |u.z t x-1| ≤ 1/2

structure Point (u : Fields Ω) (a : Ω → ℝ) (k : ℕ) (θ M d D J T : ℝ) (x : Ω) : Prop where
  b : u.b T x ∈ Icc 0 (2*M/T^((3:ℝ)/4))
  e : u.e T x ∈ Icc 0 (2/T)
  c : u.c T x ∈ Icc 0 (D/T^((3:ℝ)/4))
  y : u.y T x ∈ Icc 0 (J*M*(1/T^((k:ℝ)/2)+a x^((k:ℝ)/2)))
  z : u.z T x ∈ Icc 0 2
  ae : a x*u.e T x ≤ 8/T^2
  ac : a x^k*u.c T x ≤ D/T^((7:ℝ)/4)
  ey : u.e T x*u.y T x ≤ 10*J*M/T^2
  floor : x ∈ band a k T → d/T^(θ/(k:ℝ)) ≤ u.c T x

omit [MeasurableSpace Ω] [TopologicalSpace Ω] in
lemma Setup.j (s : Setup a m n k A K L θ M d D) : 0 ≤ returnJ k D K L :=
  zero_le_one.trans (returnJ_ge_one ((by norm_num : (1:ℝ) ≤ 2).trans s.hD) s.hK s.hL s.hα)

theorem prefixPoint (s : Setup a m n k A K L θ M d D)
    (u : Flow μ a m n k A K L θ H) (hT : T ∈ u.life) (p : Prefix u.toFields M T)
    (x : Ω) : Point u.toFields a k θ M d D (returnJ k D K L) T x ∧
      |u.z T x-1| ≤ A*M*L*(20*returnJ k D K L+4) := by
  have ht : 1 ≤ T := u.lower hT
  have hh : T ∈ Icc 1 T := ⟨ht,le_rfl⟩
  have po := u.pos T hT x
  obtain ⟨_,ic,ie,iy,iz⟩ := u.init x
  obtain ⟨_,cc,ce,cy,cz⟩ := u.cont x
  have reg (t : ℝ) (ht' : t ∈ Icc 1 T) (r : ℕ) (hr : 1 ≤ r) :=
    regeneration (k := k) (r := r) ht'.1
      ⟨(u.pos t (u.down hT ht') x).1.le,(p t ht' x).1⟩ s.hM
      ⟨s.hA.1.le,s.hA.2⟩ s.hs' s.hn hr
  have clock (t : ℝ) (ht' : t ∈ Icc 1 T) :=
    s.clock t (a x) (fun r => u.e r x) (fun r => u.c r x)
      (fun r => A^(n-4)*u.b r x^n) (fun r => A^(n-2)*u.b r x^n)
      ht'.1 (s.ha x) (ce.mono (u.down (u.down hT ht'))) (cc.mono (u.down (u.down hT ht')))
      (fun r hr => (u.pos r (u.down (u.down hT ht') hr) x).2.2.1)
      (fun r hr => (u.pos r (u.down (u.down hT ht') hr) x).2.1) ie ic
      (fun r hr => u.de r (u.down (u.down hT ht') (Ioo_subset_Icc_self hr)) hr.1 x)
      (fun r hr => u.dc r (u.down (u.down hT ht') (Ioo_subset_Icc_self hr)) hr.1 x)
      (fun r hr => reg r ⟨hr.1.le,hr.2.le.trans ht'.2⟩ _ (by have := s.hn; omega))
      (fun r hr => reg r ⟨hr.1.le,hr.2.le.trans ht'.2⟩ _ (by have := s.hn; omega))
  have ae (t : ℝ) (ht' : t ∈ Icc 1 T) : a x*u.e t x ≤ 8/t^2 :=
    (clock t ht').2.1.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t))
  have z (t : ℝ) (ht' : t ∈ Icc 1 T) : u.z t x ∈ Icc (1/2:ℝ) 2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (p t ht' x).2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨Y,EY,Z⟩ := returnBound (b := fun r => u.b r x) (c := fun r => u.c r x)
    (e := fun r => u.e r x) (y := fun r => u.y r x) (z := fun r => u.z r x)
    s.hk s.hm s.hkm ((by norm_num : (1:ℝ) ≤ 2).trans s.hD) s.hK s.hL s.hα
    s.hA.1 s.hM s.hs (s.ha x) ht (cy.mono (u.down hT)) (cz.mono (u.down hT)) iy iz
    (fun r hr => by
      obtain ⟨b0,c0,e0,y0,_⟩ := u.pos r (u.down hT hr) x
      obtain ⟨e1,_,e2,c1,c2,_⟩ := clock r hr
      exact ⟨b0.le,(p r hr x).1,y0.le,z r hr,e0.le,e1,ae r hr,e2,c0.le,c1,c2⟩)
    (fun r hr => u.dy r (u.down hT (Ioo_subset_Icc_self hr)) hr.1 x)
    (fun r hr => u.dz r (u.down hT (Ioo_subset_Icc_self hr)) hr.1 x)
  obtain ⟨e1,_,_,_,_,c1,c2,floor⟩ := clock T hh
  exact ⟨⟨⟨po.1.le,(p T hh x).1⟩,⟨po.2.2.1.le,e1⟩,⟨po.2.1.le,c1⟩,
    ⟨po.2.2.2.1.le,Y⟩,⟨po.2.2.2.2.le,(z T hh).2⟩,ae T hh,c2,EY,
    fun hx => floor hx.1 (bandPower (by have := s.hk; omega) (zero_lt_one.trans_le ht) hx)⟩,Z⟩

private lemma closedPair {s : Set ℝ} (hs : IsClosed s) {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsClosed {x ∈ s | f x ≤ g x} := by
  have h := hs.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hf)
      (continuousOn_iff_continuous_domRestrict.mp hg))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,hfg⟩
    exact ⟨⟨x,hx⟩,hfg,rfl⟩
  · rintro ⟨⟨x,hx⟩,hfg,rfl⟩
    exact ⟨hx,hfg⟩


lemma Flow.contactClosed (u : Flow μ a m n k A K L θ H)
    (hT : T ∈ u.life) {t₀ : ℝ} (ht : 1 ≤ t₀) (M : ℝ) :
    IsClosed {t ∈ Icc t₀ T |
      M/t^((3:ℝ)/4) ≤ (∫ x, u.b t x ∂μ) ∨ ∃ x, 2*(M/t^((3:ℝ)/4)) ≤ u.b t x ∨
        1/2 ≤ |u.z t x-1|} := by
  have sub : Icc t₀ T ⊆ u.life := (Icc_subset_Icc_left ht).trans (u.down hT)
  have cp : ContinuousOn (fun t : ℝ => M/t^((3:ℝ)/4)) (Icc t₀ T) := by
    apply continuousOn_const.div (by fun_prop)
    intro t h
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le (ht.trans h.1)) _).ne'
  have a1 := closedPair isClosed_Icc cp (u.mean.mono sub)
  have a2 := closedPair isClosed_Icc (continuousOn_const.mul cp :
    ContinuousOn (fun t => 2*(M/t^((3:ℝ)/4))) (Icc t₀ T)) (u.extrema.1.mono sub)
  have a3 := closedPair isClosed_Icc
    (continuousOn_const : ContinuousOn (fun _ => (1:ℝ)/2) (Icc t₀ T)) (u.extrema.2.1.mono sub)
  convert (a1.union (a2.union a3)) using 1
  symm
  ext t
  simp only [mem_union,mem_ofPred_eq]
  by_cases h : t ∈ Icc t₀ T
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩,bx,by'⟩ := u.extrema.2.2 t (sub h)
    simp only [h,true_and]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro (h1|h1)
      · exact ⟨x,Or.inl (h1.trans_eq hx)⟩
      · exact ⟨y,Or.inr (h1.trans_eq hy)⟩
    · rintro ⟨w,hw|hw⟩
      · exact Or.inl (hw.trans (le_ciSup bx w))
      · exact Or.inr (hw.trans (le_ciSup by' w))
  · simp [h]

def reserve (k : ℕ) (θ D : ℝ) := D+regenCost k θ D

def Late (μ : Measure Ω) (a : Ω → ℝ) (m n k : ℕ) (θ H K L D ρ t₀ : ℝ) :=
  let J := returnJ k D K L
  2 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    MeasurableSet (band a k t) ∧ ρ/t^(1-θ/(k:ℝ)) ≤ μ.real (band a k t) ∧
    H*(2+4*sourceCost k m n θ D J K L) ≤ t^((1:ℝ)/4)/2 ∧
    2*m*L*(10*J)/t^((1:ℝ)/4) ≤ 1/2

def Small (_m n k : ℕ) (A θ K L D M : ℝ) :=
  let J := returnJ k D K L
  let R := reserve k θ D
  A*M*L*(20*J+4) ≤ 1/4 ∧ K*A*(4*(J*M)^2*R)+n*A*R ≤ M/2

theorem closePrefix [IsProbabilityMeasure μ] (s : Setup a m n k A K L θ M d D)
    (u : Flow μ a m n k A K L θ H) (hT : T ∈ u.life)
    {ρ t₀ : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (big : 4 ≤ K*(ρ*d))
    (late : Late μ a m n k θ H K L D ρ t₀) (small : Small m n k A θ K L D M)
    (early : ∀ t ∈ Icc 1 t₀, (∫ x, u.b t x ∂μ) < M/t^((3:ℝ)/4) ∧
      ∀ x, u.b t x < 2*(M/t^((3:ℝ)/4)) ∧ |u.z t x-1| < 1/2) :
    Prefix u.toFields M T := by
  let J := returnJ k D K L
  let R := reserve k θ D
  have t0 : 1 ≤ t₀ := le_trans (by norm_num : (1:ℝ) ≤ 2) late.1
  have D0 : 0 ≤ D := le_trans (by norm_num : (0:ℝ) ≤ 2) s.hD
  have θ0 := s.hθ
  have K0 := s.hK.le
  have L0 := s.hL.le
  have J0 : 0 ≤ J := s.j
  have M0 := zero_lt_one.trans_le s.hM
  have D' : D ≤ R := le_add_of_nonneg_right (by unfold regenCost; positivity)
  have R' : regenCost k θ D ≤ R := le_add_of_nonneg_left D0
  have W0 : 0 ≤ sourceCost k m n θ D J K L := by
    unfold sourceCost uptakeCost returnCost feedbackCost regenCost
    positivity
  intro S hS x
  have hs := u.down hT hS
  rw [mul_div_assoc]
  rcases le_total S t₀ with h|h
  · exact ⟨(early S ⟨hS.1,h⟩).2 x |>.1.le,(early S ⟨hS.1,h⟩).2 x |>.2.le⟩
  have sub : Icc t₀ S ⊆ u.life := (Icc_subset_Icc_left t0).trans (u.down hs)
  suffices goal : (∫ w, u.b S w ∂μ) < M/S^((3:ℝ)/4) ∧
      ∀ w, u.b S w < 2*(M/S^((3:ℝ)/4)) ∧ |u.z S w-1| < 1/2 from
    ⟨(goal.2 x).1.le,(goal.2 x).2.le⟩
  refine scaledContact μ u.b u.c u.z u.e u.y (u.toFields.forcing a m n k A K L θ)
    a m n k A L θ R (J*M) (10*J*M) d ρ (θ/k) (band a k) M K (ρ*d) t₀ S
    s.hA.1.le L0 θ0 (by exact_mod_cast s.hk) hd (by positivity) rfl M0 s.hK big t0 h
    (u.contactClosed hs t0 M) (early t₀ ⟨t0,le_rfl⟩)
    ⟨u.mean.mono sub,fun w => ⟨(u.cont w).1.mono sub,(u.cont w).2.2.2.2.mono sub⟩⟩
    (fun t ht => u.mass t (sub ⟨ht.1.le,ht.2⟩) (t0.trans_lt ht.1)) ?_
  intro t ht hb
  have tl := sub (show t ∈ Icc t₀ S from ⟨ht.1.le,ht.2⟩)
  have t2 := late.1.trans ht.1.le
  have t1 := t0.trans ht.1.le
  have tp := zero_lt_one.trans_le t1
  have p : Prefix u.toFields M t := by
    intro r hr w
    rw [mul_div_assoc]
    rcases le_total r t₀ with h'|h'
    · obtain ⟨b,z⟩ := (early r ⟨hr.1,h'⟩).2 w
      exact ⟨b.le,z.le⟩
    exact (hb r ⟨h',hr.2⟩).2 w
  obtain ⟨meas,vol,hw,hj⟩ := late.2 t ht.1.le
  refine ⟨meas,vol,fun w hw' => (prefixPoint s u tl p w).1.floor hw',?_,?_⟩
  · have h1 : 2*m*L*(10*J*M)/t^((1:ℝ)/4) ≤ M/2 := by
      rw [show 2*m*L*(10*J*M)/t^((1:ℝ)/4) = 2*m*L*(10*J)/t^((1:ℝ)/4)*M by ring]
      exact (mul_le_mul_of_nonneg_right hj M0.le).trans_eq (by ring)
    linarith only [h1,small.2]
  intro w
  obtain ⟨q,z⟩ := prefixPoint s u tl p w
  have ea := (s.ha w).1
  refine ⟨ea,q.b.1,q.c.1,q.e.1,q.y.1,z.trans small.1,?_,rfl,q.y.2,
    q.c.2.trans ((div_le_self D0 (Real.one_le_rpow t1 (by norm_num))).trans D'),?_,?_,?_⟩
  · refine heatWindow hH M0.le W0 t2 hw (u.heat t tl t2)
      (fun v => ⟨(u.pos _ (u.down tl ⟨by linarith,by linarith⟩) v).1.le,
        (p _ ⟨by linarith,by linarith⟩ v).1⟩) ?_ w
    intro r hr v
    have g := (prefixPoint s u (u.down tl hr)
      (fun l hl => p l ⟨hl.1,hl.2.trans hr.2⟩) v).1
    exact sourceBound s.hk s.hm s.hn hr.1 (s.ha v) s.hA s.hs s.hs' K0 L0 θ0 D0 J0 s.hM
      g.b g.e g.y g.z g.c g.ey g.ae g.ac
  · rw [Real.rpow_natCast,mul_comm]
    exact q.ac.trans (div_le_div_of_nonneg_right D' (by positivity))
  · rw [Real.rpow_two]
    exact q.ey
  exact (regenLoss s.hk ea t1 θ0 D0 q.e q.ae q.c q.ac).trans
    (div_le_div_of_nonneg_right R' (by positivity))

theorem continueBounded (s : Setup a m n k A K L θ M d D)
    (u : Flow μ a m n k A K L θ H)
    (p : ∀ T ∈ u.life, Prefix u.toFields M T) :
    u.life = Ici 1 ∧ u.toFields.bounded u.life := by
  have m0 := zero_lt_one.trans_le s.hM
  have d0 : 0 ≤ D := by linarith [s.hD]
  have j0 := s.j
  suffices h : u.toFields.bounded u.life from ⟨u.extend h,h⟩
  refine ⟨2*M+D+2+returnJ k D K L*M*2,?_⟩
  intro t ht x
  have h1 : 1 ≤ t := u.lower ht
  have g := (prefixPoint s u ht (p t ht) x).1
  have hp := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 3/4)
  have hb := g.b.2.trans (div_le_self (by positivity) hp)
  have hc := g.c.2.trans (div_le_self d0 hp)
  have he := g.e.2.trans (div_le_self (by norm_num) h1)
  have ha : a x^((k:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one (s.ha x).1 (s.ha x).2 (by positivity)
  have ht' := div_le_self (by norm_num : (0:ℝ) ≤ 1)
    (Real.one_le_rpow h1 (by positivity : (0:ℝ) ≤ k/2))
  have y0 : 0 ≤ returnJ k D K L*M := by positivity
  have hy := g.y.2.trans (mul_le_mul_of_nonneg_left
    (show 1/t^((k:ℝ)/2)+a x^((k:ℝ)/2) ≤ 2 by linarith only [ha,ht']) y0)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith [g.z.2]⟩

omit [TopologicalSpace Ω] in
theorem chooseLate {ρ : ℝ} (ha : Measurable a) (hk : 0 < k)
    (law : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h})
    (m n : ℕ) (H K L D : ℝ) : ∃ t₀, Late μ a m n k θ H K L D ρ t₀ := by
  have lim := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  let J := returnJ k D K L
  have ev := (lateBands μ ha hk law).and
    ((lim.eventually (eventually_ge_atTop (2*(H*(2+4*sourceCost k m n θ D J K L))))).and
    ((lim.eventually (eventually_ge_atTop (2*(2*m*L*(10*J))))).and
      (eventually_ge_atTop (2:ℝ))))
  obtain ⟨t₀,he⟩ := eventually_atTop.1 ev
  refine ⟨t₀,(he t₀ le_rfl).2.2.2,?_⟩
  intro t ht
  obtain ⟨⟨hm,hv⟩,h1,h2,h3⟩ := he t ht
  have tp : 0 < t := by linarith
  refine ⟨hm,hv,by linarith only [h1],?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [h2]

theorem chooseSmall (m n k : ℕ) (θ K L D : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ A : ℝ in 𝓝[>] 0, A ∈ Ioc (0:ℝ) 1 ∧ A*(2*M) ≤ 1 ∧ A*(2*M)^max m n ≤ 1 ∧
      Small m n k A θ K L D M := by
  let J := returnJ k D K L
  let R := reserve k θ D
  have tiny (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ A : ℝ in 𝓝[>] 0, f A ≤ r :=
    ((hf.continuousWithinAt : ContinuousWithinAt f (Ioi 0) 0).eventually
      (ge_mem_nhds (by rwa [hf0])) : ∀ᶠ A : ℝ in 𝓝[>] 0, f A ≤ r)
  filter_upwards [self_mem_nhdsWithin,
    tiny id continuous_id rfl 1 zero_lt_one,
    tiny (fun A => A*(2*M)) (by fun_prop) (by ring) 1 zero_lt_one,
    tiny (fun A => A*(2*M)^max m n) (by fun_prop) (by ring) 1 zero_lt_one,
    tiny (fun A => A*M*L*(20*J+4)) (by fun_prop) (by ring) (1/4) (by norm_num),
    tiny (fun A => K*A*(4*(J*M)^2*R)+n*A*R) (by fun_prop) (by ring) (M/2) (by linarith)]
      with A h0 h1 h2 h3 h4 h5
  exact ⟨⟨h0,h1⟩,h2,h3,h4,h5⟩


/-- The predicate P selects the actual solution of the mobile equation.
The zero-amplitude system is linear in b,y after solving for e,c,z.
Only fixed-interval continuous dependence in b,z is needed. -/
def LocalTheory (μ : Measure Ω) (a : Ω → ℝ) (m n k : ℕ) (K L θ H : ℝ)
    (P : ℝ → Fields Ω → Prop) :=
  ∀ t₀ : ℝ, 1 ≤ t₀ → ∃ v : Flow μ a m n k 0 K L θ H, t₀ ∈ v.life ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℝ in 𝓝[>] 0,
      ∃ u : Flow μ a m n k A K L θ H, P A u.toFields ∧ t₀ ∈ u.life ∧
        ∀ t ∈ Icc 1 t₀, ∀ x, |u.b t x-v.b t x| ≤ ε ∧ |u.z t x-v.z t x| ≤ ε

theorem earlyControl {P : ℝ → Fields Ω → Prop}
    (theory : LocalTheory μ a m n k K L θ H P) (t₀ : ℝ) (ht : 1 ≤ t₀) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ A : ℝ in 𝓝[>] 0,
      ∃ u : Flow μ a m n k A K L θ H, P A u.toFields ∧ t₀ ∈ u.life ∧
        ∀ t ∈ Icc 1 t₀, ∀ x, u.b t x ≤ U ∧ |u.z t x-1| ≤ 1/4 := by
  obtain ⟨v,hv,hclose⟩ := theory t₀ ht
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (v.extrema.1.mono (v.down hv))
  refine ⟨max 1 ((⨆ x, v.b r x)+1),le_max_left _ _,?_⟩
  filter_upwards [hclose (1/4) (by norm_num)] with A h
  obtain ⟨u,sol,life,close⟩ := h
  refine ⟨u,sol,life,?_⟩
  intro t h' x
  have tl := v.down hv h'
  have z1 : v.z t x = 1 := by
    have init := (v.init x).2.2.2.2
    rcases h'.1.eq_or_lt with he|he
    · rw [← he]; exact init
    obtain ⟨w,_,slope⟩ := exists_hasDerivAt_eq_slope (fun s => v.z s x) (fun _ => 0) he
      ((v.cont x).2.2.2.2.mono (v.down tl)) (fun s hs => by
        simpa using v.dz s (v.down tl (Ioo_subset_Icc_self hs)) hs.1 x)
    have eq := (eq_div_iff (sub_pos.mpr he).ne').mp slope
    change (0:ℝ)*(t-1) = v.z t x-v.z 1 x at eq
    linarith only [eq,init]
  obtain ⟨b,z⟩ := close t h' x
  rw [z1] at z
  have bound : v.b t x ≤ ⨆ y, v.b r y :=
    (le_ciSup (v.extrema.2.2 t tl).2.2.1 x).trans (hr h')
  exact ⟨le_trans (by linarith only [bound,(abs_le.mp b).2]) (le_max_right _ _),z⟩

variable [CompactSpace Ω] [BorelSpace Ω]

theorem prepare [IsProbabilityMeasure μ]
    (ha : Continuous a) (ha' : ∀ x, a x ∈ Icc 0 1)
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hn : k+6 ≤ n) (hkm : 2*k ≤ 3*m)
    (hθ : 3*(k:ℝ)/4 ≤ θ) (hL : 0 < L) (hα : (k:ℝ)/2 < L/(2*Real.exp 1))
    {ρ : ℝ} (hρ : 0 < ρ)
    (law : ∀ᶠ h : ℝ in 𝓝[>] 0, ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h})
    (hH : 0 ≤ H) :
    ∀ᶠ K : ℝ in atTop, ∀ P : ℝ → Fields Ω → Prop, LocalTheory μ a m n k K L θ H P →
      ∀ᶠ A : ℝ in 𝓝[>] 0, ∃ (u : Flow μ a m n k A K L θ H) (M d D : ℝ),
        P A u.toFields ∧ Setup a m n k A K L θ M d D ∧ u.life = Ici 1 ∧ u.toFields.bounded u.life ∧
        ∀ T ∈ u.life, Prefix u.toFields M T := by
  obtain ⟨d,D,hd,hD,clock⟩ := residentBounds k θ hk hθ
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4/(ρ*d))] with K hK hbig
  intro P localCtrl
  obtain ⟨t₀,late⟩ := chooseLate ha.measurable (by omega) law m n H K L D
  have ht : 1 ≤ t₀ := le_trans (by norm_num : (1:ℝ) ≤ 2) late.1
  obtain ⟨U,hU,control⟩ := earlyControl localCtrl t₀ ht
  let M := 1+U*t₀^((3:ℝ)/4)
  have posU := zero_lt_one.trans_le hU
  have pt := zero_lt_one.trans_le ht
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  filter_upwards [control,chooseSmall m n k θ K L D hM] with A hu hsmall
  obtain ⟨u,sol,life,upper⟩ := hu
  obtain ⟨haA,hs,hs',tiny⟩ := hsmall
  have s : Setup a m n k A K L θ M d D :=
    ⟨ha',hk,hm,hn,hkm,le_trans (by positivity) hθ,hK,hL,hα,hM,hD,haA,hs,hs',clock⟩
  have early : ∀ t ∈ Icc 1 t₀, (∫ x, u.b t x ∂μ) < M/t^((3:ℝ)/4) ∧
      ∀ x, u.b t x < 2*(M/t^((3:ℝ)/4)) ∧ |u.z t x-1| < 1/2 := by
    intro t hh
    have tp := zero_lt_one.trans_le hh.1
    have low : U < M/t^((3:ℝ)/4) := by
      rw [lt_div_iff₀ (by positivity)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow tp.le hh.2 (by norm_num : (0:ℝ) ≤ 3/4)) posU.le)
        (lt_add_of_pos_left _ zero_lt_one)
    have hi : Integrable (u.b t) μ := (u.space t (u.down life hh)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have mean := integral_mono hi (integrable_const U) (fun x => (upper t hh x).1)
    rw [integral_const,probReal_univ,one_smul] at mean
    refine ⟨mean.trans_lt low,fun x => ?_⟩
    obtain ⟨b,z⟩ := upper t hh x
    exact ⟨by linarith,by linarith⟩
  have allT := fun T hT => closePrefix s u (T := T) hT hH hd.le
    ((div_le_iff₀ (by positivity : 0 < ρ*d)).mp hbig) late tiny early
  obtain ⟨gl,bd⟩ := continueBounded s u allT
  exact ⟨u,M,d,D,sol,s,gl,bd,allT⟩

end
end SpatialMemory.Strength.Six
