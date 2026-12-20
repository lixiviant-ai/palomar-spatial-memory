module

public import SpatialMemory.SixFlow
public import SpatialMemory.ResidentLimits

@[expose] public section

namespace SpatialMemory.Strength.Six
open MeasureTheory Set Filter Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {m n k : ℕ} {A K L θ H M d D : ℝ}

def Decay (u : Fields Ω) (a : Ω → ℝ) (M D : ℝ) :=
  ∃ (Y Z : Ω → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ x, 0 ≤ Y x ∧ 1/2 ≤ Z x ∧ (0 < a x → 0 < Y x) ∧ (a x = 0 → Y x = 0)) ∧
    ∀ t : ℝ, 1 ≤ t → ∀ x, u.b t x ≤ 2*M/t^((3:ℝ)/4) ∧
      u.c t x ≤ D/t^((3:ℝ)/4) ∧ u.e t x ≤ 2/t ∧
      |u.y t x-Y x| ≤ C/t^((1:ℝ)/2) ∧ |u.z t x-Z x| ≤ C/t^((1:ℝ)/2)


omit [MeasurableSpace Ω] [TopologicalSpace Ω] in
lemma survivor {J t : ℝ} (s : Setup a m n k A K L θ M d D)
    {u : Fields Ω} {x : Ω} (ax : 0 < a x) (ht : 1 ≤ t) (hj : 0 ≤ J)
    (p : Point u a k θ M d D J t x) :
    -((2*K*A*(D/a x^k)*(J*M*2)+L*(8/a x)*2)/t^((3:ℝ)/2))*u.y t x ≤
      2*K*u.c t x*(u.b t x-A*u.y t x^2)-L*u.e t x*(u.y t x*u.z t x-A^(m-1)*u.b t x^m) := by
  have hK := s.hK
  have hL := s.hL
  have mp := zero_lt_one.trans_le s.hM
  have tp := zero_lt_one.trans_le ht
  have ap := s.hA.1
  have D0 : 0 ≤ D := by linarith [s.hD]
  have c0 := p.c.1
  have e0 := p.e.1
  have y0 := p.y.1
  have b0 := p.b.1
  have cy : u.y t x ≤ J*M*2 := by
    refine p.y.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := div_le_self zero_le_one (Real.one_le_rpow ht (by positivity : (0:ℝ) ≤ k/2))
    have h2 := Real.rpow_le_one ax.le (s.ha x).2 (by positivity : (0:ℝ) ≤ k/2)
    linarith only [h1,h2]
  have cc : u.c t x ≤ D/a x^k/t^((3:ℝ)/2) := by
    rw [div_right_comm,le_div_iff₀ (by positivity),mul_comm]
    exact p.ac.trans (monoDecay ht (by norm_num) D0)
  have ee : u.e t x ≤ 8/a x/t^((3:ℝ)/2) := by
    rw [div_right_comm,le_div_iff₀ ax,mul_comm]
    have h := monoDecay ht (by norm_num : (3:ℝ)/2 ≤ 2) (by norm_num : (0:ℝ) ≤ 8)
    rw [Real.rpow_two] at h
    exact p.ae.trans h
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul cc cy y0 (by positivity))
    (show 0 ≤ 2*K*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul ee p.z.2 p.z.1 (by positivity)) hL.le
  have h3 : 2*K*A*(u.c t x*u.y t x)+L*(u.e t x*u.z t x) ≤
      (2*K*A*(D/a x^k)*(J*M*2)+L*(8/a x)*2)/t^((3:ℝ)/2) :=
    (add_le_add h1 h2).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_right h3 y0,
    show 0 ≤ 2*K*u.c t x*u.b t x by positivity,
    show 0 ≤ L*u.e t x*(A^(m-1)*u.b t x^m) by positivity]

theorem convergence (s : Setup a m n k A K L θ M d D)
    (u : Flow μ a m n k A K L θ H) (gl : u.life = Ici 1)
    (allT : ∀ T ∈ u.life, Prefix u.toFields M T) :
    Decay u.toFields a M D := by
  let J := returnJ k D K L
  let P := uptakeCost D J K*M
  let Q := returnCost L J*M
  have D0 : 0 ≤ D := by linarith [s.hD]
  have K0 := s.hK
  have L0 := s.hL
  have J0 : 0 ≤ J := s.j
  have M0 := zero_lt_one.trans_le s.hM
  have P0 : 0 ≤ P := by unfold P uptakeCost; positivity
  have Q0 : 0 ≤ Q := by unfold Q returnCost; positivity
  have mem (t : ℝ) (ht : 1 ≤ t) : t ∈ u.life := by rw [gl]; exact ht
  have point (t : ℝ) (ht : 1 ≤ t) (x : Ω) :=
    (prefixPoint s u (mem t ht) (allT t (mem t ht)) x).1
  have flux (t : ℝ) (ht : 1 ≤ t) (x : Ω) :
      |K*u.c t x*(u.b t x-A*u.y t x^2)| ≤ P/t^((3:ℝ)/2) ∧
      |L*u.e t x*(u.y t x*u.z t x-A^(m-1)*u.b t x^m)| ≤ Q/t^((3:ℝ)/2) := by
    have g := point t ht x
    obtain ⟨hf,hl⟩ := exchangeBounds s.hk s.hm (s.ha x).1 ht s.hA.1 s.hs K0.le L0.le
      D0 J0 s.hM g.b g.e g.y g.z g.c g.ey g.ac
    have h := monoDecay ht (by norm_num : (3:ℝ)/2 ≤ 2) Q0
    rw [Real.rpow_two] at h
    exact ⟨hf,hl.trans h⟩
  have c := u.cont
  rw [gl] at c
  obtain ⟨Y,hy⟩ := tailLimit (u := u.y) (C := 2*P+Q) (by positivity)
    (fun x => (c x).2.2.2.1) (fun t ht x => by
      refine ⟨_,u.dy t (mem t ht.le) ht x,?_⟩
      obtain ⟨hf,hl⟩ := flux t ht.le x
      rw [show 2*K*u.c t x*(u.b t x-A*u.y t x^2) =
        2*(K*u.c t x*(u.b t x-A*u.y t x^2)) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq
        (by ring))
  obtain ⟨Z,hz⟩ := tailLimit (u := u.z) Q0 (fun x => (c x).2.2.2.2) (fun t ht x => by
      refine ⟨_,u.dz t (mem t ht.le) ht x,?_⟩
      rw [show -A*L*u.e t x*(u.y t x*u.z t x-A^(m-1)*u.b t x^m) =
        -A*(L*u.e t x*(u.y t x*u.z t x-A^(m-1)*u.b t x^m)) by ring,
        abs_mul (-A),abs_neg,abs_of_pos s.hA.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.hA.2).trans (flux t ht.le x).2)
  have ty : Tendsto (fun t : ℝ => 2*(2*P+Q)/t^((1:ℝ)/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have tz : Tendsto (fun t : ℝ => 2*Q/t^((1:ℝ)/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine ⟨Y,Z,2*(2*P+Q),by positivity,?_,?_⟩
  · intro x
    have yp : -Y x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ty
      ((eventually_ge_atTop (1:ℝ)).mono fun t ht => by
        have h := (abs_le.mp (hy t ht x)).2
        change -Y x ≤ 2*(2*P+Q)/t^((1:ℝ)/2)
        linarith only [h,(point t ht x).y.1])
    have zp : 1/2-Z x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds tz
      ((eventually_ge_atTop (1:ℝ)).mono fun t ht => by
        have h := (abs_le.mp (hz t ht x)).2
        have l := (abs_le.mp (allT t (mem t ht) t ⟨ht,le_rfl⟩ x).2).1
        change 1/2-Z x ≤ 2*Q/t^((1:ℝ)/2)
        linarith only [h,l])
    refine ⟨by linarith,by linarith,?_,?_⟩
    · intro ax
      have lim : Tendsto (fun t => u.y t x) atTop (𝓝 (Y x)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ty
          (Eventually.of_forall fun t => dist_nonneg) ?_
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        rw [Real.dist_eq]
        exact hy t ht x
      exact positiveLimit (C := 2*K*A*(D/a x^k)*(J*M*2)+L*(8/a x)*2)
        (by have := s.hA.1; positivity) (c x).2.2.2.1
        (fun t ht => (u.pos t (mem t ht) x).2.2.2.1)
        (fun t ht => ⟨_,u.dy t (mem t ht.le) ht x,survivor s ax ht.le J0 (point t ht.le x)⟩) lim
    intro ax
    have kp : 0 < (k:ℝ)/2 := by
      have : 0 < k := by have := s.hk; omega
      positivity
    have tk : Tendsto (fun t : ℝ => J*M/t^((k:ℝ)/2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop kp)
    have yq : Y x ≤ 0+0 := le_of_tendsto_of_tendsto tendsto_const_nhds (tk.add ty)
      ((eventually_ge_atTop (1:ℝ)).mono fun t ht => by
        have y := (point t ht x).y.2
        rw [ax,Real.zero_rpow kp.ne',add_zero,← mul_div_assoc,mul_one] at y
        have h := (abs_le.mp (hy t ht x)).1
        change Y x ≤ J*M/t^((k:ℝ)/2) + 2*(2*P+Q)/t^((1:ℝ)/2)
        linarith)
    linarith
  intro t ht x
  have g := point t ht x
  have tp := zero_lt_one.trans_le ht
  exact ⟨g.b.2,g.c.2,g.e.2,hy t ht x,(hz t ht x).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩


/-- The five actual net reaction fluxes divided by the corresponding
concentration scales. Rates are identical in the two directions. -/
theorem rescale (m n k : ℕ) (hm : 1 ≤ m) (hn : 4 ≤ n)
    (A K L θ a b c e y z : ℝ) (hA : 0 < A) :
    let B := A*b
    let Y := A*y
    let C := A^2*c
    let E := A^2*e
    let D := A^2*(e+a)
    K/A^2*(B*C-Y^2*C) = A*(K*c*(b-A*y^2)) ∧
    L/A^2*(Y*z*E-B^m*E) = A*(L*e*(y*z-A^(m-1)*b^m)) ∧
    1/A^2*(E*D-B^n) = A^2*(e*(e+a)-A^(n-4)*b^n) ∧
    θ/A^2*(C*E-B^n*E) = A^2*(θ*e*(c-A^(n-2)*b^n)) ∧
    1/(A^2)^k*(C*D^k-B^n*D^k) = A^2*((e+a)^k*(c-A^(n-2)*b^n)) := by
  have split (r s : ℕ) (h : s ≤ r) : (A*b)^r = A^(r-s)*A^s*b^r := by
    rw [← pow_add,Nat.sub_add_cancel h,mul_pow]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
  · rw [split m 1 hm]; field_simp
  · rw [split n 4 hn]; field_simp
  · rw [split n 2 (by omega)]; field_simp
  rw [split n 2 (by omega),mul_pow (A^2) (e+a) k]
  field_simp

/-- At an arbitrary point the reaction part preserves the doubled
inventory. The Laplacian of the mobile component integrates to zero. -/
theorem stoichiometry (m n : ℕ) (f l g j : ℝ) :
    2*(-f+m*l+n*(g+j))+(2*f-l)+(2*(m:ℝ)-1)*(-l)+2*n*(-j-g) = 0 := by
  ring

def Compatible (μ : Measure Ω) (a : Ω → ℝ) (m n : ℕ) (A : ℝ) :=
  ∃ (b y z c : ℝ) (e d : Ω → ℝ) (δ : ℝ), 0 < δ ∧
    Continuous e ∧ Continuous d ∧
    δ ≤ b ∧ δ ≤ y ∧ δ ≤ z ∧ δ ≤ c ∧
    (∀ x, δ ≤ e x ∧ δ ≤ d x ∧ d x-e x = A^2*a x ∧ e x*d x = b^n) ∧
    b = y^2 ∧ y*z = b^m ∧ c = b^n ∧
    inventory μ m n b y z c e = inventory μ m n A A 1 (A^2) (fun _ => A^2)

variable [CompactSpace Ω] [BorelSpace Ω]
    [IsProbabilityMeasure μ]

/-- Uniform extinction and a strictly positive compatible state coexist.
The time origin in the scaled fields is T=1. The two external PDE inputs
are the classical flow interface and local dependence at zero amplitude. -/
theorem extinction (ha : Continuous a) (ha' : ∀ x, a x ∈ Icc 0 1)
    (hk : 2 ≤ k) (hn : k+6 ≤ n) (hkm : 2*k ≤ 3*m)
    (hθ : 3*(k:ℝ)/4 ≤ θ) (hL : 3*(k:ℝ) ≤ L)
    {ρ : ℝ} (hρ : 0 < ρ)
    (law : ∀ᶠ h : ℝ in 𝓝[>] 0, ρ*h^((k:ℝ)-θ) ≤ μ.real {x | h ≤ a x ∧ a x ≤ 2*h})
    (hH : 0 ≤ H) :
    ∀ᶠ K : ℝ in atTop, ∀ P : ℝ → Fields Ω → Prop, LocalTheory μ a m n k K L θ H P →
      ∀ᶠ A : ℝ in 𝓝[>] 0, Compatible μ a m n A ∧
        ∃ (u : Flow μ a m n k A K L θ H) (M D : ℝ), P A u.toFields ∧ 1 ≤ M ∧ 2 ≤ D ∧
          u.life = Ici 1 ∧ u.toFields.bounded u.life ∧ Decay u.toFields a M D := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm : 2 ≤ m := by omega
  have hl : 0 < L := by linarith
  have hα : (k:ℝ)/2 < L/(2*Real.exp 1) := by
    rw [lt_div_iff₀ (by positivity)]
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith only [mul_lt_mul_of_pos_left h3 kp,hL]
  filter_upwards [prepare (μ := μ) ha ha' hk hm hn hkm hθ hl hα hρ law hH] with K hp
  intro P ctrl
  filter_upwards [hp P ctrl] with A h
  obtain ⟨u,M,d,D,sol,s,gl,bd,allT⟩ := h
  exact ⟨positiveTarget μ m n hm (by omega) a ha (fun x => (ha' x).1) A s.hA.1,
    u,M,D,sol,s.hM,s.hD,gl,bd,convergence s u gl allT⟩

/-- The five detailed-balance identities at the boundary.
B=C=E=0 and D equals the conserved difference. -/
theorem stationary (m n k : ℕ) (hn : 0 < n) (y z d : ℝ) :
    (0:ℝ)*0 = y^2*0 ∧ y*z*0 = (0:ℝ)^m*0 ∧
      (0:ℝ)*d = (0:ℝ)^n ∧ (0:ℝ)*0 = (0:ℝ)^n*0 ∧
      (0:ℝ)*d^k = (0:ℝ)^n*d^k := by
  simp [zero_pow hn.ne']

end
end SpatialMemory.Strength.Six
