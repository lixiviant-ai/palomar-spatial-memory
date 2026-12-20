module

public import Mathlib

@[expose] public section

namespace SpatialMemory.Transfer

open Finset

/-- Directed incidence data, including one distinguished reservoir. -/
structure Network (V E : Type) where
  ground : V
  src : E → V
  dst : E → V

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

/-- Crossing edges are counted once, in either orientation. -/
noncomputable def boundary (S : Finset V) : Finset E := by
  classical
  exact univ.filter (fun e => ¬(G.src e ∈ S ↔ G.dst e ∈ S))

/-- The grounded quadratic form. -/
def form (w : E → ℝ) (z : V → ℝ) : ℝ :=
  ∑ e, w e * (z (G.src e) - z (G.dst e)) ^ 2

/-- An integrated cut lower bound for every nonempty group of mobile pools. -/
def Cuts (w : E → ℝ) (χ : ℝ) : Prop :=
  ∀ S : Finset V, G.ground ∉ S → S.Nonempty → χ ≤ ∑ e ∈ G.boundary S, w e

private theorem heavy {w : E → ℝ} {χ : ℝ} (h : G.Cuts w χ) (hχ : 0 < χ)
    (S : Finset V) (hg : G.ground ∈ S) (hs : S ≠ univ) :
    ∃ e : E, χ ≤ (Fintype.card E : ℝ) * w e ∧
    ((G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.dst e ∈ S ∧ G.src e ∉ S)) := by
  classical
  have hu : (univ \ S).Nonempty := sdiff_nonempty.mpr (by simpa using hs)
  have hc := h _ (by simp [hg] : G.ground ∉ univ \ S) hu
  let A := G.boundary (univ \ S)
  have hA : A.Nonempty := by
    by_contra! hz
    change χ ≤ ∑ e ∈ A, w e at hc
    simp [hz, hχ.not_ge] at hc
  obtain ⟨e,he,hm⟩ := exists_max_image A w hA
  have hi : χ ≤ A.card * w e := hc.trans
    ((sum_le_sum (fun i hi => hm i hi)).trans (by simp))
  refine ⟨e, hi.trans (mul_le_mul_of_nonneg_right ?_ ?_), ?_⟩
  · exact_mod_cast card_le_univ A
  · exact nonneg_of_mul_nonneg_right (hχ.le.trans hi) (by positivity)
  · simp [A, boundary] at he
    tauto

/-- A set of at most one heavy edge per mobile vertex controlling all potentials. -/
private theorem spanning {w : E → ℝ} {χ : ℝ} (h : G.Cuts w χ) (hχ : 0 < χ)
    (z : V → ℝ) (hz : z G.ground = 0) :
    ∃ R : Finset E, R.card < Fintype.card V ∧
    (∀ e ∈ R, χ ≤ (Fintype.card E : ℝ) * w e) ∧
    ∀ i, |z i| ≤ ∑ e ∈ R, |z (G.src e) - z (G.dst e)| := by
  classical
  let d := fun e => |z (G.src e) - z (G.dst e)|
  let P := fun S : Finset V => G.ground ∈ S ∧ ∃ R : Finset E, R.card < S.card ∧
    (∀ e ∈ R, χ ≤ (Fintype.card E : ℝ) * w e ∧ G.src e ∈ S ∧ G.dst e ∈ S) ∧
    ∀ i ∈ S, |z i| ≤ ∑ e ∈ R, d e
  have hi : (univ.filter P).Nonempty := by
    refine ⟨{G.ground}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact ⟨by simp, ∅, by simp, by simp, by simp [hz]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card hi
  obtain ⟨hg,R,hR,hw,hs⟩ := (mem_filter.mp hS).2
  by_cases hall : S = univ
  · subst S
    exact ⟨R, by simpa using hR, fun e he => (hw e he).1, fun i => hs i (mem_univ _)⟩
  obtain ⟨e,he,hor⟩ := G.heavy h hχ S hg hall
  have hnew : e ∉ R := by
    intro hem
    have := hw e hem
    tauto
  have step : ∀ i j, i ∈ S → j ∉ S →
      ((i = G.src e ∧ j = G.dst e) ∨ (i = G.dst e ∧ j = G.src e)) → False := by
    intro i j hI hJ hij
    have hlen := card_insert_of_notMem hJ
    have hp : P (insert j S) := by
      refine ⟨mem_insert_of_mem hg, insert e R, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hnew, hlen]
        omega
      · intro f hf
        rcases mem_insert.mp hf with hfe | hf
        · subst f
          refine ⟨he, ?_⟩
          rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hI]
        · exact ⟨(hw f hf).1, mem_insert_of_mem (hw f hf).2.1, mem_insert_of_mem (hw f hf).2.2⟩
      · intro k hk
        rw [sum_insert hnew]
        rcases mem_insert.mp hk with hkj | hk
        · subst k
          have hd : |z j - z i| = d e := by
            rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact abs_sub_comm _ _
            · rfl
          calc
            _ = |z j - z i + z i| := by rw [sub_add_cancel]
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add hd.le (hs i hI))
        · exact (hs k hk).trans (le_add_of_nonneg_left (abs_nonneg _))
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
    omega
  rcases hor with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (step _ _ ha hb (.inl ⟨rfl,rfl⟩)).elim
  · exact (step _ _ ha hb (.inr ⟨rfl,rfl⟩)).elim

/-- A uniform positive cut implies a quantitative grounded gap. -/
theorem cut_gap {w : E → ℝ} {χ : ℝ} (h : G.Cuts w χ) (hχ : 0 < χ)
    (hw : ∀ e, 0 ≤ w e) (z : V → ℝ) (hz : z G.ground = 0) :
    χ * (∑ i, z i ^ 2) ≤ (Fintype.card E : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)^2 * G.form w z := by
  classical
  obtain ⟨R,hr,he,hs⟩ := G.spanning h hχ z hz
  let n : ℕ := Fintype.card V - 1
  let m : ℝ := Fintype.card E
  let d := fun e => |z (G.src e) - z (G.dst e)|
  have hn : (R.card : ℝ) ≤ n := by exact_mod_cast (show R.card ≤ n by unfold n; omega)
  have hdr : χ * (∑ e ∈ R, d e ^ 2) ≤ m * G.form w z := by
    unfold form
    rw [mul_sum, mul_sum]
    refine (sum_le_sum (s := R) (g := fun e => m * (w e * (z (G.src e) - z (G.dst e)) ^ 2)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ R) ?_)
    · intro e heR
      rw [← mul_assoc, show d e ^ 2 = _ from sq_abs _]
      exact mul_le_mul_of_nonneg_right (he e heR) (sq_nonneg _)
    · intro e _ _
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw e) (sq_nonneg _))
  have hpt (i : V) : χ * z i ^ 2 ≤ n * (m * G.form w z) := by
    have ht : z i ^ 2 ≤ n * (∑ e ∈ R, d e ^ 2) := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hs i) 2).trans
        ((sq_sum_le_card_mul_sum_sq (s := R) (f := d)).trans
          (mul_le_mul_of_nonneg_right hn (sum_nonneg (fun e _ => sq_nonneg _))))
    exact (mul_le_mul_of_nonneg_left ht hχ.le).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hdr (Nat.cast_nonneg _))
  rw [← sum_erase_add _ _ (mem_univ G.ground), hz, zero_pow (by decide : 2 ≠ 0), add_zero, mul_sum]
  refine (sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [sum_const, nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  unfold n m
  exact le_of_eq (by ring)

end Network

end SpatialMemory.Transfer

