module

public import SigmaModel.Statements.Join.Variation
public import SigmaModel.Defs.Join.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith

/-! # Energy and chord estimates for B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

open Compact
open scoped RealInnerProductSpace

theorem mem_bM_card {p : ℕ} (Q : Finset (Site p p)) (i : Fin 2) :
    ((bondsMeeting Q i).card : ℝ) ≤ 2 * Q.card := by
  have hc : (bondsMeeting Q i).card ≤ 2 * Q.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := Q) (f := fun x => x - step p p i)
    omega
  exact_mod_cast hc

theorem energy_eq {p : ℕ} (Q : Finset (Site p p)) (q : Config (Site p p) 3) :
    energyOn 1 Q q = ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
      joinBond (q x) (q (x + step p p i)) := by
  unfold energyOn
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => joinBond_eq_bondEnergy q x i

theorem defect_bounds (c w : Sph 3) : 0 ≤ joinDefect c w ∧ joinDefect c w ≤ 2 := by
  rw [joinDefect, joinBond]
  have hx : ‖(c : Amb 3)‖ = 1 := by simp
  have hy : ‖(w : Amb 3)‖ = 1 := by simp
  have := abs_real_inner_le_norm (c : Amb 3) (w : Amb 3)
  rw [hx, hy, one_mul, abs_le] at this
  constructor <;> linarith [this.1, this.2]

variable {p : ℕ}

theorem energy_lip {C ε : ℝ} (hC : 0 < C) (Q : Finset (Site p p)) {M : ℝ}
    (hM : (Q.card : ℝ) ≤ M) (v w : Config (Site p p) 3) (hε : 0 ≤ ε)
    (h : ∀ x, ‖(v x : Amb 3) - (w x : Sph 3)‖ ≤ C * ε) :
    energyOn 1 Q w ≤ energyOn 1 Q v + 8 * M * C * ε := by
  rw [energy_eq, energy_eq]
  have hb : ∀ x y : Site p p, joinBond (w x) (w y) ≤ joinBond (v x) (v y) + 2 * (C * ε) := by
    intro x y
    have e : joinBond (w x) (w y) - joinBond (v x) (v y) =
        inner ℝ ((v x : Amb 3) - (w x : Amb 3)) (v y : Amb 3) +
        inner ℝ (w x : Amb 3) ((v y : Amb 3) - (w y : Amb 3)) := by
      rw [joinBond, joinBond, inner_sub_left, inner_sub_right]; ring
    have a1 := (le_abs_self _).trans
      (abs_real_inner_le_norm ((v x : Amb 3) - (w x : Amb 3)) (v y : Amb 3))
    have a2 := (le_abs_self _).trans
      (abs_real_inner_le_norm (w x : Amb 3) ((v y : Amb 3) - (w y : Amb 3)))
    have n1 : ‖(v y : Amb 3)‖ = 1 := by simp
    have n2 : ‖(w x : Amb 3)‖ = 1 := by simp
    rw [n1, mul_one] at a1; rw [n2, one_mul] at a2
    linarith [h x, h y]
  have hs : ∀ i : Fin 2, ∑ x ∈ bondsMeeting Q i, joinBond (w x) (w (x + step p p i)) ≤
      ∑ x ∈ bondsMeeting Q i, joinBond (v x) (v (x + step p p i)) + 2 * M * (2 * (C * ε)) := by
    intro i
    refine (Finset.sum_le_sum fun x _ => hb x (x + step p p i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : ((bondsMeeting Q i).card : ℝ) ≤ 2 * M := (mem_bM_card Q i).trans (by linarith)
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * (C * ε))
    linarith
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [hs 0, hs 1]

/-- Chord length is bounded by the angle for unit vectors. -/
theorem chord_le_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ InnerProductGeometry.angle x y := by
  set θ := InnerProductGeometry.angle x y with hθ
  have hin : inner ℝ x y = Real.cos θ := by
    rw [hθ, InnerProductGeometry.cos_angle, hx, hy]
    simp
  have hsq : ‖x - y‖ ^ 2 ≤ θ ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, hin]
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  exact (abs_le_of_sq_le_sq' hsq (InnerProductGeometry.angle_nonneg _ _)).2

end SigmaModel.JoinWalk
