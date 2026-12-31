module

public import SigmaModel.Defs.Pred.Matrix
import SigmaModel.Proofs.Pred.Poincare.StripSums
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-!
# Torus sums and a weighted inverse perturbation for `UniformPrediction`

P2:L2345–2350, L2363–2379. Exponential sums on square tori, uniform in the side; the
perturbation of an inverse matrix in the exponentially weighted row norm; invertibility from
a positive quadratic form. None of these uses the data of the statement.
-/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.UniformPrediction

/-- Exponential weights around a site of a square torus, uniformly in the side. -/
theorem site_exp_sum {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    (∑ y : Site R R, Real.exp (-a * siteDist x y)) ≤ (2 * (1 + 1 / a)) ^ 2 := by
  have axis (c : ZMod R) :
      (∑ u : ZMod R, Real.exp (-a * (c - u).valMinAbs.natAbs)) ≤ 2 * (1 + 1 / a) := by
    refine le_of_eq_of_le ?_ (Pred.Poincare.axis_exp_sum (R := R) ha)
    exact (Equiv.subLeft c).sum_comp (fun u => Real.exp (-a * u.valMinAbs.natAbs))
  have hsplit : (∑ y : Site R R, Real.exp (-a * siteDist x y)) =
      (∑ u : ZMod R, Real.exp (-a * (x.1 - u).valMinAbs.natAbs)) *
        ∑ v : ZMod R, Real.exp (-a * (x.2 - v).valMinAbs.natAbs) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← Real.exp_add, siteDist, Nat.cast_add, mul_add]
  rw [hsplit, pow_two]
  exact mul_le_mul (axis _) (axis _) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    (by positivity)

/-- The constant of the second moment of an exponential weight of rate `r`. -/
@[expose] noncomputable def momentConst (r : ℝ) : ℝ := 32 / r ^ 2 * (2 * (1 + 4 / r)) ^ 2

theorem momentConst_pos {r : ℝ} (hr : 0 < r) : 0 < momentConst r := by
  unfold momentConst
  positivity

/-- Second moment of an exponential weight around a site, uniformly in the side. -/
theorem site_moment_sum {R : ℕ} [NeZero R] {r b : ℝ} (hr : 0 < r) (hb : b ≤ r / 2)
    (x : Site R R) :
    (∑ y : Site R R, Real.exp (-r * siteDist x y) * (siteDist x y : ℝ) ^ 2 *
      Real.exp (b * siteDist x y)) ≤ momentConst r := by
  have key (d : ℝ) (hd : 0 ≤ d) :
      Real.exp (-r * d) * d ^ 2 * Real.exp (b * d) ≤
        32 / r ^ 2 * Real.exp (-(r / 4) * d) := by
    have h := Real.pow_div_factorial_le_exp (r / 4 * d) (by positivity) 2
    have hsq : d ^ 2 ≤ 32 / r ^ 2 * Real.exp (r / 4 * d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      norm_num [Nat.factorial] at h
      nlinarith
    calc
      _ ≤ Real.exp (-r * d) * (32 / r ^ 2 * Real.exp (r / 4 * d)) *
          Real.exp (r / 2 * d) := by
        gcongr
      _ = 32 / r ^ 2 * Real.exp (-(r / 4) * d) := by
        have he : Real.exp (-(r / 4) * d) =
            Real.exp (-r * d) * Real.exp (r / 4 * d) * Real.exp (r / 2 * d) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [he]
        ring
  have h4 : 4 / r = 1 / (r / 4) := by rw [one_div_div]
  unfold momentConst
  calc
    _ ≤ ∑ y : Site R R, 32 / r ^ 2 * Real.exp (-(r / 4) * siteDist x y) :=
      Finset.sum_le_sum fun y _ => key _ (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, h4]
      exact mul_le_mul_of_nonneg_left (site_exp_sum (by positivity) x) (by positivity)

private theorem row_mul {X : Type*} [Fintype X] {d : X → X → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {ρ s t : ℝ} (hρ : 0 ≤ ρ)
    (M N : Matrix X X ℝ)
    (hM : ∀ x, ∑ y, |M x y| * Real.exp (ρ * d x y) ≤ s)
    (hN : ∀ x, ∑ y, |N x y| * Real.exp (ρ * d x y) ≤ t) (ht : 0 ≤ t) (x : X) :
    ∑ z, |(M * N) x z| * Real.exp (ρ * d x z) ≤ s * t := by
  calc
    _ ≤ ∑ z, ∑ y, |M x y| * Real.exp (ρ * d x y) * (|N y z| * Real.exp (ρ * d y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (Real.exp_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      have he : Real.exp (ρ * d x z) ≤ Real.exp (ρ * d x y) * Real.exp (ρ * d y z) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htri x y z) hρ)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
      ring
    _ = ∑ y, |M x y| * Real.exp (ρ * d x y) * ∑ z, |N y z| * Real.exp (ρ * d y z) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ y, |M x y| * Real.exp (ρ * d x y) * t :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hN y) (by positivity)
    _ ≤ s * t := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hM x) ht

/-- Perturbation of an inverse in the weighted row norm: if `C = C₀ - C₀ Δ C` and the norms of
`C₀`, `Δ` are at most `s`, `t` with `s t ≤ 1/2`, then `C - C₀` has entries at most
`2 s² t exp (-ρ d)`. -/
theorem inverse_perturbation {X : Type*} [Fintype X] {d : X → X → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {ρ s t : ℝ} (hρ : 0 ≤ ρ)
    (C C₀ Δ : Matrix X X ℝ) (hid : C = C₀ - C₀ * Δ * C)
    (hC₀ : ∀ x, ∑ y, |C₀ x y| * Real.exp (ρ * d x y) ≤ s)
    (hΔ : ∀ x, ∑ y, |Δ x y| * Real.exp (ρ * d x y) ≤ t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s * t ≤ 1 / 2) (x y : X) :
    |C x y - C₀ x y| ≤ 2 * s ^ 2 * t * Real.exp (-ρ * d x y) := by
  let row (M : Matrix X X ℝ) (x : X) := ∑ y, |M x y| * Real.exp (ρ * d x y)
  have hne : (Finset.univ : Finset X).Nonempty := ⟨x, Finset.mem_univ _⟩
  let N := Finset.univ.sup' hne (row C)
  have hN (z : X) : row C z ≤ N := Finset.le_sup' (row C) (Finset.mem_univ z)
  have hN0 : 0 ≤ N :=
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)).trans (hN x)
  have hprod (z : X) : row (C₀ * Δ * C) z ≤ s * t * N :=
    row_mul htri hρ (C₀ * Δ) C (row_mul htri hρ C₀ Δ hC₀ hΔ ht) hN hN0 z
  have hCN : N ≤ 2 * s := by
    have h : N ≤ s + s * t * N := by
      refine Finset.sup'_le hne _ fun z _ => ?_
      have hsplit : row C z ≤ row C₀ z + row (C₀ * Δ * C) z := by
        simp only [row, ← Finset.sum_add_distrib, ← add_mul]
        refine Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        have he : C z w = C₀ z w - (C₀ * Δ * C) z w := by
          conv_lhs => rw [hid]
          rfl
        rw [he]
        exact abs_sub _ _
      exact hsplit.trans (add_le_add (hC₀ z) (hprod z))
    have := mul_le_mul_of_nonneg_right hst hN0
    linarith
  have hdiff : row (C₀ * Δ * C) x ≤ 2 * s ^ 2 * t := by
    refine (hprod x).trans ?_
    refine (mul_le_mul_of_nonneg_left hCN (mul_nonneg hs ht)).trans_eq ?_
    ring
  have hentry : |(C₀ * Δ * C) x y| * Real.exp (ρ * d x y) ≤ 2 * s ^ 2 * t :=
    (Finset.single_le_sum
      (f := fun z => |(C₀ * Δ * C) x z| * Real.exp (ρ * d x z))
      (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      (Finset.mem_univ y)).trans hdiff
  have he : C x y - C₀ x y = -((C₀ * Δ * C) x y) := by
    conv_lhs => arg 1; rw [hid]
    rw [Matrix.sub_apply]
    ring
  rw [he, abs_neg, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hentry

/-- A matrix with a positive quadratic form is invertible. -/
theorem isUnit_det_of_quadratic_pos {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (hA : ∀ f : X → ℝ, f ≠ 0 → 0 < quadratic A f) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h : quadratic A v = 0 := by
    have he : quadratic A v = v ⬝ᵥ (A *ᵥ v) := by
      simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [he, h0, dotProduct_zero]
  exact (hA v hv).ne' h

end SigmaModel.UniformPrediction
