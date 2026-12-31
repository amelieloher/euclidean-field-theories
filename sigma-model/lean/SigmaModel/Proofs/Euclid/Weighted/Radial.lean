module

public import SigmaModel.Proofs.Euclid.Weighted.Tests
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Smooth radial tests of the ordered tensor norm, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open Finset
open scoped NNReal
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

@[expose] def sqNorm (v : J → ℝ) : ℝ := ∑ A, v A ^ 2

theorem sqNorm_nonneg (v : J → ℝ) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

@[expose] def radial (h : ℝ → ℝ) (v : J → ℝ) : J → ℝ :=
  fun A => h (sqNorm v) * v A

theorem radial_smooth (h : ℝ → ℝ)
    (hh : ∀ s ≥ 0, ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) h s) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (radial h : (J → ℝ) → J → ℝ) := by
  apply contDiff_pi.mpr
  intro A
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (sqNorm : (J → ℝ) → ℝ) :=
    ContDiff.sum (s := univ) fun B _ => (contDiff_apply ℝ ℝ B).pow 2
  apply ContDiff.mul _ (contDiff_apply ℝ ℝ A)
  exact contDiff_iff_contDiffAt.mpr fun v => (hh _ (sqNorm_nonneg v)).comp v hs.contDiffAt

theorem radial_deriv (h : ℝ → ℝ) (hh : ∀ s ≥ 0, DifferentiableAt ℝ h s)
    {v : (I → ℝ) → J → ℝ} (hv : Differentiable ℝ v)
    (z : I → ℝ) (c : I) (A : J) :
    Bg.coordDeriv c (fun t => radial h (v t) A) z =
      h (sqNorm (v z)) * Bg.coordDeriv c (fun t => v t A) z +
      2 * deriv h (sqNorm (v z)) * (∑ B, v z B * Bg.coordDeriv c (fun t => v t B) z) * v z A := by
  have hd (B : J) : HasFDerivAt (fun t => v t B)
      (fderiv ℝ (fun t => v t B) z) z :=
    ((differentiable_pi.mp hv) B).differentiableAt.hasFDerivAt
  have ht := HasFDerivAt.fun_sum (u := univ) (fun B _ => (hd B).pow 2)
  have hh' := (hh _ (sqNorm_nonneg (v z))).hasDerivAt.comp_hasFDerivAt z ht
  have hm := hh'.mul (hd A)
  change HasFDerivAt (fun t => radial h (v t) A) _ z at hm
  rw [Bg.coordDeriv, hm.fderiv]
  simp only [add_apply, smul_apply,
    _root_.sum_apply, smul_eq_mul, sqNorm, Function.comp_apply,
    Bg.coordDeriv, Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, nsmul_eq_mul]
  have he : (∑ x, 2 * v z x * (fderiv ℝ (fun t => v t x) z) (Pi.single c 1)) =
      2 * ∑ B, v z B * (fderiv ℝ (fun t => v t B) z) (Pi.single c 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he]
  ring

theorem radial_pair_nonneg (h : ℝ → ℝ) (hh : ∀ s ≥ 0, 0 ≤ h s)
    (hd : ∀ s ≥ 0, 0 ≤ deriv h s) (hh' : ∀ s ≥ 0, DifferentiableAt ℝ h s)
    {v : (I → ℝ) → J → ℝ} (hv : Differentiable ℝ v) (z : I → ℝ) (c : I) :
    0 ≤ ∑ A, Bg.coordDeriv c (fun t => v t A) z *
      Bg.coordDeriv c (fun t => radial h (v t) A) z := by
  simp_rw [radial_deriv h hh' hv, mul_add]
  rw [sum_add_distrib]
  apply add_nonneg
  · apply sum_nonneg
    intro A _
    have := hh _ (sqNorm_nonneg (v z))
    convert mul_nonneg this (sq_nonneg (Bg.coordDeriv c (fun t => v t A) z)) using 1
    ring
  · have H : (∑ A, Bg.coordDeriv c (fun t => v t A) z *
        (2 * deriv h (sqNorm (v z)) *
        (∑ B, v z B * Bg.coordDeriv c (fun t => v t B) z) * v z A)) =
        (2 * deriv h (sqNorm (v z))) *
          (∑ B, v z B * Bg.coordDeriv c (fun t => v t B) z)^2 := by
      let Q := ∑ B, v z B * Bg.coordDeriv c (fun t => v t B) z
      change (∑ A, Bg.coordDeriv c (fun t => v t A) z *
        (2 * deriv h (sqNorm (v z)) * Q * v z A)) = 2 * deriv h (sqNorm (v z)) * Q ^ 2
      calc
        _ = ∑ A, (2 * deriv h (sqNorm (v z)) * Q) *
            (v z A * Bg.coordDeriv c (fun t => v t A) z) := sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← mul_sum]; change _ * Q * Q = _; ring
    rw [H]
    exact mul_nonneg (mul_nonneg (by norm_num) (hd _ (sqNorm_nonneg (v z)))) (sq_nonneg _)

/-- The derivative of a radial test is bounded by its input derivative if both
the multiplier and its logarithmic-scale derivative are bounded. -/
theorem radial_deriv_bound (h : ℝ → ℝ) (C : ℝ)
    (hh : ∀ s ≥ 0, 0 ≤ h s ∧ h s ≤ C)
    (hd : ∀ s ≥ 0, 0 ≤ deriv h s ∧ s * deriv h s ≤ C)
    (hh' : ∀ s ≥ 0, DifferentiableAt ℝ h s)
    {v : (I → ℝ) → J → ℝ} (hv : Differentiable ℝ v) (z : I → ℝ) (c : I) (A : J) :
    |Bg.coordDeriv c (fun t => radial h (v t) A) z| ≤
      C * |Bg.coordDeriv c (fun t => v t A) z| +
        2 * C * ∑ B, |Bg.coordDeriv c (fun t => v t B) z| := by
  let s := sqNorm (v z)
  have hs : 0 ≤ s := sqNorm_nonneg _
  have hsq (B : J) : (v z B)^2 ≤ s :=
    single_le_sum (fun i _ => sq_nonneg (v z i)) (mem_univ B)
  have hp (B : J) : |v z A| * |v z B| ≤ s := by
    have h1 := hsq A
    have h2 := hsq B
    nlinarith [sq_abs (v z A), sq_abs (v z B), sq_nonneg (|v z A| - |v z B|)]
  rw [radial_deriv h hh' hv]
  change |h s * _ + 2 * deriv h s * (∑ B, v z B * _) * v z A| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (hh s hs).1]
    exact mul_le_mul_of_nonneg_right (hh s hs).2 (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hd s hs).1]
    calc
      _ ≤ 2 * deriv h s * (∑ B, |v z B * Bg.coordDeriv c (fun t => v t B) z|) *
          |v z A| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
          (mul_nonneg (by norm_num) (hd s hs).1)
      _ = ∑ B, (2 * deriv h s * (|v z A| * |v z B|)) *
          |Bg.coordDeriv c (fun t => v t B) z| := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun B _ => by rw [abs_mul]; ring
      _ ≤ ∑ B, (2 * C) * |Bg.coordDeriv c (fun t => v t B) z| := by
        apply sum_le_sum
        intro B _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc
          _ ≤ 2 * deriv h s * s :=
            mul_le_mul_of_nonneg_left (hp B) (mul_nonneg (by norm_num) (hd s hs).1)
          _ ≤ _ := by nlinarith [(hd s hs).2]
      _ = _ := by rw [mul_sum]

end
end SigmaModel.EuclidWeighted
