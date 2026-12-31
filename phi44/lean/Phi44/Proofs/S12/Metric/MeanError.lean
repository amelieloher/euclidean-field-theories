module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The mean link error equation

The algebra of paper lines 3982–3985 is applied after disintegrating the
conditional link equation. The integrability assumptions list the
entries to which linearity of the integral is applied.
-/

open Filter MeasureTheory Finset
open scoped Matrix

namespace Phi44.Proofs

variable {X Y Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

/-- Equation (3912), at a single step and for an arbitrary joint law of
the two fields. The matrices C and D are the fine reference precision
and the Gram matrix of the block average. -/
public theorem metric_mean_link_error {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Ω → Matrix X X ℝ) (E : Ω → Matrix X Y ℝ)
    (C D : Matrix X X ℝ) (J : Matrix X Y ℝ) (hCD : IsUnit (C + D).det)
    (hH : ∀ i k, Integrable (fun ω => H ω i k) μ)
    (hE : ∀ k y, Integrable (fun ω => E ω k y) μ)
    (hHE : ∀ i k y, Integrable (fun ω => (H ω i k - C i k) * E ω k y) μ)
    (heq : ∀ i y, ∫ ω, ((H ω + D) * (J + E ω)) i y ∂μ = ((C + D) * J) i y) :
    let Hbar := Matrix.of fun i k => ∫ ω, H ω i k ∂μ
    let Ebar := Matrix.of fun k y => ∫ ω, E ω k y ∂μ
    let Rbar := Matrix.of fun i y => ∫ ω, ((H ω - C) * E ω) i y ∂μ
    Ebar = -(C + D)⁻¹ * (Hbar - C) * J - (C + D)⁻¹ * Rbar := by
  let Hbar : Matrix X X ℝ := Matrix.of fun i k => ∫ ω, H ω i k ∂μ
  let Ebar : Matrix X Y ℝ := Matrix.of fun k y => ∫ ω, E ω k y ∂μ
  let Rbar : Matrix X Y ℝ := Matrix.of fun i y => ∫ ω, ((H ω - C) * E ω) i y ∂μ
  let A := C + D
  have hInt₁ (i k y) : Integrable (fun ω => (H ω i k + D i k) * J k y) μ :=
    ((hH i k).add (integrable_const _)).mul_const _
  have hInt₂ (i k y) : Integrable (fun ω => A i k * E ω k y) μ := (hE k y).const_mul _
  have hSplit (i y) :
      ∫ ω, ((H ω + D) * (J + E ω)) i y ∂μ =
        ((Hbar + D) * J + A * Ebar + Rbar) i y := by
    have hexp (ω : Ω) : ((H ω + D) * (J + E ω)) i y =
        ∑ k, (((H ω i k + D i k) * J k y + A i k * E ω k y) + (H ω i k - C i k) * E ω k y) := by
      simp only [Matrix.mul_apply, Matrix.add_apply, A]
      exact sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    have hInt₃ (k : X) : Integrable
        (fun ω => (H ω i k + D i k) * J k y + A i k * E ω k y) μ :=
      (hInt₁ i k y).add (hInt₂ i k y)
    have hInt₄ (k : X) : Integrable
        (fun ω => (H ω i k + D i k) * J k y + A i k * E ω k y + (H ω i k - C i k) * E ω k y) μ :=
      (hInt₃ k).add (hHE i k y)
    rw [integral_finsetSum _ (fun k _ => hInt₄ k)]
    simp only [Matrix.add_apply, Matrix.mul_apply, Hbar, Ebar, Rbar, Matrix.of_apply, Matrix.sub_apply]
    rw [integral_finsetSum _ (fun k _ => hHE i k y), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h₁ : ∫ ω, (H ω i k + D i k) * J k y ∂μ = ((∫ ω, H ω i k ∂μ) + D i k) * J k y := by
      rw [integral_mul_const, integral_add (hH i k) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    rw [integral_add (hInt₃ k) (hHE i k y),
      integral_add (hInt₁ i k y) (hInt₂ i k y), h₁, integral_const_mul]
  have hEq : (Hbar + D) * J + A * Ebar + Rbar = A * J := by
    ext i y
    rw [← hSplit]
    exact heq i y
  have he : A * Ebar = -(Hbar - C) * J - Rbar := by
    have hsum : (Hbar + D) * J = (Hbar - C) * J + A * J := by
      rw [← Matrix.add_mul]
      congr 1
      unfold A
      abel
    rw [hsum] at hEq
    have hh := congrArg (fun M => M - A * J - (Hbar - C) * J - Rbar) hEq
    simp only [Matrix.neg_mul] at *
    calc
      _ = ((Hbar - C) * J + A * J + A * Ebar + Rbar) - A * J - (Hbar - C) * J - Rbar := by abel
      _ = _ := hh
      _ = _ := by abel
  change Ebar = -A⁻¹ * (Hbar - C) * J - A⁻¹ * Rbar
  calc
    _ = A⁻¹ * (A * Ebar) := (Matrix.nonsing_inv_mul_cancel_left _ _ hCD).symm
    _ = _ := by
      rw [he, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_neg]
      simp only [Matrix.neg_mul]

end Phi44.Proofs
