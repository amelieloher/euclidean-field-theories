module

public import Phi44.Statements.Foundations.S7.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Positivity of the Gaussian reference matrices

The quadratic form of the negative Laplacian gives the smoothing bound at paper
line 654. The mass in line 592 and the noise in line 645 give strict positivity.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Phi44.Proofs

private theorem laplacian_hermitian (N : ℕ) [NeZero N] : (laplacian N).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext x y
  simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (x = y + unitSite k) ↔ (y = x - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (x = y - unitSite k) ↔ (y = x + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := x) (b := y)]

private theorem directional_energy {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    (∑ x, f x * (2 * f x - f (x + a) - f (x - a))) = ∑ x, (f (x + a) - f x) ^ 2 := by
  have hsq : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
  have hcross : (∑ x, f x * f (x - a)) = ∑ x, f x * f (x + a) := by
    calc
      _ = ∑ x, f (x + a) * f (x + a - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, mul_comm (f (_ + a))]
  have hl (x : TorusSite N) : f x * (2 * f x - f (x + a) - f (x - a)) =
      2 * f x ^ 2 - f x * f (x + a) - f x * f (x - a) := by ring
  have hr (x : TorusSite N) : (f (x + a) - f x) ^ 2 =
      f (x + a) ^ 2 + f x ^ 2 - 2 * (f x * f (x + a)) := by ring
  simp_rw [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
  ring

private theorem laplacian_energy {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) = ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← directional_energy f (unitSite k)]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem negLaplacian_posSemidef (N : ℕ) [NeZero N] : (-laplacian N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (laplacian_hermitian N).neg fun f => ?_
  rw [star_trivial, laplacian_energy]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem laplacian_energy_le {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) ≤ 16 * (f ⬝ᵥ f) := by
  rw [laplacian_energy]
  have hdir (k : Fin 4) : (∑ x, (f (x + unitSite k) - f x) ^ 2) ≤ 4 * (f ⬝ᵥ f) := by
    have hshift : (∑ x, f (x + unitSite k) ^ 2) = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => f x ^ 2)
    calc
      _ ≤ ∑ x, (2 * f (x + unitSite k) ^ 2 + 2 * f x ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (f (x + unitSite k) + f x)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
        simp only [dotProduct, pow_two]
        ring
  calc
    _ ≤ ∑ _ : Fin 4, 4 * (f ⬝ᵥ f) := Finset.sum_le_sum fun k _ => hdir k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

private theorem smoothing_posDef (N : ℕ) [NeZero N] : (smoothing N).PosDef := by
  have hformula : smoothing N = 1 - (64 : ℝ)⁻¹ • (-laplacian N) := by
    rw [smoothing, smul_neg, sub_neg_eq_add]
  rw [hformula]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.sub ((laplacian_hermitian N).neg.smul (by simp))) fun f hf => ?_
  simp only [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hff : 0 < f ⬝ᵥ f := by
    simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hf
  linarith only [hff, laplacian_energy_le f]

private theorem smoothedLaplacian_posSemidef (N : ℕ) [NeZero N] :
    (-laplacian N * (smoothing N)⁻¹).PosSemidef := by
  have hB := smoothing_posDef N
  let := hB.isUnit.invertible
  have hcomm : Commute (-laplacian N) (smoothing N) := by
    rw [smoothing]
    apply (Commute.one_right _).add_right
    show -laplacian N * ((64 : ℝ)⁻¹ • laplacian N) = ((64 : ℝ)⁻¹ • laplacian N) * -laplacian N
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg]
  have hinv := hcomm.invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hinv
  exact (Commute.mul_nonneg (negLaplacian_posSemidef N).nonneg hB.inv.posSemidef.nonneg hinv).posSemidef

/-- Smoothing, massive reference energy and reference covariance are positive definite. -/
public theorem referenceMatricesPosDef : Phi44.ReferenceMatrices.posDef.Stmt := by
  intro N _
  refine ⟨smoothing_posDef N, ?_⟩
  intro b _ m ν t hν ht
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hm : 0 < t / ((b : ℝ) ^ m) ^ 2 := div_pos ht (by positivity)
  have hE : (refEnergy b m N ν t).PosDef :=
    Matrix.PosDef.posSemidef_add ((smoothedLaplacian_posSemidef (b ^ m * N)).smul hν.le)
      (Matrix.PosDef.one.smul hm)
  refine ⟨hE, ?_⟩
  let T := blockAvg (b ^ m) N
  change (T * (refEnergy b m N ν t)⁻¹ * Tᵀ + tau b m • 1).PosDef
  have hnoise (h : ℕ) : 0 ≤ (((b : ℝ) ^ 2)⁻¹) ^ h := by positivity
  cases m with
  | zero =>
    have hTT : T * Tᵀ = 1 := by
      change blockAvg 1 N * (blockAvg 1 N)ᵀ = 1
      rw [blockAvgMulTranspose 1 (by decide : Odd (1 : ℕ)) N]
      norm_num
    have hT : Function.Injective Tᵀ.mulVec := by
      intro x y he
      have hh := congrArg T.mulVec he
      simpa only [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec] using hh
    simpa only [tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hE.inv.conjTranspose_mul_mul_same (B := Tᵀ) hT
  | succ m =>
    have hτ : 0 < tau b (m + 1) := by
      unfold tau
      rw [Finset.sum_range_succ']
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun h _ => hnoise (h + 1)) (by simp)
    apply Matrix.PosDef.posSemidef_add _ (Matrix.PosDef.one.smul hτ)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hE.inv.posSemidef.mul_mul_conjTranspose_same T

end Phi44.Proofs
