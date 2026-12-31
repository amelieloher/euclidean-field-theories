module

public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The squared alias weights in paper line 3070. -/

namespace Phi44.Proofs

open Complex
open scoped Matrix

/-- Apply the block average to the alias expansion of its transpose on one wave. -/
public theorem covariance_aliasF_sq_sum (h : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (j : TorusSite N) :
    ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 = 1 := by
  classical
  let a (y : TorusSite N) (x : TorusSite (s * N)) : ℂ := blockAvg s N y x
  let w (y : TorusSite N) : ℂ := exp (wavePhase j y * I)
  let v (k : Fin 4 → Fin s) (x : TorusSite (s * N)) : ℂ :=
    exp ((2 * Real.pi * (∑ c, (((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) /
      (s * N) : ℝ) * I)
  let f (k : Fin 4 → Fin s) : ℂ := aliasF s (torusMomentum j) k
  have hadj (x : TorusSite (s * N)) :
      ∑ z, a z x * w z = ((s : ℂ) ^ 3)⁻¹ * ∑ k, f k * v k x := by
    simpa only [a, w, f, v, ofReal_inv, ofReal_pow, ofReal_natCast] using
      blockAverageAdjointPlaneWave s N hs j x
  have hdir (k : Fin 4 → Fin s) (y : TorusSite N) :
      ∑ x, a y x * v k x = (s : ℂ) * f k * w y := by
    simpa only [a, w, f, v, ofReal_mul, ofReal_natCast] using h s hs N j k y
  have hcoef (y z : TorusSite N) :
      ∑ x, a y x * a z x = if y = z then ((s : ℂ) ^ 2)⁻¹ else 0 := by
    have hh := congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => (M y z : ℂ))
      (blockAvgMulTranspose s hs N)
    simpa only [a, Matrix.mul_apply, Matrix.transpose_apply, ofReal_sum, ofReal_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, apply_ite Complex.ofReal,
      ofReal_inv, ofReal_pow, ofReal_natCast, ofReal_zero, ofReal_one,
      mul_ite, mul_one, mul_zero] using hh
  let y : TorusSite N := 0
  have hmass : ((s : ℂ) ^ 2)⁻¹ * w y =
      ((s : ℂ) ^ 2)⁻¹ * w y * ∑ k, f k ^ 2 := by
    calc
      _ = ∑ z, (∑ x, a y x * a z x) * w z := by
        simp only [hcoef, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = ∑ x, a y x * ∑ z, a z x * w z := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ((s : ℂ) ^ 3)⁻¹ * ∑ k, f k * ∑ x, a y x * v k x := by
        simp only [hadj, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
        simp only [hdir, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hw : w y ≠ 0 := exp_ne_zero _
  have hsums : (∑ k, f k ^ 2) = 1 :=
    mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hs0)) hw)
      (hmass.symm.trans (mul_one _).symm)
  exact ofReal_injective (by simpa only [ofReal_sum, ofReal_pow, ofReal_one, f] using hsums)

end Phi44.Proofs
