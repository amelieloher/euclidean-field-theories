module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Phi44.Proofs.S7.Levels.AliasIndex
import Phi44.Proofs.Foundations.S7.RefZ4.LinkRows
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Stiffness derivative of the torus covariance

Paper line 1750 uses the absolute bound on the derivative of each symbol.
Taking absolute values in the Fourier sum gives twice the covariance diagonal.
-/

open Filter Topology
open scoped Matrix ContDiff

namespace Phi44.Proofs.Totals

private theorem centered_symbol_eq {b N : ℕ} [NeZero b] [NeZero N] (ho : Odd b)
    (m : ℕ) (u t : ℝ) (j : TorusSite N) :
    refSymbol b m u t (torusMomentum j) = refSymbol b m u t (levelsCenteredMomentum j) := by
  let v : Site := fun i => if (j i).val ≤ N / 2 then 0 else 1
  have he : torusMomentum j = fun i => levelsCenteredMomentum j i + 2 * Real.pi * (v i : ℝ) := by
    funext i
    have h : ((j i).val : ℤ) = (j i).valMinAbs + (N : ℤ) * v i := by
      rw [ZMod.valMinAbs_def_pos]
      dsimp only [v]
      split <;> simp
    have hr : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) + (N : ℝ) * (v i : ℝ) := by
      exact_mod_cast h
    simp only [torusMomentum, levelsCenteredMomentum, hr]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  rw [he, referenceChain_refSymbolTranslate b ho]

private theorem centered_momentum_mem {N : ℕ} [NeZero N] (j : TorusSite N) :
    levelsCenteredMomentum j ∈ momentumBox := by
  intro i _
  exact abs_le.mp (levels_centeredMomentum_bound j i)

private noncomputable def coefficient {N : ℕ} (j x y : TorusSite N) : ℝ :=
  (RefZ4Fourier.phase (torusMomentum j) (torusLift x - torusLift y)).re

private theorem coefficient_abs_le {N : ℕ} (j x y : TorusSite N) :
    |coefficient j x y| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [RefZ4Fourier.phase, Complex.norm_exp_ofReal_mul_I]

private theorem cov_fourier (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {u t : ℝ}
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t) (x y : TorusSite N) :
    refCov b m N u t x y = (((N : ℝ) ^ 4)⁻¹) *
      ∑ j : TorusSite N, refSymbol b m u t (levelsCenteredMomentum j) * coefficient j x y := by
  have h := congrArg Complex.re (RefZ4Fourier.covEntry ha hb ho hN m hu ht x y)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.ofReal_re, coefficient, Complex.re_sum,
    centered_symbol_eq ho] at h ⊢
  exact h

/-- Uniform entrywise bound from the diagonal and the differentiated symbol. -/
public theorem cov_nu_le (ha : GaussianReference.alias.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hS : ∀ q ∈ momentumBox,
      DifferentiableAt ℝ (fun u => refSymbol b m u t q) ν ∧
        |deriv (fun u => refSymbol b m u t q) ν| ≤ 2 * refSymbol b m ν t q)
    (x y : TorusSite N)
    (hd : DifferentiableAt ℝ (fun u => refCov b m N u t x y) ν) :
    |deriv (fun u => refCov b m N u t x y) ν| ≤ 2 * refCov b m N ν t x x := by
  classical
  let s := Set.Icc (1 / 2 : ℝ) 2
  let A : ℝ := ((N : ℝ) ^ 4)⁻¹
  let f := fun (j : TorusSite N) (u : ℝ) => refSymbol b m u t (levelsCenteredMomentum j)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hder : HasDerivAt (fun u => A * ∑ j, f j u * coefficient j x y)
      (A * ∑ j, deriv (f j) ν * coefficient j x y) ν :=
    (HasDerivAt.fun_sum fun j _ =>
      ((hS _ (centered_momentum_mem j)).1.hasDerivAt).mul_const _).const_mul _
  have he := hder.hasDerivWithinAt.congr_of_mem (s := s)
    (fun u hu => cov_fourier ha hb ho hN m hu ht x y) hν
  have huniq : UniqueDiffWithinAt ℝ s ν := uniqueDiffOn_Icc (by norm_num) ν hν
  have hc : ∀ j : TorusSite N, coefficient j x x = 1 := by
    intro j
    simp [coefficient, RefZ4Fourier.phase, momentumDot]
  rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin huniq, he.derivWithin huniq,
    cov_fourier ha hb ho hN m hν ht x x, abs_mul, abs_of_nonneg hA]
  change A * |∑ j, deriv (f j) ν * coefficient j x y| ≤
    2 * (A * ∑ j, f j ν * coefficient j x x)
  simp only [hc, mul_one]
  rw [mul_left_comm (2 : ℝ) A, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left (coefficient_abs_le j x y) (abs_nonneg _)).trans
    (by simpa only [mul_one] using (hS _ (centered_momentum_mem j)).2))

end Phi44.Proofs.Totals
