module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Instances.Matrix
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series05
import YMFlow.Lib.Series.Series06

/-!
# l.criticalfield, helper: the inverse of a translation invariant kernel by Fourier series (11:155)

For exponentially decaying coefficients `a` with invertible symbol `â(k)`, the coefficients
`b_z = (2π)⁻⁴∫ â(k)⁻¹ e^{-ik·z} dk` of `KernelC.invTI` satisfy `a * b = b * a = δ` (Fubini and Fourier
orthogonality). Copied from the M2 proof of l.covariant (`Covariant/InvTI.lean`, `Covariant/Symbol.lean`,
`Covariant/Smooth.lean`, `Covariant/Trace.lean`, `Covariant/Part1.lean`, `Covariant/InvDecay.lean`; the
orthogonality is there copied from M1 `F2_1`), in the entrywise form, without the convolution of matrices.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow Complex Set MeasureTheory

variable {ι ι' : Type}

/-! ## Fourier orthogonality (copied from M1 `F2_1` through `Covariant/Trace.lean`) -/

/-! ## The inverse coefficients -/

section Sq

variable [Fintype ι] [DecidableEq ι]

/-- **`a * b = δ`**, entrywise. -/
theorem conv_icoef {a : Pt ℤ → Matrix ι ι ℂ} (ha : Lib.Series.ED a) (hS : ∀ k, IsUnit (Lib.Series.sym a k))
    (z : Pt ℤ) (i j : ι) :
    ∑ l, ∑' u, a u i l * Lib.Misc.icoef (Lib.Series.sym a) (z - u) l j = (if z = 0 then (1 : Matrix ι ι ℂ) else 0) i j := by
  have hF : ∀ l, Continuous fun k => (Lib.Series.sym a k)⁻¹ l j * star (ewave k z) := fun l =>
    (Lib.Series.continuous_inv_sym ha hS l j).mul (Lib.SUChart.continuous_star_wave z)
  have h1 : ∀ l, ∑' u, a u i l * Lib.Misc.icoef (Lib.Series.sym a) (z - u) l j =
      ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, Lib.Series.sym a k i l * ((Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) := by
    intro l
    have e : ∀ u, a u i l * Lib.Misc.icoef (Lib.Series.sym a) (z - u) l j = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
        (a u i l * ∫ k in kbox, ((Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) * ewave k u) := by
      intro u
      simp only [Lib.Misc.icoef]
      simp_rw [Lib.SUChart.star_ewave_sub, ← mul_assoc]
      ring
    simp_rw [e]
    rw [tsum_mul_left, Lib.Series.tsum_pair ha (hF l) i l]
  simp_rw [h1, ← Finset.mul_sum]
  have hI : ∀ l, Integrable (fun k => Lib.Series.sym a k i l * ((Lib.Series.sym a k)⁻¹ l j * star (ewave k z)))
      (volume.restrict kbox) := fun l => ((Lib.Series.continuous_sym ha i l).mul (hF l)).integrableOn_Icc
  rw [← integral_finsetSum _ fun l _ => hI l]
  have e2 : ∀ k, ∑ l, Lib.Series.sym a k i l * ((Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) =
      (1 : Matrix ι ι ℂ) i j * star (ewave k z) := by
    intro k
    rw [← Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)), Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e2]
  rw [integral_const_mul, Lib.SUChart.integral_star_wave]
  exact Lib.Misc.icoef_final z i j _ rfl

/-- **`b * a = δ`**, entrywise. -/
theorem icoef_conv {a : Pt ℤ → Matrix ι ι ℂ} (ha : Lib.Series.ED a) (hS : ∀ k, IsUnit (Lib.Series.sym a k))
    (z : Pt ℤ) (i j : ι) :
    ∑ l, ∑' u, Lib.Misc.icoef (Lib.Series.sym a) u i l * a (z - u) l j = (if z = 0 then (1 : Matrix ι ι ℂ) else 0) i j := by
  have hF : ∀ l, Continuous fun k => (Lib.Series.sym a k)⁻¹ i l * star (ewave k z) := fun l =>
    (Lib.Series.continuous_inv_sym ha hS i l).mul (Lib.SUChart.continuous_star_wave z)
  have h1 : ∀ l, ∑' u, Lib.Misc.icoef (Lib.Series.sym a) u i l * a (z - u) l j =
      ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, Lib.Series.sym a k l j * ((Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) := by
    intro l
    rw [← (Equiv.subLeft z).tsum_eq]
    have e : ∀ v, Lib.Misc.icoef (Lib.Series.sym a) ((Equiv.subLeft z) v) i l * a (z - (Equiv.subLeft z) v) l j =
        ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
        (a v l j * ∫ k in kbox, ((Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) * ewave k v) := by
      intro v
      simp only [Lib.Misc.icoef, Equiv.subLeft_apply, sub_sub_cancel]
      simp_rw [Lib.SUChart.star_ewave_sub, ← mul_assoc]
      ring
    simp_rw [e]
    rw [tsum_mul_left, Lib.Series.tsum_pair ha (hF l) l j]
  simp_rw [h1, ← Finset.mul_sum]
  have hI : ∀ l, Integrable (fun k => Lib.Series.sym a k l j * ((Lib.Series.sym a k)⁻¹ i l * star (ewave k z)))
      (volume.restrict kbox) := fun l => ((Lib.Series.continuous_sym ha l j).mul (hF l)).integrableOn_Icc
  rw [← integral_finsetSum _ fun l _ => hI l]
  have e2 : ∀ k, ∑ l, Lib.Series.sym a k l j * ((Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) =
      (1 : Matrix ι ι ℂ) i j * star (ewave k z) := by
    intro k
    rw [← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)), Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e2]
  rw [integral_const_mul, Lib.SUChart.integral_star_wave]
  exact Lib.Misc.icoef_final z i j _ rfl

end Sq

end YMFlow.M2.Proofs.CriticalField
