module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Phi44Eps.Proofs.Foundations.Periodisation.Images

/-!
# The row sums of `A` and `D_R`

The target is `kernelRowSums` (`paper/phi44eps.tex`, lines 179, 758, 1115). On the torus the row sum of `A` is the value `0^{α/2} = 0` of its symbol at the momentum `0`; since the
torus kernel is the sum over the periodic images, the row sum on `ℤ³` is the same number. The kernel `D_R` is a time integral of the nonnegative heat kernel.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Periodisation

private theorem sum_torusKineticKernel (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) : ∑ x, torusKineticKernel N ε x = 0 := by
  have h := (torusFourier N).2.2.2.2.2.2.1 fun s => s ^ (alphaExp ε / 2)
  rw [Real.zero_rpow (by rw [alphaExp]; linarith)] at h
  exact h

private theorem hasSum_kineticKernel {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : HasSum (kineticKernel ε) 0 := by
  have h := hasSum_of_fibres 1 (hasSum_torusKineticKernel 1 hε hε1)
  rwa [sum_torusKineticKernel 1 hε] at h

private theorem subordConst_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : 0 ≤ subordConst ε :=
  div_nonneg (by rw [alphaExp]; linarith) (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)).le

private theorem time_pos {R t : ℝ} (ht : t ∈ Ioi (R ^ 2)) : 0 < t := (sq_nonneg R).trans_lt ht

end Periodisation

open Periodisation

/-- **Row sums** (`Phi44Eps.KernelRowSums.Stmt`, lines 179, 758, 1115). -/
theorem kernelRowSums : Phi44Eps.KernelRowSums.Stmt := by
  intro ε hε
  have hε0 : 0 ≤ ε := hε.1
  have hε1 : ε < 1 := by linarith [hε.2]
  have hc := subordConst_nonneg hε0 hε1
  refine ⟨hasSum_kineticKernel hε0 hε1, fun x hx => ?_, fun R hR => ⟨fun x => ?_, (cutKernelMass ε hε0 hε1 R hR).2.1⟩,
    fun N _ => ⟨sum_torusKineticKernel N hε0, fun R hR => ⟨fun x => ?_, sum_torusCutKernel N hε0 hε1 hR⟩⟩⟩
  · obtain ⟨hi, he⟩ := kineticSubordination ε hε0 hε1 x
    simp only [hx, ite_false, zero_sub, neg_mul] at hi he
    refine ⟨by simpa only [Pi.neg_def, neg_neg] using hi.neg, ?_⟩
    rw [he, integral_neg, mul_neg, neg_neg]
  · exact mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Kernels.heatKernel_nonneg (time_pos ht).le x) (Real.rpow_nonneg (time_pos ht).le _))
  · exact mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Kernels.torusHeatKernel_nonneg N (time_pos ht).le x) (Real.rpow_nonneg (time_pos ht).le _))

end Phi44Eps.Proofs
