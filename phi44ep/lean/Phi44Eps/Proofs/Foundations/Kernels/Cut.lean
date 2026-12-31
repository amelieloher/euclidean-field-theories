module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The cutoff kernel `D_R`

The target is `cutKernelMass` (`paper/phi44eps.tex`, e.DR, line 179, and line 201): the time integral converges, the mass is `d_R = R^{-α}/Γ(1-α/2)`, and
`-R ∂_R D_R = α d_R K_R`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Kernels

private theorem integrableOn_heat {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : 0 < a) (x : Site) :
    IntegrableOn (fun t => heatKernel t x * t ^ (-1 - β)) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha)
    ((continuous_heatKernel x).measurable.mul (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - β) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg ht0.le x) hp)]
  exact mul_le_of_le_one_left hp (heatKernel_le_one ht0.le x)

/-- The total mass of the time integrals. -/
private theorem hasSum_integral_heat {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : 0 < a) :
    HasSum (fun x : Site => ∫ t in Ioi a, heatKernel t x * t ^ (-1 - β)) (a ^ (-β) / β) := by
  have hpow := integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha
  have hsum : ∀ᵐ t ∂volume.restrict (Ioi a), HasSum (fun x : Site => heatKernel t x * t ^ (-1 - β)) (t ^ (-1 - β)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => by
      have h := (hasSum_heatKernel (ha.trans ht).le).mul_right (t ^ (-1 - β))
      rwa [one_mul] at h)
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi a))
    (F := fun (x : Site) t => heatKernel t x * t ^ (-1 - β)) (f := fun t => t ^ (-1 - β))
    (fun x t => heatKernel t x * t ^ (-1 - β)) (fun x => (integrableOn_heat hβ ha x).aestronglyMeasurable)
    (fun x => (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => by
      have ht0 : 0 < t := ha.trans ht
      exact (Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg ht0.le x) (by positivity))).le))
    (hsum.mono fun t ht => ht.summable) (Integrable.congr hpow (hsum.mono fun t ht => ht.tsum_eq.symm)) hsum
  rw [integral_Ioi_rpow_of_lt (by linarith) ha, show -1 - β + 1 = -β by ring, neg_div_neg_eq] at h
  exact h

end Kernels

open Kernels

/-- **The mass and the derivative of `D_R`** (`Phi44Eps.CutKernelMass.Stmt`, lines 179, 201). -/
theorem cutKernelMass : Phi44Eps.CutKernelMass.Stmt := by
  intro ε hε hε1 R hR
  have hα : alphaExp ε = 2 * (alphaExp ε / 2) := by ring
  set β := alphaExp ε / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, alphaExp]; linarith
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hR2 : 0 < R ^ 2 := by positivity
  have hpow (γ : ℝ) : (R ^ 2) ^ γ = R ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  refine ⟨integrableOn_heat hβ hR2, ?_, fun x => ?_⟩
  · have h := (hasSum_integral_heat hβ hR2).mul_left (subordConst ε)
    have hm : subordConst ε * ((R ^ 2) ^ (-β) / β) = cutMass ε R := by
      rw [subordConst, cutMass, ← hβdef, hpow, hα, mul_neg]
      field_simp
    rw [hm] at h
    exact h
  · have hc : ContinuousOn (fun t => heatKernel t x * t ^ (-1 - β)) (Ioi 0) := fun t ht =>
      ((continuous_heatKernel x).continuousAt.mul (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))).continuousWithinAt
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by simpa using hasDerivAt_pow 2 R
    have h := HasDerivAt.comp (h := fun r : ℝ => r ^ 2) R
      (hasDerivAt_integral_Ioi hc (fun b hb => integrableOn_heat hβ hb x) hR2) hsq
    refine (h.const_mul (subordConst ε)).congr_deriv ?_
    have hp : (R ^ 2) ^ (-1 - β) = R ^ (-(2 * β)) / R ^ 2 := by
      rw [hpow, show 2 * (-1 - β) = -(2 * β) - (2 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hR.ne']
    rw [hp, subordConst, cutMass, smoothingKernel, ← hβdef, hα]
    field_simp

end Phi44Eps.Proofs
