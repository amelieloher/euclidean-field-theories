module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The generator of a linear wave in the weak form, paper lines 4341 and 4355. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

/-- The classical generator of the wave represents its full Dirichlet form. -/
public theorem wave_weakGenerator (hH : ContDiff ℝ ∞ H) (hD : HasGibbsDensity H)
    (k : TorusSite N) (hk : MemLp (wave k) 2 (gibbsLaw H))
    (hscore : ∀ i, MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    IsWeakGenerator (gibbsLaw H) (wave k) (fun _ => waveCoeff k) (generator H (wave k)) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hsc (i : TorusSite N) : MemLp (fun φ => (sitePartial i H φ : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (hscore i)
  have hgen : generator H (wave k) = fun φ =>
      -(∑ i, (sitePartial i H φ : ℂ) * waveCoeff k i) :=
    funext (exports_generator_wave H k)
  refine ⟨S12Exist.waveWeakGrad hk, ?_, ?_⟩
  · rw [hgen]
    exact (memLp_finsetSum _ (fun i _ => (hsc i).mul_const _)).neg
  · intro ψ G hψ
    have hg (i : TorusSite N) :
        (∫ φ, conj (G φ i) ∂μ) = ∫ φ, conj (ψ φ) * (sitePartial i H φ : ℂ) ∂μ := by
      have hh := congrArg (conj : ℂ → ℂ) (S12Exist.meanGradient_eq_score hH hD hψ i (hscore i))
      unfold meanField l2Inner at hh
      rw [← integral_conj, ← integral_conj] at hh
      refine hh.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
      change conj (conj (sitePartial i H φ : ℂ) * ψ φ) =
        conj (ψ φ) * (sitePartial i H φ : ℂ)
      rw [map_mul, Complex.conj_conj, mul_comm]
    unfold l2InnerField l2Inner
    simp only [hgen, mul_neg, integral_neg, neg_neg, Finset.mul_sum]
    rw [integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc, integral_mul_const]
      exact congrArg (· * waveCoeff k i) (hg i)
    · intro i _
      simp only [← mul_assoc]
      exact ((hψ.1.star.integrable_mul (hsc i)).mul_const _)
    · exact fun i _ => ((hψ.2.1 i).star.integrable (by norm_num)).mul_const _

end Phi44.Proofs.S12Testing
