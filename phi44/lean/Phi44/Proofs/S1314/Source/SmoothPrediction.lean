module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S12.CBound.Norm
import Phi44.Proofs.S12.EChain.Weak
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The smooth representative of (S5) is a test in the weak form
domain, with the same squared-norm bounds. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

/-- Finite squared norm of the classical gradient upgrades the
smooth representative to a weak form-domain test. -/
public theorem smooth_prediction_weakGrad {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : Continuous H) (hD : HasGibbsDensity H) {U V : TorusField N → ℂ}
    (hU : ContDiff ℝ 3 U) (hUV : U =ᵐ[gibbsLaw H] V) {a : ℝ} (ha : 0 ≤ a)
    (hV : sqNorm (gibbsLaw H) V ≤ ENNReal.ofReal (a ^ 2))
    (hG : sqNormField (gibbsLaw H) (classicalGrad U) ≤ ENNReal.ofReal (a ^ 2)) :
    IsWeakGrad (gibbsLaw H) U (classicalGrad U) ∧
      Real.sqrt (sqNorm (gibbsLaw H) U).toReal ≤ a ∧
      (sqNormField (gibbsLaw H) (classicalGrad U)).toReal ≤ a ^ 2 := by
  let μ := gibbsLaw H
  have he : sqNorm μ U = sqNorm μ V :=
    lintegral_congr_ae (hUV.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h)
  have hU₀ : sqNorm μ U ≤ ENNReal.ofReal (a ^ 2) := he.trans_le hV
  have hUL := CBound.memLp_of_sqNorm hU.continuous.aestronglyMeasurable (hU₀.trans_lt ENNReal.ofReal_lt_top)
  have hGL (i : TorusSite N) : MemLp (partialAt U i) 2 μ := by
    have hm : Measurable (partialAt U i) := measurable_fderiv_apply_const ℝ U (Pi.single i 1)
    have h : sqNorm μ (partialAt U i) ≤ sqNormField μ (classicalGrad U) :=
      lintegral_mono fun φ => Finset.single_le_sum (f := fun x => ‖classicalGrad U φ x‖ₑ ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    exact CBound.memLp_of_sqNorm hm.aestronglyMeasurable ((h.trans hG).trans_lt ENNReal.ofReal_lt_top)
  have hUa := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU₀
  have hGa := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hUa hGa
  exact ⟨EChain.classicalIsWeak hH hD (hU.differentiable (by norm_num)) hUL hGL,
    (Real.sqrt_le_sqrt hUa).trans_eq (Real.sqrt_sq ha), hGa⟩

end Phi44.Proofs.Source
