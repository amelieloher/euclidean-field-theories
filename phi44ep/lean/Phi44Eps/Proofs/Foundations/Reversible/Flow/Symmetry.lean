module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
import Phi44Eps.Proofs.Foundations.Reversible.Flow.WeakEvolution
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetry of the Brownian semigroup on bounded tests

Symmetry follows by pairing a forward orbit and a backward orbit: the two derivatives are the same pairing in
the Gibbs form.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter ContinuousLinearMap
open scoped Gradient NNReal Topology

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
  (hZ : Integrable (fun x => Real.exp (-Ψ x)))

private theorem semigroupCrossEnergy_continuous {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {f g : EuclideanSpace ℝ ι → ℝ} (hf : SemigroupC1b f) (hg : SemigroupC1b g) :
    Continuous (fun p : ℝ × ℝ => ∫ x, ⟪∇ (gradientBrownianAverage Ψ hΨ K hess p.1.toNNReal f hf.gradientBrownian_integrable) x,
      ∇ (gradientBrownianAverage Ψ hΨ K hess p.2.toNNReal g hg.gradientBrownian_integrable) x⟫_ℝ ∂μ) := by
  obtain ⟨Df, hDf⟩ := hf.grad_bounded
  obtain ⟨Dg, hDg⟩ := hg.grad_bounded
  let P {f : EuclideanSpace ℝ ι → ℝ} (h : SemigroupC1b f) (s : ℝ) :=
    gradientBrownianAverage Ψ hΨ K hess s.toNNReal f h.gradientBrownian_integrable
  refine continuous_iff_continuousAt.2 fun p => ?_
  let T (s : ℝ) := (s.toNNReal : ℝ) + 1
  let C (s : ℝ) := Real.exp (max K 0 * T s)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C p.1 * Df) * (C p.2 * Dg))
    (Eventually.of_forall fun s =>
      ((contDiff_gradient (gradientBrownianAverage_c1b Ψ hΨ K hess hf s.1.toNNReal).contDiff
        (m := 0) (by simp)).continuous.inner
      (contDiff_gradient (gradientBrownianAverage_c1b Ψ hΨ K hess hg s.2.toNNReal).contDiff
        (m := 0) (by simp)).continuous).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · have hcont : Continuous (fun s : ℝ => (s.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    have h₁ : ∀ᶠ s in 𝓝 p, (s.1.toNNReal : ℝ) < T p.1 :=
      (hcont.comp continuous_fst).continuousAt (Iio_mem_nhds (by dsimp [T]; linarith))
    have h₂ : ∀ᶠ s in 𝓝 p, (s.2.toNNReal : ℝ) < T p.2 :=
      (hcont.comp continuous_snd).continuousAt (Iio_mem_nhds (by dsimp [T]; linarith))
    filter_upwards [h₁, h₂] with s h₁ h₂
    have he (r u : ℝ) (h : (r.toNNReal : ℝ) < T u) :
        Real.exp (K * (r.toNNReal : ℝ)) ≤ C u :=
      Real.exp_le_exp.mpr (mul_le_mul (le_max_left K 0) h.le r.toNNReal.2 (le_max_right _ _))
    exact ae_of_all _ fun x => (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((gradientBrownianAverage_gradient_norm_le Ψ hΨ K hess hf.contDiff hf.bounded hDf _ x).trans
        (mul_le_mul_of_nonneg_right (he _ _ h₁) ((norm_nonneg _).trans (hDf x))))
      ((gradientBrownianAverage_gradient_norm_le Ψ hΨ K hess hg.contDiff hg.bounded hDg _ x).trans
        (mul_le_mul_of_nonneg_right (he _ _ h₂) ((norm_nonneg _).trans (hDg x))))
      (norm_nonneg _) (by exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (hDf x))))
  · refine ae_of_all _ fun x => ?_
    have h (u : EuclideanSpace ℝ ι → ℝ) (hu : SemigroupC1b u) :
        Continuous (fun s => ∇ (P hu s) x) :=
      (gradientBrownianAverage_gradient_continuous_time Ψ hΨ K hess hu x).comp continuous_real_toNNReal
    exact (((h f hf).comp continuous_fst).inner ((h g hg).comp continuous_snd)).continuousAt

include hZ

/-- Symmetry of the Gibbs pairing on bounded `C¹` tests. -/
theorem semigroupBrownian_symmetric_c1 {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : SemigroupC1b g) (t : ℝ≥0) :
    (∫ x, g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) =
      ∫ x, f x * gradientBrownianAverage Ψ hΨ K hess t g hg.gradientBrownian_integrable x ∂gibbs Ψ := by
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let P {u : EuclideanSpace ℝ ι → ℝ} (h : SemigroupC1b u) (s : ℝ) :=
    gradientBrownianAverage Ψ hΨ K hess s.toNNReal u h.gradientBrownian_integrable
  let H (s r : ℝ) := ∫ x, P hf s x * P hg r x ∂μ
  let J (s r : ℝ) := -(∫ x, ⟪∇ (P hf s) x, ∇ (P hg r) x⟫_ℝ ∂μ)
  let F (s : ℝ) := H s ((t : ℝ) - s)
  have hcJ : Continuous (Function.uncurry J) :=
    (semigroupCrossEnergy_continuous Ψ hΨ K hess (μ := μ) hf hg).neg
  have hc : Continuous F := by
    obtain ⟨C, hC⟩ := hf.bounded
    obtain ⟨D, hD⟩ := hg.bounded
    refine continuous_iff_continuousAt.2 fun s =>
      tendsto_integral_filter_of_dominated_convergence (fun _ => C * D)
        (Eventually.of_forall fun r => ((gradientBrownianAverage_measurable Ψ hΨ K hess
          hf.contDiff.continuous.measurable r.toNNReal hf.gradientBrownian_integrable).mul (gradientBrownianAverage_measurable Ψ hΨ K hess
          hg.contDiff.continuous.measurable ((t : ℝ) - r).toNNReal hg.gradientBrownian_integrable)).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
    · change ‖P hf r x * P hg ((t : ℝ) - r) x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (gradientBrownianAverage_norm_le Ψ hΨ K hess hf.contDiff.continuous.measurable hC _ _)
        (gradientBrownianAverage_norm_le Ψ hΨ K hess hg.contDiff.continuous.measurable hD _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hC x))
    · have h (u : EuclideanSpace ℝ ι → ℝ) (hu : SemigroupC1b u) :
          Continuous (fun r => P hu r x) := by
        obtain ⟨B, hB⟩ := hu.bounded
        exact (gradientBrownianAverage_continuous_time Ψ hΨ K hess hu.contDiff.continuous
          hB x).comp continuous_real_toNNReal
      exact ((h f hf).mul ((h g hg).comp (continuous_const.sub continuous_id))).continuousAt
  have hd₁ (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun s => H s p.2) (J p.1 p.2) p.1 := by
    have hh := semigroupBrownian_paired_derivative Ψ hΨ K hess hZ hf
      (gradientBrownianAverage_c1b Ψ hΨ K hess hg p.2.toNNReal) hp
    simpa only [H, J, P, mul_comm, real_inner_comm] using hh
  have hd₂ (p : ℝ × ℝ) (hp : 0 < p.2) :
      HasDerivAt (H p.1) (J p.1 p.2) p.2 :=
    semigroupBrownian_paired_derivative Ψ hΨ K hess hZ hg
      (gradientBrownianAverage_c1b Ψ hΨ K hess hf p.1.toNNReal) hp
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (t : ℝ)) : HasDerivAt F 0 s := by
    let p : ℝ × ℝ := (s, (t : ℝ) - s)
    let L (a b : ℝ) : ℝ →L[ℝ] ℝ := toSpanSingleton ℝ (J a b)
    have hL : Continuous (Function.uncurry L) := (toSpanSingletonLIE ℝ ℝ).continuous.comp hcJ
    have he₁ : ∀ᶠ v : ℝ × ℝ in 𝓝 p, 0 < v.1 :=
      continuous_fst.continuousAt (Ioi_mem_nhds hs.1)
    have he₂ : ∀ᶠ v : ℝ × ℝ in 𝓝 p, 0 < v.2 :=
      continuous_snd.continuousAt (Ioi_mem_nhds (sub_pos.mpr hs.2))
    have hder := hasStrictFDerivAt_uncurry_coprod (f := H) (f₁ := L) (f₂ := L)
      (he₁.mono fun v hv => (hd₁ v hv).hasFDerivAt)
      (he₂.mono fun v hv => (hd₂ v hv).hasFDerivAt)
      hL.continuousAt hL.continuousAt
    have hh : HasDerivAt (fun r : ℝ => (r, (t : ℝ) - r)) (1, -1) s := by
      simpa only [id_eq, zero_sub, Pi.sub_apply] using
        (hasDerivAt_id s).prodMk ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s))
    have hh' := hder.hasFDerivAt.comp_hasDerivAt s hh
    change HasDerivAt F
        (L s ((t : ℝ) - s) 1 + L s ((t : ℝ) - s) (-1)) s at hh'
    simpa only [L, toSpanSingleton_apply, one_smul, neg_one_smul, add_neg_cancel] using hh'

  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2 hc.continuousOn hd
    (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at h
  have he : F (t : ℝ) = F 0 := sub_eq_zero.mp h.symm
  have hzero {u : EuclideanSpace ℝ ι → ℝ} (hu : SemigroupC1b u) : P hu 0 = u := by
    exact (congrArg (fun s : ℝ≥0 => gradientBrownianAverage Ψ hΨ K hess s u
      hu.gradientBrownian_integrable) Real.toNNReal_zero).trans
      (gradientBrownianAverage_zero Ψ hΨ K hess hu.contDiff.continuous.measurable
        hu.gradientBrownian_integrable)
  have ht {u : EuclideanSpace ℝ ι → ℝ} (hu : SemigroupC1b u) : P hu (t : ℝ) =
      gradientBrownianAverage Ψ hΨ K hess t u hu.gradientBrownian_integrable :=
    congrArg (fun s : ℝ≥0 => gradientBrownianAverage Ψ hΨ K hess s u
      hu.gradientBrownian_integrable) Real.toNNReal_coe
  simp only [F, H, sub_self, sub_zero, hzero hf, hzero hg, ht] at he
  simpa only [mul_comm] using he

end Phi44Eps.Proofs.Reversible.Flow
