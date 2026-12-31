module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianAverage
public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
import Phi44Eps.Proofs.Foundations.Reversible.Flow.CompactEvolution
import Phi44Eps.Proofs.Foundations.Reversible.Flow.TestApproximation
import Phi44Eps.Proofs.Foundations.Reversible.Flow.Cutoff
import Phi44Eps.Proofs.Foundations.Reversible.Flow.GeneratorForm
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The scalar weak evolution on bounded `C¹` tests

The generator identity for compact tests extends to bounded tests with bounded gradient by smooth
approximation and cutoff. No bound on `∇ Ψ` at infinity enters.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped Gradient NNReal Topology ContDiff

namespace Phi44Eps.Proofs.Reversible.Flow

open Energy

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
  (hZ : Integrable (fun x => Real.exp (-Ψ x)))

private theorem semigroupEnergy_continuous_time {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (ha : Continuous a)
    {A : ℝ} (hA : ∀ x, ‖a x‖ ≤ A)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : SemigroupC1b f) :
    Continuous (fun t : ℝ => ∫ x, ⟪a x, ∇ (gradientBrownianAverage Ψ hΨ K hess t.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂μ) := by
  obtain ⟨D, hD⟩ := hf.grad_bounded
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine continuous_iff_continuousAt.2 fun t => ?_
  let T := (t.toNNReal : ℝ) + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * (Real.exp (max K 0 * T) * D))
    (Eventually.of_forall fun s => (ha.inner
      (contDiff_gradient (gradientBrownianAverage_c1b Ψ hΨ K hess hf s.toNNReal).contDiff
        (m := 0) (by simp)).continuous).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · have hs : ∀ᶠ s in 𝓝 t, (s.toNNReal : ℝ) < T :=
      (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt
        (Iio_mem_nhds (by dsimp [T]; linarith))
    filter_upwards [hs] with s hs
    refine ae_of_all _ fun x => (abs_real_inner_le_norm _ _).trans ?_
    have hG := gradientBrownianAverage_gradient_norm_le Ψ hΨ K hess hf.contDiff hf.bounded hD s.toNNReal x
    refine mul_le_mul (hA x) (hG.trans (mul_le_mul_of_nonneg_right ?_ hD₀)) (norm_nonneg _) hA₀
    exact Real.exp_le_exp.mpr
      (mul_le_mul (le_max_left K 0) hs.le s.toNNReal.2 (le_max_right _ _))
  · exact ae_of_all _ fun x => tendsto_const_nhds.inner
      (((gradientBrownianAverage_gradient_continuous_time Ψ hΨ K hess hf x).comp
        continuous_real_toNNReal).tendsto t)

include hZ

private theorem semigroupWeakTest_limit {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f)
    (u : ℕ → EuclideanSpace ℝ ι → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n))
    {A D : ℝ} (hA : ∀ n x, ‖u n x‖ ≤ A) (hD : ∀ n x, ‖∇ (u n) x‖ ≤ D)
    (hval : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)))
    (hgrad : ∀ x, Tendsto (fun n => ∇ (u n) x) atTop (𝓝 (∇ g x))) (t : ℝ≥0)
    (he : ∀ n,
      (∫ x, u n x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) -
        (∫ x, u n x * f x ∂gibbs Ψ) =
          ∫ s in 0..(t : ℝ), -(∫ x, ⟪∇ (u n) x,
            ∇ (gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂gibbs Ψ)) :
    (∫ x, g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) -
      (∫ x, g x * f x ∂gibbs Ψ) =
        ∫ s in 0..(t : ℝ), -(∫ x, ⟪∇ g x,
          ∇ (gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂gibbs Ψ) := by
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let P (s : ℝ≥0) := gradientBrownianAverage Ψ hΨ K hess s f hf.gradientBrownian_integrable
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨L, hL⟩ := hf.grad_bounded
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 0)
  have hPair {v : EuclideanSpace ℝ ι → ℝ} (hv : Measurable v) (hvC : ∀ x, ‖v x‖ ≤ C) :
      Tendsto (fun n => ∫ x, u n x * v x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => A * C)
      (fun n => ((hu n).continuous.measurable.mul hv).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul (hA n x) (hvC x) (norm_nonneg _) ((norm_nonneg _).trans (hA n x)))
      (ae_of_all _ fun x => (hval x).mul_const (v x))
  have hl := (hPair (gradientBrownianAverage_measurable Ψ hΨ K hess hf.contDiff.continuous.measurable t
    hf.gradientBrownian_integrable)
    (gradientBrownianAverage_norm_le Ψ hΨ K hess hf.contDiff.continuous.measurable hC t)).sub
      (hPair hf.contDiff.continuous.measurable hC)
  let M := Real.exp (max K 0 * (t : ℝ)) * L
  have hP (s : ℝ≥0) (hs : s ≤ t) (x : EuclideanSpace ℝ ι) : ‖∇ (P s) x‖ ≤ M :=
    (gradientBrownianAverage_gradient_norm_le Ψ hΨ K hess hf.contDiff hf.bounded hL s x).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_left K 0) hs s.2 (le_max_right _ _))) hL₀)
  have hG (n : ℕ) := (contDiff_gradient (hu n) (m := 0) (by simp)).continuous
  have hPG (s : ℝ≥0) := (contDiff_gradient (gradientBrownianAverage_c1b Ψ hΨ K hess hf s).contDiff
    (m := 0) (by simp)).continuous
  have hinner (s : ℝ≥0) (hs : s ≤ t) :
      Tendsto (fun n => ∫ x, ⟪∇ (u n) x, ∇ (P s) x⟫_ℝ ∂μ) atTop
        (𝓝 (∫ x, ⟪∇ g x, ∇ (P s) x⟫_ℝ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => D * M)
      (fun n => ((hG n).inner (hPG s)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hD n x) (hP s hs x) (norm_nonneg _) hD₀))
      (ae_of_all _ fun x => (hgrad x).inner tendsto_const_nhds)
  have hr : Tendsto (fun n => ∫ s in 0..(t : ℝ),
      -(∫ x, ⟪∇ (u n) x, ∇ (P s.toNNReal) x⟫_ℝ ∂μ)) atTop
        (𝓝 (∫ s in 0..(t : ℝ), -(∫ x, ⟪∇ g x, ∇ (P s.toNNReal) x⟫_ℝ ∂μ))) := by
    have hI (F : ℝ → ℝ) : (∫ s in 0..(t : ℝ), F s) = ∫ s in Ioc 0 (t : ℝ), F s :=
      intervalIntegral.integral_of_le t.2
    simp_rw [hI]
    refine tendsto_integral_of_dominated_convergence (fun _ => D * M)
      (fun n => (semigroupEnergy_continuous_time Ψ hΨ K hess (μ := μ) (hG n) (hD n) hf).neg.aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · apply (ae_restrict_iff' measurableSet_Ioc).2
      refine ae_of_all _ fun s hs => ?_
      have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [norm_neg]
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun x =>
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (hD n x) (hP _ hs' x) (norm_nonneg _) hD₀)))
    · apply (ae_restrict_iff' measurableSet_Ioc).2
      exact ae_of_all _ fun s hs => (hinner _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).neg
  exact tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall he)

private theorem semigroupBrownian_compact_c1_evolution {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (t : ℝ≥0) :
    (∫ x, g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) -
      (∫ x, g x * f x ∂gibbs Ψ) =
        ∫ s in 0..(t : ℝ), -(∫ x, ⟪∇ g x,
          ∇ (gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂gibbs Ψ) := by
  have hg' := semigroupC1b_of_compact hg hgc
  obtain ⟨A, hA⟩ := hg'.bounded
  obtain ⟨D, hD⟩ := hg'.grad_bounded
  obtain ⟨u, huc, hub, huv, hug⟩ := semigroupApprox_compact_c1 hg hgc hA hD
  refine semigroupWeakTest_limit Ψ hΨ K hess hZ hf u
    (fun n => (huc n).1.of_le (by simp)) (fun n x => (hub n x).1) (fun n x => (hub n x).2)
    huv hug t fun n => ?_
  have hu₂ : ContDiff ℝ 2 (u n) := (huc n).1.of_le (by simp)
  rw [semigroupBrownian_compact_evolution Ψ hΨ K hess hf hu₂ (huc n).2]
  apply intervalIntegral.integral_congr
  intro s _
  have hs := gradientBrownianAverage_c1b Ψ hΨ K hess hf s.toNNReal
  have he := (conditionalDerivativeFlow_generatorForm (hΨ.of_le (by norm_num)) hZ
    hu₂ hs.contDiff (huc n).2).2.2
  calc
    _ = ∫ x, gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable x * generator Ψ (u n) x ∂gibbs Ψ :=
      integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    _ = _ := he
    _ = _ := congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))

/-- The Brownian orbit paired against a bounded `C¹` test satisfies the
integrated scalar Dirichlet form equation. -/
theorem semigroupBrownian_paired_evolution {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : SemigroupC1b g) (t : ℝ≥0) :
    (∫ x, g x * gradientBrownianAverage Ψ hΨ K hess t f hf.gradientBrownian_integrable x ∂gibbs Ψ) -
      (∫ x, g x * f x ∂gibbs Ψ) =
        ∫ s in 0..(t : ℝ), -(∫ x, ⟪∇ g x,
          ∇ (gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂gibbs Ψ) := by
  obtain ⟨χ, hχc, hχb, ⟨L, hL₀, hL⟩, hχ⟩ := semigroupCompactCutoffs (E := EuclideanSpace ℝ ι)
  obtain ⟨A, hA⟩ := hg.bounded
  obtain ⟨D, hD⟩ := hg.grad_bounded
  let u (n : ℕ) (x : EuclideanSpace ℝ ι) := χ n x * g x
  have huc (n : ℕ) : ContDiff ℝ 1 (u n) := ((hχc n).1.of_le (by simp)).mul hg.contDiff
  have hcs (n : ℕ) : HasCompactSupport (u n) := (hχc n).2.mul_right
  have huv (n : ℕ) (x : EuclideanSpace ℝ ι) : ‖u n x‖ ≤ A := by
    rw [show u n x = χ n x * g x from rfl, norm_mul, Real.norm_of_nonneg (hχb n x).1]
    exact (mul_le_mul (hχb n x).2 (hA x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hug (n : ℕ) (x : EuclideanSpace ℝ ι) : ‖∇ (u n) x‖ ≤ D + A * L := by
    change ‖∇ (fun y => χ n y * g y) x‖ ≤ _
    rw [semigroupGradient_product ((hχc n).1.differentiable (by simp))
      (hg.contDiff.differentiable (by simp))]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hχb n x).1]
      exact (mul_le_mul (hχb n x).2 (hD x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_smul]
      exact mul_le_mul (hA x) (hL n x) (norm_nonneg _) ((norm_nonneg _).trans (hA x))
  have he (x : EuclideanSpace ℝ ι) : ∀ᶠ n in atTop, u n =ᶠ[𝓝 x] g := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [hχ n x (hN.trans_le ((Nat.cast_le.mpr hn).trans
      (le_add_of_nonneg_right zero_le_one)))] with y hy
    simp only [u, hy, one_mul]
  refine semigroupWeakTest_limit Ψ hΨ K hess hZ hf u huc huv hug ?_ ?_ t
    (fun n => semigroupBrownian_compact_c1_evolution Ψ hΨ K hess hZ hf (huc n) (hcs n) t)
  · exact fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hn => hn.eq_of_nhds.symm)
  · intro x
    refine tendsto_const_nhds.congr' ((he x).mono fun _ hn => ?_)
    rw [← (toDual ℝ _).injective.eq_iff, toDual_gradient, toDual_gradient]
    exact hn.fderiv_eq.symm

theorem semigroupBrownian_paired_derivative {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : SemigroupC1b f) (hg : SemigroupC1b g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ x, g x * gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable x
        ∂gibbs Ψ)
      (-(∫ x, ⟪∇ g x, ∇ (gradientBrownianAverage Ψ hΨ K hess t.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ
        ∂gibbs Ψ)) t := by
  let μ := gibbs Ψ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let J (s : ℝ) := -(∫ x, ⟪∇ g x,
    ∇ (gradientBrownianAverage Ψ hΨ K hess s.toNNReal f hf.gradientBrownian_integrable) x⟫_ℝ ∂μ)
  obtain ⟨A, hA⟩ := hg.grad_bounded
  have hc : Continuous J := (semigroupEnergy_continuous_time Ψ hΨ K hess
    (contDiff_gradient hg.contDiff (m := 0) (by simp)).continuous hA hf).neg
  have hh := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
      (∫ x, g x * f x ∂μ)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have he := semigroupBrownian_paired_evolution Ψ hΨ K hess hZ hf hg s.toNNReal
  rw [Real.coe_toNNReal _ (le_of_lt (show 0 < s from hs))] at he
  change _ - (∫ x, g x * f x ∂μ) = ∫ r in 0..s, J r at he
  exact eq_add_of_sub_eq he

end Phi44Eps.Proofs.Reversible.Flow
