module

public import KPZ.Statements.Foundations.Noise
import KPZ.Proofs.Foundations.Noise.UniformConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The regular version of white noise

The basis and the pointwise limit are fixed before the choice of a smooth family.
The almost sure event of locally uniform convergence may depend on that family.
-/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

public theorem regularVersion : RegularVersion.Stmt := by
  intro l Ω _ P _ ξ hξ
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SeparableSpace (NoiseSpace l) := by
    change SeparableSpace (Lp ℝ 2 (spaceTimeMeasure l))
    let : SecondCountableTopology (Lp ℝ 2 (spaceTimeMeasure l)) := Lp.SecondCountableTopology
    exact SecondCountableTopology.to_separableSpace
  obtain ⟨e, he, hd⟩ := Noise.exists_dense_orthonormal_nonzero (H := NoiseSpace l)
  let ξ' := Noise.seriesVersion e (ξ ∘ e)
  have heq (h : NoiseSpace l) : ξ' h =ᵐ[P] ξ h :=
    Noise.seriesVersion_ae_eq_of_hasSum hξ (Noise.orthogonal_of_orthonormal_nonzero he)
      (Noise.hasSum_inner_smul_of_dense he hd h)
  have hwhite : IsWhiteNoise l ξ' P := {
    measurable_uncurry := Noise.measurable_seriesVersion e (fun i => Noise.measurable_eval hξ (e i))
    isGaussianProcess := hξ.isGaussianProcess.congr (fun h => (heq h).symm)
    integral_eq_zero h := (integral_congr_ae (heq h)).trans (hξ.integral_eq_zero h)
    integral_mul h k := (integral_congr_ae ((heq h).mul (heq k))).trans (hξ.integral_mul h k) }
  refine ⟨ξ', ⟨hwhite, ?_⟩, heq⟩
  intro n g hg
  filter_upwards [Noise.ae_tendstoLocallyUniformly_seriesPartial hξ he hg] with ω hω
  apply hω.continuous
  have hcont (N : ℕ) : Continuous fun x => Noise.seriesPartial e (ξ ∘ e) N (g x) ω := by
    unfold Noise.seriesPartial
    exact continuous_finsetSum _ fun i _ =>
      ((innerSL ℝ (e i)).continuous.comp hg.continuous).mul continuous_const
  exact (Eventually.of_forall hcont).frequently

end KPZ.Foundations
