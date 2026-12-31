module

public import KPZ.Defs.Noise
public import KPZ.Proofs.Foundations.Noise.Limit
import KPZ.Proofs.Foundations.Noise.PointwiseConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measurable evaluation of a noise configuration

The series limit in the coordinates of a dense orthonormal system gives a
jointly measurable evaluation. For each fixed test function it agrees almost
surely with the original white noise.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.JointLaws

variable {l : ℝ≥0∞}

/-- Evaluation by the series of noise coordinates, with zero on divergent sequences. -/
@[expose] def evalConfig (e : ℕ → NoiseSpace l) (h : NoiseSpace l) (c : NoiseSpace l → ℝ) : ℝ :=
  Noise.seriesVersion e (fun j c => c (e j)) h c

theorem measurable_evalConfig (e : ℕ → NoiseSpace l) :
    Measurable (Function.uncurry (evalConfig e)) :=
  Noise.measurable_seriesVersion e (fun j => measurable_pi_apply (e j))

theorem evalConfig_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {e : ℕ → NoiseSpace l} (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) (h : NoiseSpace l) :
    (fun ω => evalConfig e h (fun k => ξ k ω)) =ᵐ[P] ξ h := by
  filter_upwards [Noise.ae_tendsto_seriesPartial_of_hasSum hξ
    (Noise.orthogonal_of_orthonormal_nonzero he) (Noise.hasSum_inner_smul_of_dense he hd h)]
    with ω hω
  exact Noise.seriesVersion_eq hω

/-- A countable dense orthogonal system for the noise space, allowing zero entries. -/
theorem exists_noiseExpansion (l : ℝ≥0∞) :
    ∃ e : ℕ → NoiseSpace l, Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i) ∧
      (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤ := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SeparableSpace (NoiseSpace l) := by
    change SeparableSpace (Lp ℝ 2 (spaceTimeMeasure l))
    let : SecondCountableTopology (Lp ℝ 2 (spaceTimeMeasure l)) := Lp.SecondCountableTopology
    exact SecondCountableTopology.to_separableSpace
  exact Noise.exists_dense_orthonormal_nonzero

end KPZ.Foundations.JointLaws
