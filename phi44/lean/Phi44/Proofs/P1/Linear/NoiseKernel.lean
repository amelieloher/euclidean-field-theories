module

public import Phi44.Proofs.P1.Linear.Regularizer
import Phi44.Proofs.P1.Linear.HilbertRealization
public import Phi44.Proofs.P1.Linear.NoiseTime
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Square-summable continuum noise tests
-/

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace Phi44.Proofs.Linear

private noncomputable def spatialBound : ℝ := reconstructEval_norm_le.choose

private theorem spatialBound_nonneg : 0 ≤ spatialBound := reconstructEval_norm_le.choose_spec.1

private theorem spatialBound_le (x : Space) :
    ‖reconstructEval x‖ ≤ spatialBound * polyWeightInv x := reconstructEval_norm_le.choose_spec.2 x

/-- The spatial reconstruction, viewed in (L²). -/
public noncomputable def reconstructedLp :
    RegularizedFrequency →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
  kernelOperator reconstructEval (fun u => (reconstructEval_measurable u).aestronglyMeasurable)
    (polyWeightInv_memLp.const_smul spatialBound) (ae_of_all _ fun x => by
      exact (spatialBound_le x).trans (le_abs_self _))

private theorem reconstructedLp_ae (u : RegularizedFrequency) :
    reconstructedLp u =ᵐ[volume] fun x => reconstructEval x u :=
  kernelOperator_ae reconstructEval _ _ _ u

public theorem reconstructedLp_summable {ι : Type*} (b : HilbertBasis ι ℝ RegularizedFrequency) :
    Summable fun i => ‖reconstructedLp (b i)‖ ^ 2 :=
  kernelOperator_summable b reconstructEval _ _ _

private noncomputable def bridgeKernel (u : ℝ) (p : ℝ × Space) : RegularizedFrequency →L[ℝ] ℝ :=
  bridgeTimeTest u p.1 • reconstructEval p.2

private theorem bridgeKernel_measurable (u : ℝ) (f : RegularizedFrequency) :
    Measurable (fun p => bridgeKernel u p f) :=
  ((bridgeTimeTest_measurable u).comp measurable_fst).mul
    ((reconstructEval_measurable f).comp measurable_snd)

private noncomputable def bridgeMajorant (u : ℝ) (p : ℝ × Space) : ℝ :=
  bridgeTimeTest u p.1 * (spatialBound * polyWeightInv p.2)

private theorem bridgeMajorant_memLp (u : ℝ) :
    MemLp (bridgeMajorant u) 2 continuumNoiseIntensity := by
  have hm : Measurable (bridgeMajorant u) := by
    exact ((bridgeTimeTest_measurable u).comp measurable_fst).mul
      ((measurable_const.mul polyWeightInv_measurable).comp measurable_snd)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  change Integrable (fun p => (bridgeMajorant u p) ^ 2) (noiseTimeMeasure.prod volume)
  simpa only [bridgeMajorant, mul_pow, Pi.smul_apply, smul_eq_mul] using (bridgeTimeTest_memLp u).integrable_sq.mul_prod
    (polyWeightInv_memLp.const_smul spatialBound).integrable_sq

private theorem bridgeKernel_le (u : ℝ) (p : ℝ × Space) :
    ‖bridgeKernel u p‖ ≤ ‖bridgeMajorant u p‖ := by
  rw [bridgeKernel, norm_smul, bridgeMajorant, norm_mul]
  have h : 0 ≤ spatialBound * polyWeightInv p.2 :=
    mul_nonneg spatialBound_nonneg (polyWeightInv_nonneg _)
  rw [Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (spatialBound_le p.2) (norm_nonneg _)

/-- The compactified time test operator including spatial reconstruction. -/
public noncomputable def bridgeNoiseOperator (u : ℝ) :
    RegularizedFrequency →L[ℝ] Lp ℝ 2 continuumNoiseIntensity :=
  kernelOperator (bridgeKernel u) (fun f => (bridgeKernel_measurable u f).aestronglyMeasurable)
    (bridgeMajorant_memLp u) (ae_of_all _ (bridgeKernel_le u))

public theorem bridgeNoiseOperator_ae (u : ℝ) (f : RegularizedFrequency) :
    bridgeNoiseOperator u f =ᵐ[continuumNoiseIntensity]
      fun p => bridgeTimeTest u p.1 * reconstructEval p.2 f :=
  kernelOperator_ae (bridgeKernel u) _ _ _ f

public theorem bridgeNoiseOperator_summable {ι : Type*} (b : HilbertBasis ι ℝ RegularizedFrequency) (u : ℝ) :
    Summable fun i => ‖bridgeNoiseOperator u (b i)‖ ^ 2 :=
  kernelOperator_summable b (bridgeKernel u) _ _ _

private theorem norm_sq_integral {T : Type*} [MeasurableSpace T] {μ : Measure T} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ s, f s ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

public theorem bridgeNoiseOperator_increment {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (f : RegularizedFrequency) :
    ‖bridgeNoiseOperator u f - bridgeNoiseOperator v f‖ ^ 2 ≤ |u - v| * ‖reconstructedLp f‖ ^ 2 := by
  let _ : SigmaFinite noiseTimeMeasure := by unfold noiseTimeMeasure; infer_instance
  rw [norm_sq_integral, norm_sq_integral]
  have h₁ : (fun p => (bridgeNoiseOperator u f - bridgeNoiseOperator v f) p ^ 2) =ᵐ[continuumNoiseIntensity]
      fun p => (bridgeTimeTest u p.1 - bridgeTimeTest v p.1) ^ 2 * (reconstructEval p.2 f) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (bridgeNoiseOperator u f) (bridgeNoiseOperator v f),
      bridgeNoiseOperator_ae u f, bridgeNoiseOperator_ae v f] with p hsub hU hV
    rw [hsub, Pi.sub_apply, hU, hV, ← sub_mul, mul_pow]
  rw [integral_congr_ae h₁]
  change (∫ p, (bridgeTimeTest u p.1 - bridgeTimeTest v p.1) ^ 2 * (reconstructEval p.2 f) ^ 2
    ∂noiseTimeMeasure.prod volume) ≤ _
  have he : (∫ x, reconstructEval x f ^ 2) = ∫ x, reconstructedLp f x ^ 2 :=
    integral_congr_ae ((reconstructedLp_ae f).fun_comp (fun x => x ^ 2)).symm
  rw [integral_prod_mul (μ := noiseTimeMeasure) (ν := (volume : Measure Space))
    (fun s => (bridgeTimeTest u s - bridgeTimeTest v s) ^ 2)
    (fun x => reconstructEval x f ^ 2), he]
  exact mul_le_mul_of_nonneg_right (bridgeTimeTest_increment hu hv) (integral_nonneg (fun _ => sq_nonneg _))

end Phi44.Proofs.Linear
