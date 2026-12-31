module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# The law of a centred Gaussian process is determined by its covariance

Two centred Gaussian processes on a set of sites with the same covariance have the same law on the product space (`map_eq_of_covariance`). For finite sets this is the uniqueness of a Gaussian law on a Euclidean space; the proof is that of
the private lemma in `S9/ChainExists/PairLaw`, without a positive semidefinite matrix.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs.ObsSize

private theorem finite_eq {X Ω Ω' : Type} [Fintype X] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {Z : Ω → X → ℝ} {W : Ω' → X → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (gZ : IsGaussianProcess (fun x ω => Z ω x) P) (gW : IsGaussianProcess (fun x ω => W ω x) Q)
    (h0 : ∀ x, ∫ ω, Z ω x ∂P = 0) (h0' : ∀ x, ∫ ω, W ω x ∂Q = 0) (hc : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; P] = cov[fun ω => W ω x, fun ω => W ω y; Q]) :
    P.map Z = Q.map W := by
  classical
  have hP := gZ.isProbabilityMeasure
  have hQ := gW.isProbabilityMeasure
  let L : (↥(Finset.univ : Finset X) → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(Finset.univ : Finset X) => ℝ) ⟨x, Finset.mem_univ x⟩
  have lZ : HasGaussianLaw (fun ω => WithLp.toLp 2 (Z ω)) P := (gZ.hasGaussianLaw Finset.univ).map L
  have lW : HasGaussianLaw (fun ω => WithLp.toLp 2 (W ω)) Q := (gW.hasGaussianLaw Finset.univ).map L
  have mZ : Measurable fun ω => WithLp.toLp 2 (Z ω) := (WithLp.measurable_toLp 2 _).comp hZ
  have mW : Measurable fun ω => WithLp.toLp 2 (W ω) := (WithLp.measurable_toLp 2 _).comp hW
  have key : P.map (fun ω => WithLp.toLp 2 (Z ω)) = Q.map fun ω => WithLp.toLp 2 (W ω) := by
    have iZ := lZ.isGaussian_map
    have iW := lW.isGaussian_map
    refine IsGaussian.ext ?_ ?_
    · rw [integral_map mZ.aemeasurable (by fun_prop), integral_map mW.aemeasurable (by fun_prop)]
      ext x
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm (μ := P) (φ := fun ω => WithLp.toLp 2 (Z ω)) (lZ.memLp_two.integrable one_le_two)
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm (μ := Q) (φ := fun ω => WithLp.toLp 2 (W ω)) (lW.memLp_two.integrable one_le_two)
      exact h1.symm.trans ((h0 x).trans ((h0' x).symm.trans h2))
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun X ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_pi (X := fun x ω => Z ω x) fun x => (gZ.hasGaussianLaw_eval x).memLp_two,
        covarianceBilin_apply_pi (X := fun x ω => W ω x) fun x => (gW.hasGaussianLaw_eval x).memLp_two]
      simp only [hc]
  have h := congrArg (Measure.map WithLp.ofLp) key
  rwa [Measure.map_map (WithLp.measurable_ofLp 2 _) mZ, Measure.map_map (WithLp.measurable_ofLp 2 _) mW] at h

/-- Two centred Gaussian processes with the same covariance have the same law. -/
theorem map_eq_of_covariance {X Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {Z : Ω → X → ℝ} {W : Ω' → X → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (gZ : IsGaussianProcess (fun x ω => Z ω x) P) (gW : IsGaussianProcess (fun x ω => W ω x) Q)
    (h0 : ∀ x, ∫ ω, Z ω x ∂P = 0) (h0' : ∀ x, ∫ ω, W ω x ∂Q = 0) (hc : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; P] = cov[fun ω => W ω x, fun ω => W ω y; Q]) :
    P.map Z = Q.map W := by
  have hP := gZ.isProbabilityMeasure
  have hQ := gW.isProbabilityMeasure
  have iP := Measure.isFiniteMeasure_map P Z
  have iQ := Measure.isFiniteMeasure_map Q W
  refine IsProjectiveLimit.unique (P := fun I : Finset X => (Q.map W).map I.restrict) (fun I => ?_) fun _ => rfl
  beta_reduce
  rw [Measure.map_map (Finset.measurable_restrict I) hZ, Measure.map_map (Finset.measurable_restrict I) hW]
  exact finite_eq ((Finset.measurable_restrict I).comp hZ) ((Finset.measurable_restrict I).comp hW) (gZ.comp_right fun x : I => (x : X)) (gW.comp_right fun x : I => (x : X))
    (fun x => h0 x) (fun x => h0' x) fun x y => hc x y

end Phi44Eps.Proofs.ObsSize
