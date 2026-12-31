module

public import Phi44.Proofs.S12.Locality.Differentiate
import Phi44.Proofs.S12.Locality.FieldCutoffs
import Phi44.Proofs.S12.OneForm.Cutoff
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Removal of field cutoffs in the diagonal Green identity

Apply the compact-test identity with a cutoff times the component being
tested, then send the field cutoff to one. This is the form-domain
pairing used in (e.decay), paper line 4200.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal Green identity with a form-domain component as test. -/
public theorem locality_green_self {H : (ι → ℝ) → ℝ} {f : (ι → ℝ) → ℂ}
    (hd : HasGibbsDensity H) (hH : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ f)
    (hf₂ : MemLp f 2 (gibbsLaw H)) (hdf : ∀ i, MemLp (partialAt f i) 2 (gibbsLaw H))
    (hLG : Integrable (fun φ => conj (f φ) * localityGenerator H f φ) (gibbsLaw H)) :
    (∑ i, ∫ φ, ‖partialAt f i φ‖ ^ 2 ∂gibbsLaw H) =
      -(∫ φ, (conj (f φ) * localityGenerator H f φ).re ∂gibbsLaw H) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let A (φ : ι → ℝ) := ∑ i, ‖partialAt f i φ‖ ^ 2
  let Q (φ : ι → ℝ) := (conj (f φ) * localityGenerator H f φ).re
  let χ (n : ℕ) (φ : ι → ℝ) := OneForm.cutoff n φ
  let u (n : ℕ) (φ : ι → ℝ) := (χ n φ : ℂ) * f φ
  obtain ⟨B, hB, hBd⟩ := OneForm.cutoffDerivativeBound (X := ι)
  let E (n : ℕ) (φ : ι → ℝ) :=
    ∑ i, partialAt (χ n) i φ * (conj (f φ) * partialAt f i φ).re
  let T (φ : ι → ℝ) := ∑ i, B i * (‖f φ‖ * ‖partialAt f i φ‖)
  have hA : Integrable A μ := integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hdf i)
  have hQ : Integrable Q μ := hLG.re
  have hT : Integrable T μ :=
    integrable_finsetSum _ fun i _ => (hf₂.norm.integrable_mul (hdf i).norm).const_mul _
  have hEs (n : ℕ) : Continuous (E n) :=
    continuous_finsetSum _ fun i _ => (smoothPartial (OneForm.cutoffSmooth n) i).continuous.mul
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hf.continuous).mul
        (smoothPartial hf i).continuous))
  have hnormE (n : ℕ) (φ : ι → ℝ) : ‖E n φ‖ ≤ T φ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm (conj (f φ) * partialAt f i φ)
    rw [norm_mul, Complex.norm_conj] at h
    exact mul_le_mul (hBd n φ i) h (abs_nonneg _) (hB i)
  have hcut (a : (ι → ℝ) → ℝ) (ha : Integrable a μ) :
      Tendsto (fun n => ∫ φ, χ n φ * a φ ∂μ) atTop (𝓝 (∫ φ, a φ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => ‖a φ‖)
      (fun n => (OneForm.cutoffSmooth n).continuous.aestronglyMeasurable.mul ha.aestronglyMeasurable)
      ha.norm (fun n => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (OneForm.cutoffRange n φ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (OneForm.cutoffRange n φ).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [OneForm.cutoffEventuallyOne φ] with n hn
      simp only [χ, hn φ (Metric.mem_ball_self zero_lt_one), one_mul]
  have hElim : Tendsto (fun n => ∫ φ, E n φ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence T (fun n => (hEs n).aestronglyMeasurable)
      hT (fun n => ae_of_all _ (hnormE n)) (ae_of_all _ fun φ => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr fun i => OneForm.cutoffDerivativeEventuallyZero φ i] with n hn
    simp only [E, χ, hn, zero_mul, Finset.sum_const_zero]
  have he (n : ℕ) :
      (∫ φ, χ n φ * A φ ∂μ) + (∫ φ, E n φ ∂μ) = -(∫ φ, χ n φ * Q φ ∂μ) := by
    let a (φ : ι → ℝ) := ((χ n φ : ℝ) : ℂ)
    have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (OneForm.cutoffSmooth n)
    have hu : ContDiff ℝ ∞ (u n) := ha.mul hf
    have hc : HasCompactSupport (u n) := ((OneForm.cutoffCompact n).comp_left Complex.ofReal_zero).mul_right
    let P (φ : ι → ℝ) := ∑ i, conj (partialAt (u n) i φ) * partialAt f i φ
    let J (φ : ι → ℝ) := conj (u n φ) * localityGenerator H f φ
    have hP : Integrable P μ :=
      integrable_finsetSum _ fun i _ => OneForm.integrableInner
        ((smoothPartial hu i).continuous.memLp_of_hasCompactSupport (compactPartial hc i)) (hdf i)
    have hJ : Integrable J μ := by
      have hh := hLG.bdd_mul (ha.continuous.aestronglyMeasurable)
        (c := 1) (ae_of_all _ fun φ => by
          rw [Complex.norm_real, Real.norm_of_nonneg (OneForm.cutoffRange n φ).1]
          exact (OneForm.cutoffRange n φ).2)
      exact hh.congr (ae_of_all _ fun φ => by
        change ((χ n φ : ℝ) : ℂ) * (conj (f φ) * localityGenerator H f φ) = _
        simp [J, u, mul_assoc])
    have hreal := congrArg Complex.re (locality_compact_green hd hH hf hu hc)
    change Complex.re (∫ φ, P φ ∂μ) = Complex.re (-(∫ φ, J φ ∂μ)) at hreal
    rw [Complex.neg_re] at hreal
    change RCLike.re (∫ φ, P φ ∂μ) = -RCLike.re (∫ φ, J φ ∂μ) at hreal
    rw [← integral_re hP, ← integral_re hJ] at hreal
    have hpr (φ : ι → ℝ) : (P φ).re = χ n φ * A φ + E n φ := by
      have hterm (i : ι) :
          partialAt (u n) i φ = (χ n φ : ℂ) * partialAt f i φ +
            ((partialAt (χ n) i φ : ℝ) : ℂ) * f φ := by
        have hcast : partialAt a i φ = ((partialAt (χ n) i φ : ℝ) : ℂ) :=
          congrArg (fun T : (ι → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
            (Complex.ofRealCLM.hasFDerivAt.comp φ
              ((OneForm.cutoffSmooth n).differentiable (by simp) φ).hasFDerivAt).fderiv
        change fderiv ℝ (a * f) φ (Pi.single i 1) = _
        rw [((ha.differentiable (by simp) φ).hasFDerivAt.mul
          (hf.differentiable (by simp) φ).hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        change (χ n φ : ℂ) * partialAt f i φ + f φ * partialAt a i φ = _
        rw [hcast, mul_comm (f φ)]
      change Complex.reCLM (∑ i, _) = _
      simp only [map_sum, A, E, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (conj (partialAt (u n) i φ) * partialAt f i φ).re = _
      rw [hterm, Complex.sq_norm, Complex.normSq_apply]
      simp only [map_add, map_mul, Complex.conj_ofReal, add_mul, Complex.add_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have hjr (φ : ι → ℝ) : (J φ).re = χ n φ * Q φ := by
      change (conj ((χ n φ : ℂ) * f φ) * localityGenerator H f φ).re = _
      simp only [map_mul, Complex.conj_ofReal, mul_assoc]
      exact Complex.re_ofReal_mul _ _
    change (∫ φ, (P φ).re ∂μ) = -(∫ φ, (J φ).re ∂μ) at hreal
    simp_rw [hpr, hjr] at hreal
    have hAχ : Integrable (fun φ => χ n φ * A φ) μ := hA.bdd_mul
      (OneForm.cutoffSmooth n).continuous.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun φ => by
        change ‖χ n φ‖ ≤ 1
        rw [Real.norm_of_nonneg (OneForm.cutoffRange n φ).1]
        exact (OneForm.cutoffRange n φ).2)
    rw [integral_add hAχ ((hT.mono' (hEs n).aestronglyMeasurable (ae_of_all _ (hnormE n))))] at hreal
    exact hreal
  have hleft := (hcut A hA).add hElim
  have hright := (hcut Q hQ).neg
  have hh := tendsto_nhds_unique hleft (hright.congr fun n => (he n).symm)
  rw [add_zero, show (∫ φ, A φ ∂μ) = ∑ i, ∫ φ, ‖partialAt f i φ‖ ^ 2 ∂μ from
    integral_finsetSum _ fun i _ => OneForm.integrableNormSq (hdf i)] at hh
  exact hh

end Phi44.Proofs
