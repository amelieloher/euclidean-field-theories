module

public import Phi44Eps.Proofs.S1112.Rate.CovInfluence
public import Phi44Eps.Proofs.S1112.Rate.LaplacePair
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.BackwardPath.Version
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# Comparing covariances of averages at two lengths

Paper lines 4074–4082 and 4094–4098. The conditional means and the
conditional covariance are compared separately, and the same weighted
second-moment argument controls their expectations.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R S a : ℝ} {g : ℝ≥0∞}

theorem rescaledField_normalized (hR : 1 ≤ R) (ha : 1 ≤ a)
    {f : Space → ℝ} (hf : IsC2Test a f) (φ : Field) :
    rescaledField ε R f φ = a * rescaledField ε R (a⁻¹ • f) φ := by
  have ha0 := one_pos.trans_le ha
  have hcube := cube_of_test hf
  have hcube' : SupportedInCube a (a⁻¹ • f) := fun x hx => by
    change a⁻¹ * f x = 0
    rw [hcube x hx, mul_zero]
  rw [rescaledField_eq hcube hR, rescaledField_eq hcube' hR, linearSum, linearSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [unitSource, Pi.smul_apply, smul_eq_mul]
  field_simp [ha0.ne']

theorem cov_eq_scaled_running (hR : 1 ≤ R) (ha : 1 ≤ a)
    {f q h : Space → ℝ} (hf : IsC2Test a f) (hq : IsC2Test a q) :
    conditionalCov ε g R f q (unitSource ε R h) =
      a ^ 2 * runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f, a⁻¹ • q] := by
  rw [conditionalCov_eq, runningWDeriv, logZDeriv, jointCumulant_fin_two]
  simp_rw [rescaledField_normalized hR ha hf, rescaledField_normalized hR ha hq]
  have e (φ : Field) : (a * rescaledField ε R (a⁻¹ • f) φ) * (a * rescaledField ε R (a⁻¹ • q) φ) =
      a ^ 2 * (rescaledField ε R (a⁻¹ • f) φ * rescaledField ε R (a⁻¹ • q) φ) := by ring
  simp_rw [e, integral_const_mul]
  change _ = _ * ((∫ φ, rescaledField ε R (a⁻¹ • f) φ * rescaledField ε R (a⁻¹ • q) φ ∂criticalCutLaw ε g R (unitSource ε R h)) -
    (∫ φ, rescaledField ε R (a⁻¹ • f) φ ∂criticalCutLaw ε g R (unitSource ε R h)) *
    ∫ φ, rescaledField ε R (a⁻¹ • q) φ ∂criticalCutLaw ε g R (unitSource ε R h))
  ring

/-- Uniform estimates for the conditional covariance and mean products.
The pointwise comparison of all three quantities uses the same positive
majorant. -/
theorem conditional_product_pair_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N M' N' Z Z' : Ω → ℝ}
    (hM : Measurable M) (hN : Measurable N) (hM' : Measurable M') (hN' : Measurable N')
    (hZ : Measurable Z) (hZ' : Measurable Z')
    {A K d : ℝ} (hd : 0 < d)
    (hM2 : Integrable (fun ω => M ω ^ 2) P) (hN2 : Integrable (fun ω => N ω ^ 2) P)
    (hM2' : Integrable (fun ω => M' ω ^ 2) P) (hN2' : Integrable (fun ω => N' ω ^ 2) P)
    (hMK : ∫ ω, M ω ^ 2 ∂P ≤ K) (hN'K : ∫ ω, N' ω ^ 2 ∂P ≤ K)
    (hiZ : Integrable Z P) (hiZ' : Integrable Z' P)
    (hDM : Integrable (fun ω => (M ω - M' ω) ^ 2) P)
    (hDN : Integrable (fun ω => (N ω - N' ω) ^ 2) P)
    (hDZ : Integrable (fun ω => (Z ω - Z' ω) ^ 2) P)
    (hBM : ∫ ω, (M ω - M' ω) ^ 2 ∂P ≤ A * d ^ 2)
    (hBN : ∫ ω, (N ω - N' ω) ^ 2 ∂P ≤ A * d ^ 2)
    (hBZ : ∫ ω, (Z ω - Z' ω) ^ 2 ∂P ≤ A * d ^ 2) :
    |(∫ ω, M ω * N ω + Z ω ∂P) - ∫ ω, M' ω * N' ω + Z' ω ∂P| ≤
      (A + K + (A + 1) / 2) * d := by
  obtain ⟨hI1, hB1⟩ := integral_abs_mul_le (hM.sub hM') hN' hd hDM hN2' hBM hN'K
  obtain ⟨hI2, hB2⟩ := integral_abs_mul_le (hN.sub hN') hM hd hDN hM2 hBN hMK
  obtain ⟨hI3, hB3⟩ := integral_abs_mul_le (B := 1) (hZ.sub hZ') (measurable_const (a := (1 : ℝ))) hd hDZ
    (by simp)
    hBZ (by simp)
  have hMN : Integrable (fun ω => M ω * N ω) P :=
    ((memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hM2).integrable_mul
      ((memLp_two_iff_integrable_sq hN.aestronglyMeasurable).2 hN2)
  have hMN' : Integrable (fun ω => M' ω * N' ω) P :=
    ((memLp_two_iff_integrable_sq hM'.aestronglyMeasurable).2 hM2').integrable_mul
      ((memLp_two_iff_integrable_sq hN'.aestronglyMeasurable).2 hN2')
  have hSum : Integrable (fun ω => M ω * N ω + Z ω) P := hMN.add hiZ
  have hSum' : Integrable (fun ω => M' ω * N' ω + Z' ω) P := hMN'.add hiZ'
  rw [← integral_sub hSum hSum']
  refine (abs_integral_le_integral_abs (f := fun ω => (M ω * N ω + Z ω) - (M' ω * N' ω + Z' ω))).trans ?_
  simp only [Pi.sub_apply] at hI1 hB1 hI2 hB2 hI3 hB3
  simp only [mul_one] at hI3 hB3
  have hpoint (ω : Ω) : |M ω * N ω + Z ω - (M' ω * N' ω + Z' ω)| ≤
      |(M ω - M' ω) * N' ω| + |(N ω - N' ω) * M ω| + |Z ω - Z' ω| := by
    have e : M ω * N ω + Z ω - (M' ω * N' ω + Z' ω) =
        ((M ω - M' ω) * N' ω + (N ω - N' ω) * M ω) + (Z ω - Z' ω) := by ring
    rw [e]
    exact (abs_add_le ((M ω - M' ω) * N' ω + (N ω - N' ω) * M ω) (Z ω - Z' ω)).trans
      (add_le_add (abs_add_le ((M ω - M' ω) * N' ω) ((N ω - N' ω) * M ω)) le_rfl)
  refine (integral_mono (hSum.sub hSum').abs ((hI1.add hI2).add hI3) hpoint).trans ?_
  have hI12 : Integrable (fun ω => |(M ω - M' ω) * N' ω| + |(N ω - N' ω) * M ω|) P := hI1.add hI2
  change (∫ ω, |(M ω - M' ω) * N' ω| + |(N ω - N' ω) * M ω| + |Z ω - Z' ω| ∂P) ≤ _
  rw [integral_add hI12 hI3, integral_add hI1 hI2]
  linarith

end Phi44Eps.Proofs.AverageRates
