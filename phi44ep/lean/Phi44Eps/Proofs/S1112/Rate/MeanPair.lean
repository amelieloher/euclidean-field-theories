module

public import Phi44Eps.Proofs.S1112.Rate.Smooth
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions

/-!
# The estimate between two finite lengths

Paper lines 4060–4072. The common smooth source is used at both lengths,
so the fixed-point mean cancels from the difference.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R S a : ℝ} {g : ℝ≥0∞}

/-- Express the conditional mean of a test with norm bound (a) through
the normalized test used in Proposition 10.2. -/
theorem mean_eq_scaled_running (hR : 1 ≤ R) (ha : 1 ≤ a)
    {f h : Space → ℝ} (hf : IsC2Test a f) :
    (∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (unitSource ε R h)) =
      a * runningWDeriv ε g (criticalMass ε g) R h ![a⁻¹ • f] := by
  have ha0 := one_pos.trans_le ha
  have hcube := cube_of_test hf
  have hcube' : SupportedInCube a (a⁻¹ • f) := fun x hx => by
    change a⁻¹ * f x = 0
    rw [hcube x hx, mul_zero]
  rw [runningWDeriv, logZDeriv, jointCumulant_fin_one, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun φ => ?_)
  change rescaledField ε R f φ = a * rescaledField ε R (a⁻¹ • f) φ
  rw [rescaledField_eq hcube hR, rescaledField_eq hcube' hR, linearSum, linearSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [unitSource, Pi.smul_apply, smul_eq_mul]
  field_simp [ha0.ne']

theorem smooth_pair_error {f h : Space → ℝ} (hf : IsC2Test a f) (ha : 1 ≤ a)
    (hR : 1 ≤ R) (hS : 1 ≤ S) {C d e : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hh : IsC2Source h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hRateR : |runningWDeriv ε g (criticalMass ε g) R (h + t • f) ![a⁻¹ • f] -
        fixedWDeriv ε (h + t • f) ![a⁻¹ • f]| ≤ C * d * (1 + c2Amplitude (h + t • f) 0) ^ 80)
    (hRateS : |runningWDeriv ε g (criticalMass ε g) S (h + t • f) ![a⁻¹ • f] -
        fixedWDeriv ε (h + t • f) ![a⁻¹ • f]| ≤ C * e * (1 + c2Amplitude (h + t • f) 0) ^ 80) :
    |(∫ φ, rescaledField ε R f φ ∂criticalCutLaw ε g R (unitSource ε R (h + t • f))) -
      ∫ φ, rescaledField ε S f φ ∂criticalCutLaw ε g S (unitSource ε S (h + t • f))| ≤
      (a * C * (d + e)) * (1 + a + c2Amplitude h 0) ^ 80 := by
  have ha0 := zero_le_one.trans ha
  have hA := (shift_source hh hf ha0 (by rw [abs_of_nonneg ht.1]; exact ht.2)).2
  have hA0 := BackPath.c2Amplitude_nonneg (h + t • f) (0 : Space)
  rw [mean_eq_scaled_running hR ha hf, mean_eq_scaled_running hS ha hf, ← mul_sub, abs_mul, abs_of_nonneg ha0]
  generalize runningWDeriv ε g (criticalMass ε g) R (h + t • f) ![a⁻¹ • f] = x at *
  generalize runningWDeriv ε g (criticalMass ε g) S (h + t • f) ![a⁻¹ • f] = y at *
  generalize fixedWDeriv ε (h + t • f) ![a⁻¹ • f] = z at *
  generalize c2Amplitude (h + t • f) 0 = A at *
  generalize c2Amplitude h 0 = A₀ at *
  have hdiff : |x - y| ≤ (C * d + C * e) * (1 + A) ^ 80 := by
    calc |x - y| ≤ |x - z| + |y - z| := by
          rw [abs_sub_comm y z]; exact abs_sub_le x z y
         _ ≤ _ := (add_le_add hRateR hRateS).trans_eq (by rw [add_mul])
  refine (mul_le_mul_of_nonneg_left hdiff ha0).trans ?_
  calc _ = (a * C * (d + e)) * (1 + A) ^ 80 := by
        rw [← mul_add]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)

end Phi44Eps.Proofs.AverageRates
