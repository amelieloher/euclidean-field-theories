module

public import KPZ.Defs.Mollifier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.TimeIntegral

/-!
# Scalar cutoff bounds

A common time majorant bounds the diagonal term of Step 2 of the proof of Lemma 8.4
and the weighted integral at Step 3.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- A common majorant for the diagonal heat average and the time profile in Step 3. -/
@[expose] public noncomputable def resolventCutoff (η : Mollifier) (d s : ℝ) : ℝ :=
  min (rescale d η.autocorr 0) (1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1)

public theorem resolvent_periodize_heat_zero_le_cutoff {l : ℝ≥0∞}
    (hl : 4 ≤ l) {s : ℝ} (hs : 0 < s) :
    periodize l (heatKernel (2 * s)) 0 ≤
      1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 :=
  (resolvent_shifted_heat_bounds hl hs 0).2

public theorem resolventCutoff_nonneg (η : Mollifier) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    0 ≤ resolventCutoff η d s :=
  le_min (resolvent_rescale_autocorr_nonneg η 0) (by positivity)

private theorem resolventCutoff_le_density (η : Mollifier) (d s : ℝ) :
    resolventCutoff η d s ≤ η.autocorr 0 / d ^ 2 := by
  refine (min_le_left _ _).trans_eq ?_
  simp only [rescale, smul_zero, div_eq_mul_inv]
  ring

private theorem resolventCutoff_le_profile (η : Mollifier) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    resolventCutoff η d s ≤ (4 * Real.pi)⁻¹ * s⁻¹ + 1 * s ^ (-(1 / 2) : ℝ) + 1 := by
  apply (min_le_right _ _).trans
  rw [← mul_inv, ← one_div, one_mul, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have hπ : 1 ≤ Real.pi := (show (1 : ℝ) ≤ 3 by norm_num).trans Real.pi_gt_three.le
  have hp : Real.sqrt s ≤ Real.sqrt (Real.pi * s) := by
    gcongr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hs.le
  gcongr
  simpa only [one_div] using inv_anti₀ (show 0 < Real.sqrt s by positivity) hp

private theorem resolventCutoff_le_inv (η : Mollifier) (d : ℝ) {s : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) :
    resolventCutoff η d s ≤ ((4 * Real.pi)⁻¹ + 2) * s⁻¹ := by
  have hpow : s ^ (-(1 / 2) : ℝ) ≤ s⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num)
  have h₁ : (1 : ℝ) ≤ s⁻¹ := (one_le_inv₀ hs).2 hs₁
  calc
    _ ≤ (4 * Real.pi)⁻¹ * s⁻¹ + 1 * s ^ (-(1 / 2) : ℝ) + 1 :=
      resolventCutoff_le_profile η d hs
    _ ≤ (4 * Real.pi)⁻¹ * s⁻¹ + 1 * s⁻¹ + s⁻¹ := by gcongr
    _ = _ := by ring

public theorem resolventCutoff_time_log (η : Mollifier) {d lam : ℝ}
    (hd : 0 < d) (hlam : 1 ≤ lam) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s) * resolventCutoff η d s)) ≤
      ENNReal.ofReal ((4 * Real.pi)⁻¹ * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) +
        η.autocorr 0 + (4 * Real.pi)⁻¹ + 4) := by
  have hD : 0 ≤ η.autocorr 0 := by
    simpa only [rescale, one_pow, inv_one, one_smul, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  simpa only [mul_one] using resolvent_time_le_log hD (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ (4 * Real.pi)⁻¹) hd hlam
    (fun s _ => resolventCutoff_le_density η d s) (fun _ hs => resolventCutoff_le_profile η d hs)

public theorem resolventCutoff_weighted_log (η : Mollifier) {d lam t : ℝ}
    (hd : 0 < d) (hlam : 1 ≤ lam) (ht : 0 < t) (ht₁ : t ≤ 1) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      (Real.exp (-lam * s) * resolventCutoff η d s * Real.sqrt (t / (t - s)))) ≤
      ENNReal.ofReal ((4 * Real.pi)⁻¹ * Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) +
        η.autocorr 0 + (4 * Real.pi)⁻¹ + 4 + 5 * ((4 * Real.pi)⁻¹ + 2)) := by
  have hD : 0 ≤ η.autocorr 0 := by
    simpa only [rescale, one_pow, inv_one, one_smul, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  have hlog : 0 ≤ Real.log (lam⁻¹ / min (d ^ 2) lam⁻¹) :=
    Real.log_nonneg ((le_div_iff₀ (lt_min (by positivity) (by positivity))).2
      (by simpa only [one_mul] using min_le_right (d ^ 2) lam⁻¹))
  refine (resolvent_time_weighted_le (M := (4 * Real.pi)⁻¹ + 2) (by positivity)
    (by linarith) ht (fun _ hs => resolventCutoff_nonneg η d hs.1)
    (fun _ hs => resolventCutoff_le_inv η d hs.1 (hs.2.le.trans ht₁))).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  exact resolventCutoff_time_log η hd hlam

public theorem resolventCutoff_weighted_small (η : Mollifier) {d lam t : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (ht : 0 < t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      (Real.exp (-lam * s) * resolventCutoff η d s * Real.sqrt (t / (t - s)))) ≤
      ENNReal.ofReal (6 * η.autocorr 0 / (lam * d ^ 2)) := by
  have hD : 0 ≤ η.autocorr 0 := by
    simpa only [rescale, one_pow, inv_one, one_smul, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  convert resolvent_weighted_time_le_cutoff (D := η.autocorr 0 / d ^ 2)
    (by positivity) hlam ht (fun s _ => resolventCutoff_le_density η d s) using 2
  ring

end KPZ
