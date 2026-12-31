module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact time tests for continuum white noise

The change (t=u/(1-u)), with a factor (1-u) in the test, gives the
Brownian bridge covariance on the compact time interval `[0,1]`.
It permits a single Kolmogorov argument for the whole time half-line.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.Linear

/-- The nonnegative time marginal of the continuum noise intensity. -/
@[expose] public noncomputable def noiseTimeMeasure : Measure ℝ :=
  volume.restrict (Ici 0)

/-- The compactified time coordinate of a finite nonnegative time. -/
@[expose] public noncomputable def compactNoiseTime (t : ℝ) : ℝ := t / (1 + t)

public theorem compactNoiseTime_mem {t : ℝ} (ht : 0 ≤ t) :
    compactNoiseTime t ∈ Icc 0 1 := by
  have hp : 0 < 1 + t := by positivity
  exact ⟨div_nonneg ht hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

private noncomputable def timeIndicator (t : ℝ) : ℝ → ℝ := (Icc 0 t).indicator 1

private theorem timeIndicator_measurable (t : ℝ) : Measurable (timeIndicator t) :=
  measurable_const.indicator measurableSet_Icc

private theorem timeIndicator_memLp (t : ℝ) : MemLp (timeIndicator t) 2 noiseTimeMeasure := by
  apply memLp_indicator_const 2 measurableSet_Icc
  right
  exact ((Measure.restrict_apply_le _ _).trans_lt isCompact_Icc.measure_lt_top).ne

private theorem timeIndicator_pair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ x, timeIndicator s x * timeIndicator t x ∂noiseTimeMeasure) = min s t := by
  have he (x : ℝ) : timeIndicator s x * timeIndicator t x = timeIndicator (min s t) x := by
    have hset : Icc (0 : ℝ) s ∩ Icc 0 t = Icc 0 (min s t) := by
      ext z
      simp only [mem_inter_iff, mem_Icc, le_min_iff]
      tauto
    unfold timeIndicator
    rw [← hset]
    by_cases h₁ : x ∈ Icc (0 : ℝ) s <;> by_cases h₂ : x ∈ Icc (0 : ℝ) t <;>
      simp [indicator, h₁, h₂]
  simp_rw [he, timeIndicator]
  rw [integral_indicator measurableSet_Icc]
  change (∫ _ in Icc (0 : ℝ) (min s t), (1 : ℝ) ∂noiseTimeMeasure) = _
  rw [setIntegral_const, measureReal_def]
  rw [noiseTimeMeasure, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self,
    Real.volume_Icc]
  simp only [smul_eq_mul, mul_one, sub_zero, ENNReal.toReal_ofReal (le_min hs ht)]

/-- The time test giving the compactified Brownian primitive. -/
@[expose] public noncomputable def bridgeTimeTest (u : ℝ) (s : ℝ) : ℝ :=
  (1 - u) * (Icc 0 (u / (1 - u))).indicator 1 s

public theorem bridgeTimeTest_measurable (u : ℝ) : Measurable (bridgeTimeTest u) :=
  measurable_const.mul (timeIndicator_measurable _)

public theorem bridgeTimeTest_memLp (u : ℝ) : MemLp (bridgeTimeTest u) 2 noiseTimeMeasure :=
  (timeIndicator_memLp (u / (1 - u))).const_smul (c := (1 - u))

private theorem bridgeTimeTest_pair {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    (∫ s, bridgeTimeTest u s * bridgeTimeTest v s ∂noiseTimeMeasure) = min u v - u * v := by
  wlog huv : u ≤ v generalizing u v
  · have hs : (fun s => bridgeTimeTest u s * bridgeTimeTest v s) =
        (fun s => bridgeTimeTest v s * bridgeTimeTest u s) :=
      funext fun _ => mul_comm _ _
    rw [hs, this hv hu (le_of_not_ge huv), min_comm, mul_comm v u]
  rw [min_eq_left huv]
  by_cases hv1 : v = 1
  · subst v
    simp [bridgeTimeTest]
  have hvp : 0 < 1 - v := sub_pos.mpr (lt_of_le_of_ne hv.2 hv1)
  have hup : 0 < 1 - u := lt_of_lt_of_le hvp (sub_le_sub_left huv 1)
  have hratio : u / (1 - u) ≤ v / (1 - v) := by
    rw [div_le_div_iff₀ hup hvp]
    nlinarith only [huv]
  have hfun (s : ℝ) : bridgeTimeTest u s * bridgeTimeTest v s =
      ((1 - u) * (1 - v)) *
        (timeIndicator (u / (1 - u)) s * timeIndicator (v / (1 - v)) s) := by
    unfold bridgeTimeTest timeIndicator
    ring
  simp_rw [hfun, integral_const_mul, timeIndicator_pair _ _ (div_nonneg hu.1 hup.le)
    (div_nonneg hv.1 hvp.le), min_eq_left hratio]
  field_simp [hup.ne']

/-- The squared increment of the compact time tests is bounded by the time difference. -/
public theorem bridgeTimeTest_increment {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    (∫ s, (bridgeTimeTest u s - bridgeTimeTest v s) ^ 2 ∂noiseTimeMeasure) ≤ |u - v| := by
  have hu2 := (bridgeTimeTest_memLp u).integrable_sq
  have hv2 := (bridgeTimeTest_memLp v).integrable_sq
  have huv2 := (bridgeTimeTest_memLp u).integrable_mul (bridgeTimeTest_memLp v)
  have he (s : ℝ) : (bridgeTimeTest u s - bridgeTimeTest v s) ^ 2 =
      bridgeTimeTest u s ^ 2 + bridgeTimeTest v s ^ 2 - 2 * (bridgeTimeTest u s * bridgeTimeTest v s) := by
    ring
  rw [show (fun s => (bridgeTimeTest u s - bridgeTimeTest v s) ^ 2) = _ from funext he]
  rw [show (∫ s, bridgeTimeTest u s ^ 2 + bridgeTimeTest v s ^ 2 -
      2 * (bridgeTimeTest u s * bridgeTimeTest v s) ∂noiseTimeMeasure) =
      (∫ s, bridgeTimeTest u s ^ 2 + bridgeTimeTest v s ^ 2 ∂noiseTimeMeasure) -
      ∫ s, 2 * (bridgeTimeTest u s * bridgeTimeTest v s) ∂noiseTimeMeasure from
        integral_sub (hu2.add hv2) (huv2.const_mul 2)]
  rw [show (∫ s, bridgeTimeTest u s ^ 2 + bridgeTimeTest v s ^ 2 ∂noiseTimeMeasure) =
      (∫ s, bridgeTimeTest u s ^ 2 ∂noiseTimeMeasure) +
      (∫ s, bridgeTimeTest v s ^ 2 ∂noiseTimeMeasure) from integral_add hu2 hv2]
  simp only [integral_const_mul, pow_two, bridgeTimeTest_pair hu hu, bridgeTimeTest_pair hv hv,
    bridgeTimeTest_pair hu hv, min_self]
  by_cases huv : u ≤ v
  · rw [min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv)]
    nlinarith only [sq_nonneg (u - v)]
  · have hvu := le_of_not_ge huv
    rw [min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    nlinarith only [sq_nonneg (u - v)]

/-- Undo the compactification at finite nonnegative times. -/
public theorem bridgeTimeTest_rescale {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (1 + t) * bridgeTimeTest (compactNoiseTime t) s = (Icc 0 t).indicator 1 s := by
  have hp : 0 < 1 + t := by positivity
  have he : 1 - compactNoiseTime t = (1 + t)⁻¹ := by
    unfold compactNoiseTime
    field_simp
    ring
  have h : compactNoiseTime t / (1 - compactNoiseTime t) = t := by
    rw [he, div_inv_eq_mul, compactNoiseTime, div_mul_cancel₀ _ hp.ne']
  rw [bridgeTimeTest, h, he, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

end Phi44.Proofs.Linear
