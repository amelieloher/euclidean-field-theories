module

public import KPZ.Proofs.Sec09a.LocalTest.ThirdMoment
public import KPZ.Proofs.Sec09a.LocalTest.SeriesLower
import KPZ.Proofs.Sec09a.LocalTest.PairInteraction
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Free mass of nearby endpoint pairs

The Gaussian lower bound of Step 2 of the proof of Lemma 9.10. It is enough to restrict
both particles' test endpoints to the two unit disks about the test line. The proof
uses drifted free densities, so the bound is uniform in the proposed velocity.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- Both ends lie in the two unit disks of the test. -/
@[expose] public noncomputable def testDisks (x u : Plane) : Set (Plane × Plane) :=
  Metric.closedBall x 1 ×ˢ Metric.closedBall (x + (1 / 4 : ℝ) • u) 1

public theorem measurableSet_testDisks (x u : Plane) : MeasurableSet (testDisks x u) :=
  Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet

private theorem volume_testDisks (x u : Plane) :
    volume (testDisks x u) = ENNReal.ofReal Real.pi ^ 2 := by
  change (volume.prod volume) (testDisks x u) = _
  rw [testDisks, Measure.prod_prod, EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul, pow_two]

private theorem test_drift_near {z : Plane × Plane} {x u : Plane} (hz : z ∈ testDisks x u) :
    ‖z.2 - z.1 - (1 / 4 : ℝ) • u‖ ≤ 2 := by
  have he : z.2 - z.1 - (1 / 4 : ℝ) • u = (z.2 - (x + (1 / 4 : ℝ) • u)) - (z.1 - x) := by abel
  rw [he]
  have h₁ : ‖z.1 - x‖ ≤ 1 := Metric.mem_closedBall.1 hz.1
  have h₂ : ‖z.2 - (x + (1 / 4 : ℝ) • u)‖ ≤ 1 := Metric.mem_closedBall.1 hz.2
  exact (norm_sub_le _ _).trans (by linarith)

private theorem testEnds_mass_lower (x u : Plane) :
    ENNReal.ofReal (heatLower * Real.pi) ≤ testEnds x u (testDisks x u) := by
  rw [testEnds_eq_withDensity, withDensity_apply _ (measurableSet_testDisks x u)]
  calc
    _ = ∫⁻ _ : Plane × Plane in testDisks x u, ENNReal.ofReal (heatLower / Real.pi) := by
      rw [lintegral_const, Measure.restrict_apply_univ, volume_testDisks,
        ← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity [heatLower_pos])]
      congr 1
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_testDisks x u)] with z hz
      have h := heatLower_le (s := 1 / 8) (by norm_num) (by norm_num)
        ((test_drift_near hz).trans (by norm_num))
      unfold testEndsDensity
      rw [indicator_of_mem hz.1, indicator_of_mem hz.2]
      simp only [Pi.one_apply, mul_one, one_mul]
      have ht : (2 : ℝ) * (1 / 8) = 1 / 4 := by norm_num
      rw [ht] at h
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h Real.pi_pos.le)

private theorem middleEndsDensity_lower (t : ℝ) (x u y₁ y₂ : Plane)
    (hx : ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x‖ ≤ 1)
    (hu : ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1) {z : Plane × Plane} (hz : z ∈ testDisks x u) :
    ENNReal.ofReal (heatLower ^ 3) ≤
      middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8) (t + 3 / 4) y₁ y₂ z := by
  obtain ⟨hl, hr⟩ := matched_ends x u y₁ y₂ hx hu
  have hl' : ‖x - (y₁ + (1 / 8 : ℝ) • u)‖ ≤ 2 := by
    rwa [show x - (y₁ + (1 / 8 : ℝ) • u) = -(y₁ - (x - (1 / 8 : ℝ) • u)) by abel, norm_neg]
  have hr' : ‖x + (1 / 4 : ℝ) • u - (y₂ - (1 / 8 : ℝ) • u)‖ ≤ 2 := by
    have he : x + (1 / 4 : ℝ) • u - (y₂ - (1 / 8 : ℝ) • u) =
        -(y₂ - (x + (3 / 8 : ℝ) • u)) := by module
    rwa [he, norm_neg]
  have hz₀ : ‖z.1 - x‖ ≤ 1 := Metric.mem_closedBall.1 hz.1
  have hz₁ : ‖z.2 - (x + (1 / 4 : ℝ) • u)‖ ≤ 1 := Metric.mem_closedBall.1 hz.2
  have h₀ : ‖z.1 - (y₁ + (1 / 8 : ℝ) • u)‖ ≤ 5 :=
    (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by linarith)
  have h₁ : ‖z.2 - (y₂ - (1 / 8 : ℝ) • u)‖ ≤ 5 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (x + (1 / 4 : ℝ) • u) _).trans (by linarith)
  have h₂ : ‖z.2 - z.1 - (1 / 4 : ℝ) • u‖ ≤ 5 := (test_drift_near hz).trans (by norm_num)
  have hheat (q : Plane) (hq : ‖q‖ ≤ 5) : heatLower ≤ heatKernel (1 / 8) q := by
    simpa only [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num] using
      heatLower_le (s := 1 / 16) (by norm_num) (by norm_num) hq
  have hmid : heatLower ≤ heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u) := by
    simpa only [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] using
      heatLower_le (s := 1 / 8) (by norm_num) (by norm_num) h₂
  calc
    _ ≤ ENNReal.ofReal (heatKernel (1 / 8) (z.1 - (y₁ + (1 / 8 : ℝ) • u))) *
          ENNReal.ofReal (heatKernel (1 / 8) (z.2 - (y₂ - (1 / 8 : ℝ) • u))) *
          ENNReal.ofReal (heatKernel (1 / 4) (z.2 - z.1 - (1 / 4 : ℝ) • u)) := by
      rw [ENNReal.ofReal_pow heatLower_pos.le, pow_succ, pow_two]
      exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hheat _ h₀))
        (ENNReal.ofReal_le_ofReal (hheat _ h₁))) (ENNReal.ofReal_le_ofReal hmid)
    _ ≤ _ := by
      rw [← outerMiddleDensity t y₁ y₂ u z]
      apply mul_le_of_le_one_left'
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (halfHeat_pos_le_one _).2

/-- The probability of the two test endpoint pairs in the nearby disks is bounded below
uniformly for matching original ends. -/
public theorem matchingEnds_product_lower (t : ℝ) (x u y₁ y₂ : Plane)
    (hx : ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x‖ ≤ 1)
    (hu : ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1) :
    ENNReal.ofReal (heatLower ^ 4 * Real.pi ^ 3) ≤
      (volume.withDensity (middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8)
        (t + 3 / 4) y₁ y₂)).prod (testEnds x u) (testDisks x u ×ˢ testDisks x u) := by
  rw [Measure.prod_prod]
  have h₀ : ENNReal.ofReal (heatLower ^ 3 * Real.pi ^ 2) ≤
      (volume.withDensity (middleEndsDensity (t + 1 / 4) (t + 3 / 8) (t + 5 / 8)
        (t + 3 / 4) y₁ y₂)) (testDisks x u) := by
    rw [withDensity_apply _ (measurableSet_testDisks x u)]
    calc
      _ = ∫⁻ _ : Plane × Plane in testDisks x u, ENNReal.ofReal (heatLower ^ 3) := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_testDisks,
          ← ENNReal.ofReal_pow Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity [heatLower_pos])]
      _ ≤ _ := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem (measurableSet_testDisks x u)).mono fun _ hz =>
          middleEndsDensity_lower t x u y₁ y₂ hx hu hz
  refine le_trans ?_ (mul_le_mul' h₀ (testEnds_mass_lower x u))
  rw [← ENNReal.ofReal_mul (by positivity [heatLower_pos])]
  apply le_of_eq
  congr 1
  ring

end KPZ.LocalTest
