module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Observable
import KPZ.Proofs.Sec08.Cuts
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# The cost of the three-piece join

At the two cuts in the proof of Lemma 9.6, the bridge cut density supplies
the three free heat kernels divided by the free heat kernel of the whole
interval. The recentered ends have a deterministic bound on their energy.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

/-- Cut times when each outer piece has length `u` and the crossing has length `s`. -/
@[expose] public def joinTimes (s u : ℝ) : Fin 4 → ℝ :=
  ![0, u, u + s, s + 2 * u]

public theorem joinTimes_spacing {s u : ℝ} (hs : 2 ≤ s) (hu : 2 ≤ u) :
    ∀ j : Fin 3, joinTimes s u j.castSucc + 2 ≤ joinTimes s u j.succ := by
  intro j
  fin_cases j <;> simp [joinTimes] <;> linarith

private theorem log_bridgeCut_join {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x y : Plane) :
    Real.log (bridgeCutDensity (joinTimes s u) 0 0 ![x, y]) =
      Real.log (heatKernel u x) + Real.log (heatKernel s (y - x)) +
        Real.log (heatKernel u (-y)) - Real.log (heatKernel (s + 2 * u) 0) := by
  have hs₁ : u + s - u = s := by ring
  have hs₂ : s + 2 * u - (u + s) = u := by ring
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (by positivity : 0 < s + 2 * u) (0 : Plane)
  unfold bridgeCutDensity
  simp [Fin.prod_univ_three, joinTimes, cutPositions, hs₁, hs₂]
  rw [Real.log_div (mul_ne_zero (mul_ne_zero (KPZ.Foundations.HeightHeat.kernel_pos hu x).ne'
    (KPZ.Foundations.HeightHeat.kernel_pos hs (y - x)).ne')
      (KPZ.Foundations.HeightHeat.kernel_pos hu (-y)).ne') hp.ne',
    Real.log_mul (mul_ne_zero (KPZ.Foundations.HeightHeat.kernel_pos hu x).ne'
      (KPZ.Foundations.HeightHeat.kernel_pos hs (y - x)).ne')
      (KPZ.Foundations.HeightHeat.kernel_pos hu (-y)).ne',
    Real.log_mul (KPZ.Foundations.HeightHeat.kernel_pos hu x).ne'
      (KPZ.Foundations.HeightHeat.kernel_pos hs (y - x)).ne']

private theorem join_total_log_nonpos {s u : ℝ} (hs : 2 ≤ s) (hu : 2 ≤ u) :
    Real.log (heatKernel (s + 2 * u) 0) ≤ 0 := by
  rw [KPZ.log_heatKernel (by linarith), norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    sub_zero, neg_nonpos]
  have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2 : 1 ≤ s + 2 * u := by linarith
  exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)

/-- The join with all three free values and the absolute join error retained. -/
public theorem ae_join_three {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (η : Mollifier) {d v s u : ℝ} (hd : 0 < d) (hv : 0 < v) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    ∀ᵐ ω ∂P, ∀ x y,
      freeHeight η d v ξ 0 u 0 x ω + freeHeight η d v ξ u (u + s) x y ω +
          freeHeight η d v ξ (u + s) (s + 2 * u) y 0 ω -
          1 / 3 - |coordinateJoinError η d v ⊤ (joinTimes s u) 0 0 (noiseConfig ξ ω)| ≤
        twoEndedHeight η d v ξ 0 (s + 2 * u) 0 0 ω := by
  have hr := joinTimes_spacing hs hu
  have hjoin := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 2 (by decide)
    (joinTimes s u) hr 0 0).2.2.2
  have hErr := ae_coordinateJoinError η hd hv.le le_top hξ.toIsWhiteNoise (joinTimes s u) hr 0 0
  have hs₁ : u + s - u = s := by ring
  have hs₂ : s + 2 * u - (u + s) = u := by ring
  filter_upwards [hjoin, hErr] with ω hj he x y
  have h := hj ![x, y]
  rw [log_bridgeCut_join (by linarith : 0 < s) (by linarith : 0 < u)] at h
  simp [Fin.sum_univ_three, joinTimes, cutPositions] at h he
  rw [← he] at h
  simp only [freeHeight, hs₁, hs₂, sub_zero, zero_sub, joinTimes]
  have he' := neg_abs_le (coordinateJoinError η d v ⊤ ![0, u, u + s, s + 2 * u] 0 0
    (noiseConfig ξ ω))
  linarith only [h, he', join_total_log_nonpos hs hu]

/-- Three centered free bridge costs are bounded by the loss permitted in Lemma 9.6. -/
public theorem three_quadratic_cost {i : ℕ} {s u : ℝ} (hu : 0 < u) (hus : u ≤ s)
    {x y : Plane} (hx : ‖x‖ ^ 2 ≤ (4 : ℝ) ^ i / 2)
    (hy : ‖y‖ ^ 2 ≤ (4 : ℝ) ^ i / 2) :
    ‖x‖ ^ 2 / (2 * u) + ‖y - x‖ ^ 2 / (2 * s) + ‖y‖ ^ 2 / (2 * u) ≤
      (4 : ℝ) ^ (i + 1) / u := by
  have hdiff := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y x) 2
  have hsq := sq_nonneg (‖x‖ - ‖y‖)
  have hc : ‖x‖ ^ 2 + ‖y - x‖ ^ 2 + ‖y‖ ^ 2 ≤ 3 * (4 : ℝ) ^ i := by
    nlinarith only [hdiff, hsq, hx, hy]
  calc
    _ ≤ ‖x‖ ^ 2 / (2 * u) + ‖y - x‖ ^ 2 / (2 * u) + ‖y‖ ^ 2 / (2 * u) := by
      gcongr
    _ = (‖x‖ ^ 2 + ‖y - x‖ ^ 2 + ‖y‖ ^ 2) / (2 * u) := by ring
    _ ≤ (3 * (4 : ℝ) ^ i) / (2 * u) := div_le_div_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [pow_succ]
      have hp : 0 ≤ (4 : ℝ) ^ i := by positivity
      field_simp
      nlinarith only [mul_nonneg hp hu.le]

end KPZ.PrescribedEnds
