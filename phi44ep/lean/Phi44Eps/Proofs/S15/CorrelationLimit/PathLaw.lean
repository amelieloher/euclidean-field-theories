module

public import Phi44Eps.Statements.S15.DynamicsStatements

/-!
# The covariance of two spins as a function of the law of the paths

For `v = δ_x` and `w = δ_y` the number `pathCorr Q v w t` of e.vol.twotime (`paper/phi44eps.tex`, line 5687) is `𝔼[φ(0,x) φ(t,y)]` for every process whose paths have the law `Q`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs.CorrelationLimit

private theorem fieldPairing_single (x : Site) (u : Field) : fieldPairing (Pi.single x 1) u = u x := by
  rw [fieldPairing, tsum_eq_single x fun y hy => by rw [Pi.single_eq_of_ne hy, zero_mul], Pi.single_eq_same, one_mul]

theorem summable_single (x : Site) : Summable fun y => |(Pi.single x (1 : ℝ) : Field) y| :=
  summable_of_ne_finset_zero (s := {x}) fun y hy => by rw [Pi.single_eq_of_ne (by simpa using hy), abs_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → Field} {Q : Measure C(ℝ≥0, Field)}

private theorem measurable_product (x y : Site) (t : ℝ≥0) : Measurable fun u : C(ℝ≥0, Field) => u 0 x * u t y :=
  ((measurable_pi_apply x).comp (ContinuousMap.measurable_eval 0)).mul ((measurable_pi_apply y).comp (ContinuousMap.measurable_eval t))

theorem pathCorr_single (h : HasPathLaw φ P Q) (x y : Site) (t : ℝ) : pathCorr Q (Pi.single x 1) (Pi.single y 1) t.toNNReal = timeCorr φ P x y t := by
  obtain ⟨Z, hZ, hφ⟩ := h
  simp only [pathCorr, fieldPairing_single]
  rw [← hZ.map_eq, integral_map hZ.aemeasurable (measurable_product x y _).aestronglyMeasurable, timeCorr]
  refine integral_congr_ae ?_
  filter_upwards [hφ] with ω hω
  rw [hω, hω]

theorem integrable_of_hasPathCorr (h : HasPathLaw φ P Q) {x y : Site} {t : ℝ≥0} (hc : HasPathCorr Q (Pi.single x 1) (Pi.single y 1) t) :
    Integrable (fun ω => φ 0 ω x * φ t ω y) P := by
  obtain ⟨Z, hZ, hφ⟩ := h
  have h1 := hc.integrable
  simp only [fieldPairing_single] at h1
  rw [← hZ.map_eq, integrable_map_measure (measurable_product x y _).aestronglyMeasurable hZ.aemeasurable] at h1
  refine h1.congr ?_
  filter_upwards [hφ] with ω hω
  rw [Function.comp_apply, hω, hω]

end Phi44Eps.Proofs.CorrelationLimit
