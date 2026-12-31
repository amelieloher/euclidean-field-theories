module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Sec06.Expansion.FreeTransfers
import KPZ.Proofs.Sec06.OneStep.Projected
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! Free sample measures and their transfer identity in Section 6.3 and Steps 1 and 2 of the
proof of Theorem 6.4.
The heat law is the maximiser of the zero height. -/

open MeasureTheory
open scoped ENNReal Laplacian

namespace KPZ.Expansion

open Foundations

/-- The probability law of a free position at smoothing time `s`. -/
@[expose] public noncomputable def freePositionLaw (s : ℝ) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (heatKernel s x)

private theorem smoothedHeight_zero {s : ℝ} (hs : 0 < s) :
    smoothedHeight s (0 : Height) = 0 := by
  funext x
  simp only [smoothedHeight, ContinuousMap.zero_apply, Real.exp_zero, mul_one,
    HeightHeat.kernel_mass hs, Real.log_one, Pi.zero_apply]

public theorem freePositionLaw_eq_maximiser {s : ℝ} (hs : 0 < s) :
    freePositionLaw s = maximiser s (0 : Height) 0 := by
  simp only [freePositionLaw, maximiser, ContinuousMap.zero_apply, smoothedHeight_zero hs,
    Pi.zero_apply, sub_zero, Real.exp_zero, mul_one, zero_sub, heatKernel, norm_neg]

public theorem freePositionLaw_probability {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (freePositionLaw s) := by
  rw [freePositionLaw_eq_maximiser hs]
  exact (smoothedHeightCalculus 0 ⟨0, by simp⟩ s hs).1 0

public theorem freePositionLaw_secondMoment {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : Plane => ‖y‖ ^ 2) (freePositionLaw s) ∧
      (∫ y, ‖y‖ ^ 2 ∂freePositionLaw s) = 2 * s := by
  rw [freePositionLaw_eq_maximiser hs]
  have h := (smoothedHeightCalculus 0 ⟨0, by simp⟩ s hs).2.2.2.2.2.2.1 0
  have hz : Δ (0 : Plane → ℝ) = 0 := InnerProductSpace.laplacian_const
  rw [smoothedHeight_zero hs, hz] at h
  simpa only [sub_zero, Pi.zero_apply, fderiv_zero, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using h

public theorem freePositionLaw_finite (s : ℝ) : IsFiniteMeasure (freePositionLaw s) := by
  by_cases hs : 0 < s
  · let _ := freePositionLaw_probability hs
    infer_instance
  · have hzero : (fun x => ENNReal.ofReal (heatKernel s x)) = 0 := by
      funext x
      apply ENNReal.ofReal_eq_zero.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hs)))
        (Real.exp_pos _).le
    rw [freePositionLaw, hzero, withDensity_zero]
    infer_instance

/-- The free product law on canonical representatives, viewed as a signed measure. -/
@[expose] public noncomputable def freePositions (l : ℝ≥0∞) (s : ℝ) (n : ℕ) : PositionMeasures n := by
  let _ := freePositionLaw_finite s
  exact ((Measure.pi (fun _ : Fin n => freePositionLaw s)).map (projectPositions l)).toSignedMeasure

private theorem freePositions_probability {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IsProbabilityMeasure ((Measure.pi (fun _ : Fin n => freePositionLaw s)).map
      (projectPositions l)) := by
  let _ := freePositionLaw_probability hs
  exact (Measure.isProbabilityMeasure_map_iff
    (projectedPositionVariation.1 l hl hlt n).1.aemeasurable).2 inferInstance

public theorem freePositions_projected {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) : IsProjectedMeasure l (freePositions l s n) := by
  let _ := freePositions_probability hl hlt hs n
  obtain ⟨hπ, hid, _⟩ := projectedPositionVariation.1 l hl hlt n
  change (freePositions l s n).map (projectPositions l) = _
  ext U hU
  simp only [freePositions, VectorMeasure.map_apply _ hπ hU,
    Measure.toSignedMeasure_apply_measurable (hπ hU), Measure.toSignedMeasure_apply_measurable hU,
    measureReal_def]
  rw [Measure.map_apply hπ (hπ hU), Measure.map_apply hπ hU]
  congr 2
  exact Set.ext fun X => by simp only [Set.mem_preimage, hid]

private theorem integrateSigned_of_measure {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) :
    integrateSigned μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  have he : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact mul_comm _ _
  unfold integrateSigned
  rw [he, VectorMeasure.integral_toSignedMeasure]

public theorem integrate_freePositions {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {n : ℕ} (f : (Fin n → Plane) → ℝ) :
    integrateSigned (freePositions l s n) f =
      ∫ X, f X ∂(Measure.pi (fun _ : Fin n => freePositionLaw s)).map (projectPositions l) := by
  let _ := freePositions_probability hl hlt hs n
  exact integrateSigned_of_measure ((Measure.pi (fun _ : Fin n => freePositionLaw s)).map
    (projectPositions l)) f

public theorem freePositions_mass {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) : (freePositions l s n).totalVariation Set.univ = 1 := by
  let _ := freePositions_probability hl hlt hs n
  rw [freePositions, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
    measure_univ]

public theorem freePositions_transfer {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (n : ℕ) :
    IsFreeTransfer l r t (freePositions l t n) (freePositions l r n) := by
  refine ⟨freePositions_projected hl hlt hr n, ?_⟩
  intro f hf hp hb
  change integrateSigned (freePositions l r n) f =
    integrateSigned (freePositions l t n) (freeTransfer l r t f)
  rw [integrate_freePositions hl hlt hr, integrate_freePositions hl hlt (hr.trans_le hrt)]
  exact (freePositionTransfer l hl n r r t hr le_rfl hrt f hf hp hb).2.2.2.2.1.symm

end KPZ.Expansion
