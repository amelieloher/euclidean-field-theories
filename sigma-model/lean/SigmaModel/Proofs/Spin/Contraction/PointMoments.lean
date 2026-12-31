module

public import SigmaModel.Proofs.Spin.Contraction.PointRows
public import SigmaModel.Proofs.Spin.Contraction.UniformSetup

/-!
# Moment bounds at a realized output
L3445–L3448. The side threshold controls the deterministic part of
the size, so the choice of J depends only on the fixed side and
Gaussian moments. The pole moment uses the same J.
-/

public section

namespace SigmaModel.SpinContraction

open Bg MeasureTheory
open scoped ENNReal

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
variable (P : PredictionPoint L r n S S')

structure MomentBounds (T : ℝ) : Prop where
  sizeMeasurable : AEStronglyMeasurable P.size P.law
  poleMeasurable : AEStronglyMeasurable P.poleDist P.law
  sizeMoment : ∀ k : ℕ, 2 ≤ k → k ≤ 14 →
    Integrable (fun z => P.size z ^ k) P.law ∧
      (∫ z, P.size z ^ k ∂P.law) ≤ (2 * P.outputSize) ^ k
  poleMoment : Integrable (fun z => P.poleDist z ^ 2) P.law ∧
    (∫ z, P.poleDist z ^ 2 ∂P.law) ≤ T * (spinNoise P.D.b * P.outputSize) ^ 2

end PredictionPoint

/-- Both kinds of moments with a common degree-independent size constant. -/
theorem point_moment_constants (n L : ℕ) [NeZero L] {K B C₀ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hL : 2 * B / L ≤ 1 / (C₀ + 1))
    (hchart : ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ x y : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      ‖read x - read y‖ ≤ C₀ * |g| * ‖x - y‖) :
    ∃ J T : ℝ, 1 ≤ J ∧ 0 < T ∧
      ∀ {r : ℕ} {S S' : Finset Lattice} (P : PredictionPoint L r n S S'),
      P.J = J → 0 < spinNoise P.D.b → 0 < P.D.σ →
      |spinNoise P.D.b| * (2 * P.D.σ ^ 20) ≤ 1 / 2 → 1 ≤ P.outputSize →
      ∀ {Babs : ℝ}, P.RowBounds B Babs →
      P.covariance.PosDef → (∀ x, P.covariance x x ≤ K) →
      IsProbabilityMeasure P.law →
      P.law ≤ ENNReal.ofReal (Real.exp 2) • gaussianCoords P.mean P.covariance →
      P.MomentBounds T := by
  obtain ⟨J, hJ, hsize⟩ := common_size_constant n hK
    (Real.exp_nonneg 2) hC₀ hchart
  have hM : 0 ≤ 2 * J * B := by positivity
  obtain ⟨T, hT, hpole⟩ := chart_pole_second_moment hK (Real.exp_nonneg 2) hC₀ hM hchart
  refine ⟨J, T, hJ, hT, ?_⟩
  intro r S S' P hPJ hg hσ hclip hA Babs hrows hC hdiag hprob hdom
  let : IsProbabilityMeasure P.law := hprob
  have hJ' : 1 ≤ P.J := by rw [hPJ]; exact hJ
  have hmean (y : S) :
      ‖(WithLp.toLp 2 fun j => P.mean (P.inLabel y,j) -
        P.mean (P.inLabel P.x,j) : Amb n)‖ ≤
        (P.outputSize - 1) * P.J * euclNorm (y.1 - P.x.1) ^ 2 / (C₀ + 1) := by
    change ‖P.meanAt (P.inLabel y) - P.meanAt (P.inLabel P.x)‖ ≤ _
    refine (hrows.meanDiff y).trans ?_
    have h := mul_le_mul_of_nonneg_right hL
      (show 0 ≤ P.J * (P.outputSize - 1) * euclNorm (y.1 - P.x.1) ^ 2 by positivity)
    calc
      _ = (2 * B / L) * (P.J * (P.outputSize - 1) * euclNorm (y.1 - P.x.1) ^ 2) := by ring
      _ ≤ _ := h.trans_eq (by ring)
  have hcentre : ‖(WithLp.toLp 2 fun j => P.mean (P.inLabel P.x,j) : Amb n)‖ ≤
      (2 * J * B) * P.outputSize := by
    have h := hrows.meanCentre
    rw [hPJ] at h
    exact h.trans (by nlinarith only [hM])
  have hq (y : S) := (point_readout_continuous P hσ hclip y).measurable
  refine ⟨(spinSize_measurable P.x P.D.b P.J P.q hq).aestronglyMeasurable,
    (((hq P.x).sub measurable_const).norm).aestronglyMeasurable, ?_, ?_⟩
  · exact hsize P.x P.inLabel P.pole P.D.b P.D.σ P.J P.outputSize hg hσ hclip
      (le_of_eq hPJ.symm) hA P.covariance P.mean P.law hC.posSemidef hdom hdiag hmean
  · exact hpole (P.inLabel P.x) P.pole (spinNoise P.D.b) P.D.σ P.outputSize
      hg hσ hclip hA P.covariance P.mean P.law hC.posSemidef hdom hdiag hcentre

end SigmaModel.SpinContraction
