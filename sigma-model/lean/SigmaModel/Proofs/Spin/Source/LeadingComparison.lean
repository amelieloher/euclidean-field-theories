module

public import SigmaModel.Proofs.Spin.Source.ScalarLeading
public import SigmaModel.Proofs.Spin.Source.HessianBounds

/-!
# Comparison of the first and second free readouts
L3493–L3498. Small changes of the two tangent row fields change
the linear and bilinear terms by the corresponding continuity bounds.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The norm of a bilinear readout is bounded by its operator norm. -/
theorem bilinear_norm_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) (x y : E) :
    ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))

/-- Difference of two bilinear readouts, by a two-term telescoping estimate. -/
theorem bilinear_difference_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) (x y x' y' : E) :
    ‖B x y - B x' y'‖ ≤ ‖B‖ * ‖x - x'‖ * ‖y‖ + ‖B‖ * ‖x'‖ * ‖y - y'‖ := by
  have he : B x y - B x' y' = B (x - x') y + B x' (y - y') := by
    rw [map_sub, sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (bilinear_norm_le B (x - x') y) (bilinear_norm_le B x' (y - y')))

/-- The first two polynomial readouts on the two charts differ by a small
multiple of the two row errors. -/
theorem scalar_leading_match {X Y : Type} [Fintype X] [Fintype Y] {n l : ℕ}
    {e : Sph n} {σ : ℝ} {p : X → ℝ} {q : Y → ℝ} {L : Tensor n l →L[ℝ] ℝ}
    (J : ScalarChartJet e σ p L) (J' : ScalarChartJet e σ q L)
    (hn : 2 ≤ n) (hl : 1 ≤ l) (hσ : 0 < σ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) (hL : ‖L‖ ≤ 1)
    (K M δ : ℝ) (hK : 1 ≤ K) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hA : ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ K)
    (hB : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)‖ ≤ K)
    (u h : X × Fin n → ℝ) (w v : Y × Fin n → ℝ)
    (hu : ‖projectedRowCLM e p u‖ ≤ K * M)
    (hh : ‖projectedRowCLM e p h‖ ≤ K * M)
    (hw : ‖projectedRowCLM e q w‖ ≤ K * M)
    (hv : ‖projectedRowCLM e q v‖ ≤ K * M)
    (huw : ‖projectedRowCLM e p u - projectedRowCLM e q w‖ ≤ δ)
    (hhv : ‖projectedRowCLM e p h - projectedRowCLM e q v‖ ≤ δ) :
    |spinWickEval (J.scalar 1) u - spinWickEval (J'.scalar 1) w| ≤ K * δ ∧
    |spinWickEval (J.scalar 2) u - spinWickEval (J'.scalar 2) w| ≤ 2 * K ^ 2 * M * δ ∧
    |fderiv ℝ (spinWickEval (J.scalar 1)) u h -
      fderiv ℝ (spinWickEval (J'.scalar 1)) w v| ≤ K * δ ∧
    |fderiv ℝ (spinWickEval (J.scalar 2)) u h -
      fderiv ℝ (spinWickEval (J'.scalar 2)) w v| ≤ 4 * K ^ 2 * M * δ := by
  let A := fderiv ℝ (harmonic l) (e : Amb n)
  let B := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)
  let x := projectedRowCLM e p u
  let y := projectedRowCLM e p h
  let x' := projectedRowCLM e q w
  let y' := projectedRowCLM e q v
  have HL (f f' : Tensor n l) : |L f - L f'| ≤ ‖f - f'‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have HA (s t : Amb n) (hst : ‖s - t‖ ≤ δ) : ‖A s - A t‖ ≤ K * δ := by
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul hA hst (norm_nonneg _) (by linarith))
  have HB (s t s' t' : Amb n) (ht : ‖t‖ ≤ K * M) (hs' : ‖s'‖ ≤ K * M)
      (hs : ‖s - s'‖ ≤ δ) (htt : ‖t - t'‖ ≤ δ) :
      ‖B s t - B s' t'‖ ≤ 2 * K ^ 2 * M * δ := by
    refine (bilinear_difference_le B s t s' t').trans ?_
    have H₁ := mul_le_mul (mul_le_mul hB hs (norm_nonneg _) (by linarith)) ht
      (norm_nonneg _) (by positivity)
    have H₂ := mul_le_mul (mul_le_mul hB hs' (norm_nonneg _) (by linarith)) htt
      (norm_nonneg _) (by positivity)
    nlinarith only [H₁, H₂]
  have H := scalar_leading_readout J hn hl hσ hp u h
  have H' := scalar_leading_readout J' hn hl hσ hq w v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [H.1, H'.1]
    exact (HL _ _).trans (HA x x' huw)
  · rw [H.2.1, H'.2.1]
    exact (HL _ _).trans (HB x x x' x' hu hw huw huw)
  · rw [H.2.2.1, H'.2.2.1]
    exact (HL _ _).trans (HA y y' hhv)
  · rw [H.2.2.2, H'.2.2.2]
    refine (HL _ _).trans ?_
    change ‖(B y x + B x y) - (B y' x' + B x' y')‖ ≤ _
    rw [show (B y x + B x y) - (B y' x' + B x' y') =
      (B y x - B y' x') + (B x y - B x' y') by abel]
    exact (norm_add_le _ _).trans ((add_le_add (HB y x y' x' hu hv hhv huw)
      (HB x y x' y' hh hw huw hhv)).trans_eq (by ring))

end SigmaModel.SpinSource
