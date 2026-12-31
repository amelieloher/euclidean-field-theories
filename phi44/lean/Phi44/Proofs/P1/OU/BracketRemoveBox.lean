module

public import Phi44.Proofs.P1.OU.BracketReplacement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing a cutoff from a nonnegative bracket sum

Uniform control of the integrals of the summands bounds the effect of
discarding a summable tail, including after centering.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

/-- For nonnegative observables with integrals at most one, the cost of
retaining all terms instead of a finite subset is at most twice the
discarded weight in the centered mean absolute deviation. -/
public theorem ou_bracket_remove_finite_cutoff {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (F : ι → Ω → ℝ) (hF : ∀ i, Integrable (F i) μ) (hF₀ : ∀ i φ, 0 ≤ F i φ)
    (hF₁ : ∀ i, (∫ φ, F i φ ∂μ) ≤ 1) (D : Ω → ℝ) (hD : Integrable D μ)
    (hBound : ∀ i φ, F i φ ≤ D φ) (J : Finset ι) :
    let X := fun φ => ∑' i, w i * F i φ
    let Y := fun φ => ∑ i ∈ J, w i * F i φ
    (∫ φ, |X φ - ∫ ψ, X ψ ∂μ| ∂μ) ≤
      (∫ φ, |Y φ - ∫ ψ, Y ψ ∂μ| ∂μ) + 2 * ∑' i, if i ∈ J then 0 else w i := by
  classical
  intro X Y
  let w' := fun i => if i ∈ J then 0 else w i
  have hw' (i : ι) : 0 ≤ w' i := by dsimp [w']; split <;> first | exact le_rfl | exact hw i
  have hwle (i : ι) : w' i ≤ w i := by dsimp [w']; split <;> first | exact le_rfl | exact hw i
  have hs' : Summable w' := hs.of_nonneg_of_le hw' hwle
  have hsF (φ : Ω) : Summable (fun i => w i * F i φ) :=
    (hs.mul_right (D φ)).of_nonneg_of_le (fun i => mul_nonneg (hw i) (hF₀ i φ))
      (fun i => mul_le_mul_of_nonneg_left (hBound i φ) (hw i))
  have hX : Integrable X μ := by
    refine (hD.const_mul (∑' i, w i)).mono' (AEStronglyMeasurable.tsum
      (fun i => ((hF i).const_mul (w i)).aestronglyMeasurable)) ?_
    exact Eventually.of_forall fun φ => by
      change ‖∑' i, w i * F i φ‖ ≤ (∑' i, w i) * D φ
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hw i) (hF₀ i φ)), ← tsum_mul_right]
      exact (hsF φ).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hBound i φ) (hw i)) (hs.mul_right _)
  have hY : Integrable Y μ := integrable_finsetSum J fun i _ => (hF i).const_mul _
  have hTail (φ : Ω) : |X φ - Y φ| = ∑' i, w' i * F i φ := by
    have he := (hsF φ).sum_add_tsum_compl (s := J)
    have hts : (∑' i : ((J : Set ι)ᶜ : Set ι), w i * F i φ) = ∑' i, w' i * F i φ := by
      rw [tsum_subtype (s := (J : Set ι)ᶜ) (f := fun i => w i * F i φ)]
      apply tsum_congr
      intro i
      by_cases h : i ∈ J <;> simp [h, w']
    rw [hts] at he
    change Y φ + _ = X φ at he
    rw [← he, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hw' i) (hF₀ i φ))]
  have hin (i : ι) : Integrable (fun φ => w' i * F i φ) μ := (hF i).const_mul _
  have hInt (i : ι) : (∫ φ, ‖w' i * F i φ‖ ∂μ) = w' i * ∫ φ, F i φ ∂μ := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw' i) (hF₀ i _)), integral_const_mul]
  have hSum : Summable (fun i => ∫ φ, ‖w' i * F i φ‖ ∂μ) := by
    simp_rw [hInt]
    exact hs'.of_nonneg_of_le (fun i => mul_nonneg (hw' i) (integral_nonneg (hF₀ i)))
      (fun i => mul_le_of_le_one_right (hw' i) (hF₁ i))
  have hTailInt : (∫ φ, |X φ - Y φ| ∂μ) ≤ ∑' i, w' i := by
    simp_rw [hTail]
    rw [← integral_tsum_of_summable_integral_norm hin hSum]
    simp_rw [integral_const_mul]
    rw [show (fun i => w' i * ∫ φ, F i φ ∂μ) = _ from (funext hInt).symm]
    exact hSum.tsum_le_tsum
      (fun i => (hInt i).trans_le (mul_le_of_le_one_right (hw' i) (hF₁ i))) hs'
  exact (ou_centered_L1_le hX hY).trans (add_le_add_right (mul_le_mul_of_nonneg_left hTailInt (by norm_num : (0 : ℝ) ≤ 2)) _)

end Phi44.Proofs
