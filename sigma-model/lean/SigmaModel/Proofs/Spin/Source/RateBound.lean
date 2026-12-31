module

public import SigmaModel.Proofs.Spin.Source.PolynomialGlobal

/-!
# Common exponential rates for the source estimates
L3477–L3489. The estimates at different rates hold at any smaller
nonnegative rate.
-/

public section

namespace SigmaModel.SpinSource

/-- Lowering an exponential rate preserves the anchored coefficient budget. -/
theorem anchor_rate_mono {I : Type} [Fintype I] {m : ℕ} (A : (Fin m → I) → ℝ)
    (dist : I → I → ℝ) (o : I) {η η' : ℝ} (hη : η ≤ η')
    (hd : ∀ i, 0 ≤ dist o i) :
    spinWickAnchor dist η o A ≤ spinWickAnchor dist η' o A := by
  unfold spinWickAnchor
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη (Finset.sum_nonneg fun i _ => hd _)))
    (abs_nonneg _)

/-- Lowering an exponential rate preserves the incident coefficient budget. -/
theorem incident_rate_mono {I : Type} [Fintype I] {m : ℕ} (A : (Fin m → I) → ℝ)
    (dist : I → I → ℝ) (o : I) {η η' : ℝ} (hη : η ≤ η')
    (hd : ∀ i, 0 ≤ dist o i) :
    spinWickIncident dist η o A ≤ spinWickIncident dist η' o A := by
  unfold spinWickIncident
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη (Finset.sum_nonneg fun i _ => hd _)))
    (abs_nonneg _)

/-- A finite exponentially weighted row budget also holds at a lower rate. -/
theorem finite_row_rate_mono {I : Type} [Fintype I] (p d : I → ℝ)
    {η η' : ℝ} (hη : η ≤ η') (hd : ∀ i, 0 ≤ d i) :
    (∑ i, Real.exp (η * d i) * |p i|) ≤ ∑ i, Real.exp (η' * d i) * |p i| :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη (hd i))) (abs_nonneg _)

end SigmaModel.SpinSource
