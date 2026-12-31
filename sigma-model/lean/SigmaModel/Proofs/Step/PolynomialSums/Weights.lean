module

public import SigmaModel.Statements.Step.FormalSums

/-! The corrected weights in `FormalPolynomialSums` (L1065–L1072, L1943, L1962). -/

public section

namespace SigmaModel.PolynomialSums

private theorem polyWeight_one_le {σ : ℝ} (hσ : 0 ≤ σ) (r : Site 0 0) :
    1 ≤ polyWeight σ r := by
  unfold polyWeight
  have hr := Real.sqrt_nonneg (sqNorm r)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_exp (mul_nonneg hσ hr))

private theorem pairWeight_ge_one {σ : ℝ} (hσ : 0 ≤ σ) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : 1 ≤ pairWeight σ r := by
  unfold pairWeight
  have hp : 1 ≤ ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 :=
    Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (polyWeight_one_le hσ _) (polyWeight_one_le hσ _)
  have hc : 0 ≤ (if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) *
      polyWeight σ (1, 0) ^ 2 else 0) := by
    split <;> positivity
  linarith

/-- Scalar coefficient multiplying the compensating unit square. -/
@[expose] noncomputable def compensation {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  if h = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0

private theorem abs_compensation_le {σ : ℝ} (hσ : 0 ≤ σ) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : |compensation r| ≤ pairWeight σ r := by
  classical
  unfold compensation pairWeight
  by_cases hh : h = 1
  · simp only [hh, ite_true]
    have hw := one_le_pow₀ (polyWeight_one_le hσ (1, 0)) (n := 2)
    have hs : 0 ≤ ∑ i, |dispInner (r i).1 (r i).2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp : 0 ≤ ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 :=
      Finset.prod_nonneg fun i _ =>
        mul_nonneg (zero_le_one.trans (polyWeight_one_le hσ _))
          (zero_le_one.trans (polyWeight_one_le hσ _))
    calc
      _ ≤ ∑ i, |dispInner (r i).1 (r i).2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1, 0) ^ 2 :=
        le_mul_of_one_le_right hs hw
      _ ≤ _ := le_add_of_nonneg_left hp
  · simp only [hh, ite_false, abs_zero, add_zero]
    exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (zero_le_one.trans (polyWeight_one_le hσ _))
        (zero_le_one.trans (polyWeight_one_le hσ _))

/-- The family and its affine compensation are absolutely summable under the corrected statement. -/
theorem family_summable {σ N : ℝ} {h : ℕ} (hσ : 0 ≤ σ)
    {a : (Fin h → Site 0 0 × Site 0 0) → ℝ} (ha : FamilyLe σ N a) :
    Summable (fun r => |a r|) ∧ Summable (fun r => |a r * compensation r|) := by
  have hs : Summable (fun r => |a r| * pairWeight σ r) :=
    summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _)
      (zero_le_one.trans (pairWeight_ge_one hσ r))) ha
  constructor
  · exact hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun r =>
      le_mul_of_one_le_right (abs_nonneg _) (pairWeight_ge_one hσ r)
  · apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
    intro r
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_compensation_le hσ r) (abs_nonneg _)

end SigmaModel.PolynomialSums
