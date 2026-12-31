module

public import SigmaModel.Proofs.Step.PolynomialSums.Weights
public import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Value

/-! Exponential tails of the restored families, including their compensations (L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical PolynomialSums LocNear

private noncomputable def polynomialWeight {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  ∏ i, (1 + √(sqNorm (r i).1)) ^ 3 * (1 + √(sqNorm (r i).2)) ^ 3

private theorem polynomialWeight_one {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    1 ≤ polynomialWeight r := by
  apply Finset.one_le_prod₀
  intro i _
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm (r i).1)]))
    (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm (r i).2)]))

private theorem compensation_polyWeight {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    1 + |compensation r| ≤ 3 * polynomialWeight r := by
  by_cases hh : h = 1
  · subst h
    let x := 1 + √(sqNorm (r 0).1)
    let y := 1 + √(sqNorm (r 0).2)
    have hx : 1 ≤ x := by dsimp [x]; linarith [Real.sqrt_nonneg (sqNorm (r 0).1)]
    have hy : 1 ≤ y := by dsimp [y]; linarith [Real.sqrt_nonneg (sqNorm (r 0).2)]
    have hd := ExpPolynomialTerms.dispInner_le (r 0).1 (r 0).2
    have hp : x * y ≤ x ^ 3 * y ^ 3 := by
      exact mul_le_mul (by simpa using pow_le_pow_right₀ hx (show 1 ≤ 3 by decide))
        (by simpa using pow_le_pow_right₀ hy (show 1 ≤ 3 by decide)) (by positivity) (by positivity)
    have hxy : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx hy
    simp only [compensation, ite_true, Fin.sum_univ_one, polynomialWeight, Fin.prod_univ_one]
    change 1 + |dispInner (r 0).1 (r 0).2| ≤ 3 * (x ^ 3 * y ^ 3)
    change |dispInner (r 0).1 (r 0).2| ≤ 2 * x * y at hd
    nlinarith
  · simp only [compensation, hh, ite_false, abs_zero, add_zero]
    linarith [polynomialWeight_one r]

private theorem pairWeight_exp {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (σ : ℝ) :
    polynomialWeight r * Real.exp (σ * polyLength r) ≤ pairWeight σ r := by
  unfold pairWeight
  have hp :
      polynomialWeight r * Real.exp (σ * polyLength r) =
        ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 := by
    unfold polynomialWeight polyLength polyWeight
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_add, Real.exp_add]
    ring
  rw [hp]
  apply le_add_of_nonneg_right
  split <;> positivity

/-- Absolute tails include the whole affine compensation of each removed term. -/
theorem family_tail_sum {h : ℕ} {σ N t : ℝ} (hσ : 0 ≤ σ)
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ N a)
    (drop : (Fin h → Site 0 0 × Site 0 0) → Prop)
    (hd : ∀ r, drop r → t ≤ polyLength r) :
    let f := fun r => if drop r then |a r| * (1 + |compensation r|) else 0
    Summable f ∧ (∑' r, f r) ≤ 3 * Real.exp (-σ * t) * N := by
  dsimp only
  let f := fun r => if drop r then |a r| * (1 + |compensation r|) else 0
  have hf (r : Fin h → Site 0 0 × Site 0 0) : 0 ≤ f r := by dsimp [f]; split <;> positivity
  have hle (r : Fin h → Site 0 0 × Site 0 0) :
      f r ≤ 3 * Real.exp (-σ * t) * (|a r| * pairWeight σ r) := by
    by_cases hr : drop r
    · simp only [f, hr, ite_true]
      have he : 1 ≤ Real.exp (-σ * t) * Real.exp (σ * polyLength r) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (hd r hr) hσ]
      calc
        _ ≤ |a r| * (3 * polynomialWeight r) :=
          mul_le_mul_of_nonneg_left (compensation_polyWeight r) (abs_nonneg _)
        _ ≤ |a r| * (3 * polynomialWeight r *
            (Real.exp (-σ * t) * Real.exp (σ * polyLength r))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (by linarith [polynomialWeight_one r]) he) (abs_nonneg _)
        _ = 3 * Real.exp (-σ * t) *
            (|a r| * (polynomialWeight r * Real.exp (σ * polyLength r))) := by ring
        _ ≤ _ := by gcongr; exact pairWeight_exp r σ
    · simp only [f, hr, ite_false]
      exact mul_nonneg (by positivity)
        (mul_nonneg (abs_nonneg _) (FormalContraction.weight_nonneg _ _))
  have hsum (S : Finset (Fin h → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, f r ≤ 3 * Real.exp (-σ * t) * N := by
    calc
      _ ≤ ∑ r ∈ S, 3 * Real.exp (-σ * t) * (|a r| * pairWeight σ r) :=
        Finset.sum_le_sum fun r _ => hle r
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (ha S) (by positivity)
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

end SigmaModel.ModelTaylorAux
