module

public import SigmaModel.Proofs.Spin.Source.ExpectedLeading
public import SigmaModel.Proofs.Spin.Source.ReadoutBounds
public import SigmaModel.Proofs.Spin.Source.HarmonicPolynomial
public import SigmaModel.Proofs.Spin.Source.TaggedDerivative

/-!
# Growth of a localized tangent row
L3489 and L3493. A quadratically growing field can be integrated
against the exponentially localized row at a uniform cost.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinActionExpansion

/-- A scalar coordinate growth estimate yields a weighted ambient row estimate. -/
theorem projected_row_growth (n : ℕ) (hn : 1 ≤ n) (η K : ℝ) (hη : 0 < η) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ) (d : X → ℝ)
        (M : ℝ), 0 ≤ M → (∀ x, 0 ≤ d x) →
        (∑ x, Real.exp (η * d x) * |p x|) ≤ K →
        ∀ z : X × Fin n → ℝ, (∀ x j, |z (x,j)| ≤ M * (1 + d x) ^ 2) →
        ‖projectedRowCLM e p z‖ ≤ B * M := by
  obtain ⟨D, hD, HD⟩ := FarPrediction.polynomial_le_exp hη 2
  refine ⟨(n : ℝ) * D * K, by positivity, ?_⟩
  intro X _ e p d M hM hd hp z hz
  have hsite (x : X) :
      ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤
        (n : ℝ) * (M * (1 + d x) ^ 2) := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity :
      0 ≤ (n : ℝ) * (M * (1 + d x) ^ 2))]
    apply Real.sqrt_le_sqrt
    calc
      ∑ j : Fin n, ‖z (x,j)‖ ^ 2 ≤ ∑ _ : Fin n, (M * (1 + d x) ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (hz x j) _
      _ = (n : ℝ) * (M * (1 + d x) ^ 2) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (M * (1 + d x) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  rw [projectedRowCLM_apply, coordinateRow_project]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, |p x| * ((n : ℝ) * (M * (D * Real.exp (η * d x)))) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (spinProj_norm_le e _).trans
      exact (hsite x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (HD _ (hd x)) hM) (Nat.cast_nonneg _))
    _ = ((n : ℝ) * D * M) * ∑ x, Real.exp (η * d x) * |p x| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

end SigmaModel.SpinSource
