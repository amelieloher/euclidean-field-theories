module

public import SigmaModel.Proofs.Spin.Source.SharpRows

/-!
# Quadratic forms of pushed and compared rows
L3494. Pushing a finite row through a label map preserves the quadratic
form of the folded kernel. A pointwise kernel error on the support is
multiplied by the square of the row's absolute mass.
-/

public section

namespace SigmaModel.SpinSource

/-- A row pushforward preserves the quadratic form of a kernel pulled
back to the original labels. -/
theorem pushed_quadratic {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (ι : I → J)
    (hread : ∀ f : J → ℝ, (∑ j, q j * f j) = ∑ i, p i * f (ι i))
    (K : J → J → ℝ) :
    (∑ j, ∑ k, q j * K j k * q k) = ∑ i, ∑ k, p i * K (ι i) (ι k) * p k := by
  have h (j : J) : (∑ k, q j * K j k * q k) = q j * ∑ k, q k * K j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h]
  rw [hread (fun j => ∑ k, q k * K j k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hread (K (ι i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A pointwise error supported on the nonzero row coefficients bounds
the difference of the quadratic forms. -/
theorem finite_quadratic_error {I : Type} [Fintype I]
    (p : I → ℝ) (K J : I → I → ℝ) (ε : ℝ)
    (h : ∀ i j, p i ≠ 0 → p j ≠ 0 → |K i j - J i j| ≤ ε) :
    |(∑ i, ∑ j, p i * K i j * p j) - (∑ i, ∑ j, p i * J i j * p j)| ≤
      ε * (∑ i, |p i|) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, |p i * (K i j - J i j) * p j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |p i| * ε * |p j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : p i = 0
      · simp [hi]
      by_cases hj : p j = 0
      · simp [hj]
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h i j hi hj) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [show (∑ i, |p i| * ε * ∑ j, |p j|) =
        ∑ i, |p i| * (ε * ∑ j, |p j|) from Finset.sum_congr rfl fun _ _ => by ring,
        ← Finset.sum_mul]
      ring

end SigmaModel.SpinSource
