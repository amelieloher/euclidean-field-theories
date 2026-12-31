module

public import SigmaModel.Statements.Bg.Lattice.GreenEstimates

/-!
# The Green edge kernel

The matrix rows in `GreenEnergyAsymptotics.Stmt` are backward-forward
differences, as used in the fourth-power comparison at L2586–L2589.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg.GreenBounds

private theorem gradient_left {t w : ℕ} {ι : Type*}
    (M : Matrix (Site t w) ι ℝ) (e : Site t w × Fin 2) (j : ι)
    [NeZero t] [NeZero w] :
    (siteGradient t w * M) e j = M (e.1 + step t w e.2) j - M e.1 j := by
  classical
  simp [Matrix.mul_apply, siteGradient, sub_mul, Finset.sum_sub_distrib]

private theorem gradient_right {t w : ℕ} {ι : Type*}
    (M : Matrix ι (Site t w) ℝ) (i : ι) (f : Site t w × Fin 2)
    [NeZero t] [NeZero w] :
    (M * (siteGradient t w)ᵀ) i f = M i (f.1 + step t w f.2) - M i f.1 := by
  classical
  simp [Matrix.mul_apply, siteGradient, mul_sub, Finset.sum_sub_distrib]

private theorem reduce_latticeStep (s : ℕ) (i : Fin 2) :
    reduceSite s s (latticeStep i) = step s s i := by
  fin_cases i <;> simp [reduceSite, latticeStep, step]

/-- The coordinate formula for a row of the torus edge covariance matrix. -/
theorem edgeCovariance_diff (s : ℕ) [NeZero s] (e f : Site s s × Fin 2)
    (z : Lattice) (hz : reduceSite s s z = f.1 - e.1) :
    let D := siteGradient s s
    let G : Matrix (Site s s) (Site s s) ℝ := fun x y => torusGreen (y - x)
    (D * G * Dᵀ) e f =
      greenDiff [(e.2, false), (f.2, true)] (fun y => torusGreen (reduceSite s s y)) z := by
  intro D G
  rw [show D = siteGradient s s from rfl, gradient_right, gradient_left, gradient_left]
  simp only [G, greenDiff, signedStep, Bool.false_eq_true, ite_false, ite_true, map_add, map_neg,
    reduce_latticeStep, hz]
  abel_nf

end SigmaModel.Bg.GreenBounds
