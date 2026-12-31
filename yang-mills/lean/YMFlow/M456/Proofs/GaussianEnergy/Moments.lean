module

public import YMFlow.M1.Statements.Facts
public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.PK1

/-!
# x.gaussianenergy, helper: the moments of a centred Gaussian field

For a centred Gaussian field `A` on `ℤ⁴` with covariance `Γ` (M1 `IsCentredGaussianField`) and its coordinates
`X_x = coordOf A x`: the second moments `E[X_x X_y] = Γ(x,y)`, Wick's formula for the fourth moments (from the
`Facts.Gauss.MomentStmt`), and the bounds `E|X_xX_y| ≤ M`, `E|X_xX_yX_zX_w| ≤ 3M²` when `Γ(a,a) ≤ M`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- The symmetry of the covariance, from the positive semidefiniteness of the law of two links. -/
theorem cov_symm_field (hA : IsCentredGaussianField P A Γ) (x y : Link ℤ × LieIdx N) : Γ x y = Γ y x := by
  have h := ((hA.2 2 ![x.1, y.1]).1.isHermitian.apply ((0 : Fin 2), x.2) ((1 : Fin 2), y.2))
  simpa [covMatGen] using h.symm

private theorem abs_mul4_le (a b c d : ℝ) : |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have e : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => (Even.pow_abs (by decide) t).symm
  rw [abs_mul, abs_mul, abs_mul, e a, e b, e c, e d]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  nlinarith [sq_nonneg (|a| * |b| - |c| * |d|), sq_nonneg (|a| ^ 2 - |b| ^ 2), sq_nonneg (|c| ^ 2 - |d| ^ 2)]

theorem cov_diag_nonneg_field (hA : IsCentredGaussianField P A Γ) (x : Link ℤ × LieIdx N) : 0 ≤ Γ x x := by
  rw [← (Lib.Gaussian.coord_mul_field hA x x).2]
  exact integral_nonneg fun υ => mul_self_nonneg _

/-- `E|X_xX_yX_zX_w| ≤ 3M²` when the variances are at most `M`. -/
theorem abs_coord_mul4_le (hM : Facts.Gauss.MomentStmt) (hA : IsCentredGaussianField P A Γ) {M : ℝ}
    (hd : ∀ a, Γ a a ≤ M) (x y z w : Link ℤ × LieIdx N) :
    ∫ υ, |coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w| ∂P ≤ 3 * M ^ 2 := by
  have h4 : ∀ a, Integrable (fun υ => coordOf (A υ) a ^ 4) P ∧ ∫ υ, coordOf (A υ) a ^ 4 ∂P = 3 * Γ a a ^ 2 := by
    intro a
    have h := Lib.Gaussian.coord_mul4_field hM hA a a a a
    have e : (fun υ => coordOf (A υ) a ^ 4) =
        fun υ => coordOf (A υ) a * coordOf (A υ) a * coordOf (A υ) a * coordOf (A υ) a := by
      funext υ; ring
    rw [e]
    exact ⟨h.1, by rw [h.2]; ring⟩
  have hsq : ∀ a, Γ a a ^ 2 ≤ M ^ 2 := fun a =>
    pow_le_pow_left₀ (cov_diag_nonneg_field hA a) (hd a) 2
  calc ∫ υ, |coordOf (A υ) x * coordOf (A υ) y * coordOf (A υ) z * coordOf (A υ) w| ∂P
      ≤ ∫ υ, (coordOf (A υ) x ^ 4 + coordOf (A υ) y ^ 4 + coordOf (A υ) z ^ 4 + coordOf (A υ) w ^ 4) / 4 ∂P :=
        integral_mono (Lib.Gaussian.coord_mul4_field hM hA x y z w).1.abs
          (((((h4 x).1.add (h4 y).1).add (h4 z).1).add (h4 w).1).div_const 4)
          fun υ => abs_mul4_le _ _ _ _
    _ = (3 * Γ x x ^ 2 + 3 * Γ y y ^ 2 + 3 * Γ z z ^ 2 + 3 * Γ w w ^ 2) / 4 := by
        rw [integral_div, integral_add _ (h4 w).1, integral_add _ (h4 z).1, integral_add (h4 x).1 (h4 y).1,
          (h4 x).2, (h4 y).2, (h4 z).2, (h4 w).2]
        · exact (h4 x).1.add (h4 y).1
        · exact ((h4 x).1.add (h4 y).1).add (h4 z).1
    _ ≤ 3 * M ^ 2 := by linarith [hsq x, hsq y, hsq z, hsq w]

/-- `E|X_xX_y| ≤ M` when the variances are at most `M`. -/
theorem abs_coord_mul_le (hA : IsCentredGaussianField P A Γ) {M : ℝ} (hd : ∀ a, Γ a a ≤ M)
    (x y : Link ℤ × LieIdx N) : ∫ υ, |coordOf (A υ) x * coordOf (A υ) y| ∂P ≤ M := by
  have h2 : ∀ a, Integrable (fun υ => coordOf (A υ) a ^ 2) P ∧ ∫ υ, coordOf (A υ) a ^ 2 ∂P = Γ a a := by
    intro a
    have e : (fun υ => coordOf (A υ) a ^ 2) = fun υ => coordOf (A υ) a * coordOf (A υ) a := by
      funext υ; ring
    rw [e]
    exact Lib.Gaussian.coord_mul_field hA a a
  calc ∫ υ, |coordOf (A υ) x * coordOf (A υ) y| ∂P
      ≤ ∫ υ, (coordOf (A υ) x ^ 2 + coordOf (A υ) y ^ 2) / 2 ∂P :=
        integral_mono (Lib.Gaussian.coord_mul_field hA x y).1.abs (((h2 x).1.add (h2 y).1).div_const 2)
          fun υ => by
            rw [abs_mul]
            nlinarith [sq_nonneg (|coordOf (A υ) x| - |coordOf (A υ) y|), sq_abs (coordOf (A υ) x),
              sq_abs (coordOf (A υ) y)]
    _ = (Γ x x + Γ y y) / 2 := by
        rw [integral_div, integral_add (h2 x).1 (h2 y).1, (h2 x).2, (h2 y).2]
    _ ≤ M := by linarith [hd x, hd y]

end YMFlow.M456.Proofs.GaussianEnergy
