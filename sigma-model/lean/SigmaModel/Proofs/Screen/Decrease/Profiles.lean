module
public import SigmaModel.Statements.Cluster.Profile
public import SigmaModel.Proofs.Cluster.Profile.Profile

/-! Symmetry and diagonal of the annular profile required by L6029. -/

public section
open MeasureTheory
namespace SigmaModel.ScreenDecrease

theorem profile_radial (χ : Amb 2 → ℝ) (hχ : IsScreenCutoff χ) (u v : ℝ)
    {x y : Amb 2} (hxy : ‖x‖ = ‖y‖) :
    screenProfile χ u v x = screenProfile χ u v y := by
  unfold screenProfile
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change χ (t⁻¹ • x) / t = χ (t⁻¹ • y) / t
  rw [hχ.2.1 (t⁻¹ • x) (t⁻¹ • y) (by simp [norm_smul, hxy])]

theorem profileAt_symm {t w : ℕ} (χ : Amb 2 → ℝ) (hχ : IsScreenCutoff χ) (u v : ℝ)
    (x y : Site t w) :
    screenProfileAt (screenProfile χ u v) x y =
      screenProfileAt (screenProfile χ u v) y x := by
  unfold screenProfileAt
  apply profile_radial χ hχ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  have he {p : ℕ} (a b : ZMod p) :
      |((a-b).valMinAbs : ℝ)| = |((b-a).valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, ← Int.cast_abs, Int.abs_eq_natAbs,
      ← neg_sub b a, ZMod.natAbs_valMinAbs_neg]
  rw [he x.1 y.1, he x.2 y.2]

theorem profileAt_diag {t w : ℕ} (f : Amb 2 → ℝ) (h : f 0 = 1) (x : Site t w) :
    screenProfileAt f x x = 1 := by
  unfold screenProfileAt
  rw [show (WithLp.toLp 2 ![((x.1-x.1).valMinAbs : ℝ),
    ((x.2-x.2).valMinAbs : ℝ)] : Amb 2) = 0 by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp]
  exact h

end SigmaModel.ScreenDecrease
