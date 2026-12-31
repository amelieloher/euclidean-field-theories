module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Bounding the planar Laplacian

The operator norm of the second derivative bounds each diagonal term of
the Laplacian in an orthonormal basis.
-/

public section

open InnerProductSpace Laplacian
open scoped ContDiff

namespace KPZ

/-- The Laplacian has norm at most twice the bound on the second derivative. -/
theorem norm_laplacian_le {h : Plane → ℝ} {b : ℝ} (x : Plane)
    (hb : ‖iteratedFDeriv ℝ 2 h x‖ ≤ b) : ‖Δ h x‖ ≤ 2 * b := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis h e]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin 2) : ‖iteratedFDeriv ℝ 2 h x ![e i, e i]‖ ≤ b := by
    refine ((iteratedFDeriv ℝ 2 h x).le_opNorm _).trans ?_
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      e.orthonormal.norm_eq_one, mul_one] using hb
  calc
    _ ≤ ∑ _ : Fin 2, b := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]

end KPZ
