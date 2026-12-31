module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Obs.Energy.BlockCoercivity
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.Fold.TorusLaplacian

/-! The folded block Poincaré bound for the scalar precision in `LiftChart` (L3875). -/

public section

open scoped Matrix

namespace SigmaModel.LiftChartBounds

open ObsEnergy ObsFold

private theorem diff_mulVec {w : ℕ} [NeZero w] (v : Site w w → ℝ) (e : Bond w) :
    (diffMatrix w *ᵥ v) e = edgeDiff (Periods.square w w) v e := by
  classical
  have hs (i : Fin 2) : (Periods.square w w).step i = step w w i := by
    fin_cases i <;> simp [Periods.step, Periods.square, step, unitStep]
  simp [Matrix.mulVec, dotProduct, diffMatrix, edgeDiff, Bond.tip, hs, sub_mul, ite_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (e.1 + step w w e.2)]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem gram_quad {I J : Type} [Fintype I] [Fintype J] (Q : Matrix J I ℝ) (v : I → ℝ) :
    v ⬝ᵥ ((Qᵀ * Q) *ᵥ v) = ∑ j, (Q *ᵥ v) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

theorem square_poincare {φ : ℝ → ℝ} {L w : ℕ} [NeZero L] [NeZero w]
    {A : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular A) {N : ℝ}
    (hN : 1 ≤ N) (hcard : (Fintype.card (ordinaryGrid φ L).block : ℝ) ≤ N)
    (v : Site (L * w) (L * w) → ℝ) :
    let T := Periods.square (L * w) (L * w)
    let U := Periods.square w w
    let Q : Matrix (Site w w) (Site (L * w) (L * w)) ℝ :=
      foldKernel U.lift T.proj (ordinaryGrid φ L).avg
    let J : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ :=
      foldKernel T.lift T.proj (convKer laplaceForm)
    (∑ x, v x ^ 2) ≤ 2 * N ^ 2 * (v ⬝ᵥ (J *ᵥ v) + v ⬝ᵥ ((Qᵀ * Q) *ᵥ v)) := by
  classical
  intro T U Q J
  let hT := square_coarse φ L w
  have hq (Y : Site w w) :
      (Q *ᵥ v) Y = ∑ k : (ordinaryGrid φ L).block, (ordinaryGrid φ L).weight k *
        v (blockSiteEquiv hg.lawful hT (Y, k)) := by
    simpa only [Q, Matrix.mulVec, dotProduct, tsum_fintype] using
      avg_apply hg.lawful hT Y v Summable.of_finite
  have hp := grid_coercivity hg hT hN hcard v Summable.of_finite Summable.of_finite
    (Q *ᵥ v) Summable.of_finite hq
  have hJ : J = (diffMatrix (L * w))ᵀ * diffMatrix (L * w) := fold_laplace (L * w)
  rw [hJ, gram_quad, gram_quad]
  simpa only [tsum_fintype, diff_mulVec] using hp

end SigmaModel.LiftChartBounds
