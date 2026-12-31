module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# External labels in the correction jets for `DriftMapRegularity`

Differentiation at alignment in L2264–2269 and L2300 labels the
external occurrences of the monomial. All other degrees vanish.
-/

public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

private theorem diagonal_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (A : E [×n]→L[ℝ] ℝ) (hne : n ≠ m) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => A (fun _ => v)) 0 w = 0 := by
  let q : FormalMultilinearSeries ℝ E ℝ := fun k => if h : n = k then (h ▸ A) else 0
  have hq : HasFiniteFPowerSeriesOnBall (fun v => A (fun _ => v)) q 0 (n + 1) ∞ := by
    apply HasFiniteFPowerSeriesOnBall.mk' _ (by simp)
    · intro v _
      rw [Finset.sum_eq_single_of_mem n]
      · simp [q]
      · simp
      · intro i _ h'i
        simp [q, h'i.symm]
    · intro j hj
      have hn : n ≠ j := by omega
      simp [q, hn]
  rw [hq.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [q, hne]

/-- Numbered external slots contribute a sum over bijections with the derivative labels. -/
theorem linear_product_jet {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] {m : ℕ} (e : J ≃ Fin m) (l : J → E →L[ℝ] ℝ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ i, l i v) 0 w =
      ∑ σ : Equiv.Perm (Fin m), ∏ i, l (e.symm i) (w (σ i)) := by
  let A := (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compContinuousLinearMap
    (fun i => l (e.symm i))
  have h (v : E) : A (fun _ => v) = ∏ i, l i v := by
    simp only [A, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
    exact e.symm.prod_comp (fun i : J => l i v)
  rw [← funext h, A.iteratedFDeriv_comp_diagonal]
  simp only [A, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]

theorem linear_product_jet_zero {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] {m : ℕ} (hne : Fintype.card J ≠ m)
    (l : J → E →L[ℝ] ℝ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ i, l i v) 0 w = 0 := by
  classical
  let e := Fintype.equivFin J
  let B := ContinuousMultilinearMap.mkPiRing ℝ (Fin (Fintype.card J)) (1 : ℝ)
  let A := B.compContinuousLinearMap (fun i => l (e.symm i))
  have h (v : E) : A (fun _ => v) = ∏ i, l i v := by
    simp only [A, B, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
    exact e.symm.prod_comp (fun i : J => l i v)
  rw [← funext h]
  exact diagonal_zero A hne w

end SigmaModel.DriftMapRegularity

