module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Regularity of the Laplacian (L8157–L8158) -/

public section

namespace SigmaModel.FieldResolvent

/-- The Laplacian loses at most two derivatives. -/
theorem contDiff_laplacian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {f : E → F} (hf : ContDiff ℝ (m + 2) f) :
    ContDiff ℝ m (Laplacian.laplacian f) := by
  have hdiff : ContDiff ℝ m (iteratedFDeriv ℝ 2 f) :=
    hf.iteratedFDeriv_right (by rfl)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply ContDiff.sum
  intro i _
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).contDiff.comp hdiff

end SigmaModel.FieldResolvent
