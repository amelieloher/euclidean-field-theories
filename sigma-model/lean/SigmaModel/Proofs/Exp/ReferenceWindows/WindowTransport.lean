module

public import SigmaModel.Defs.Obs.Tangent

/-!
# Transport of the window diagonal for FreeReferenceWindows and VolumeBookkeeping
The window logarithm in L1425–L1427 is invariant under reindexing its principal matrix.
-/

public section

namespace SigmaModel.ExpReferenceWindows

open scoped Matrix

/-- The diagonal window logarithm depends only on the indexed precision matrix on that window. -/
theorem windowLog_eq_of_equiv {U V : Type} [DecidableEq U] [DecidableEq V]
    {A : U → U → ℝ} {B : V → V → ℝ} {d : U → U → ℝ} {e : V → V → ℝ}
    {S : Finset U} {T : Finset V} {r : ℝ} {x : U} {y : V}
    (hx : x ∈ window d S r x) (hy : y ∈ window e T r y)
    (f : window d S r x ≃ window e T r y) (hf : f ⟨x, hx⟩ = ⟨y, hy⟩)
    (hA : ∀ i j : window d S r x, A i j = B (f i) (f j)) :
    windowLog A d S r x = windowLog B e T r y := by
  classical
  unfold windowLog
  congr 1
  funext v
  have hmat : Matrix.reindex f f
      (Matrix.of fun i j : window d S r x => A i j + if i = j then v else 0) =
      (Matrix.of fun i j : window e T r y => B i j + if i = j then v else 0) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    simp [hA, f.symm.injective.eq_iff]
  have hInv := congrArg (fun (M : Matrix (window e T r y) (window e T r y) ℝ) =>
    M⁻¹ (f ⟨x, hx⟩) (f ⟨x, hx⟩)) hmat
  rw [Matrix.inv_reindex] at hInv
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hInv
  rw [f.symm_apply_apply, hf] at hInv
  simp only [windowInv, hx, hy, and_self, dite_true]
  exact congrArg (fun a : ℝ => a - (1 + v)⁻¹) hInv

end SigmaModel.ExpReferenceWindows
