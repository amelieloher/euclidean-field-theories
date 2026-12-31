module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Uniqueness of bounded plane inverses, P2:L2409, L2433. -/

public section

namespace SigmaModel.CutInverse

open SigmaModel.Pred ObsFold

/-- A summable-row inverse is unique among bounded two-sided inverses, provided
the precision has uniformly summable rows. -/
theorem inverse_unique {A G G' : Lattice → Lattice → ℝ}
    (hA : AbsBound A) (hG : AbsBound G)
    (hi : IsPlaneInverse A G) (hi' : IsPlaneInverse A G')
    {M : ℝ} (hb : ∀ x y, |G' x y| ≤ M) : G' = G := by
  funext x z
  have hs : Summable (Function.uncurry fun y w => G x y * A y w * G' w z) := by
    apply Summable.of_norm
    refine ((hG.rowProduct hA x).mul_right M).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    change ‖G x p.1 * A p.1 p.2 * G' p.2 z‖ ≤ ‖G x p.1 * A p.1 p.2‖ * M
    rw [norm_mul (G x p.1 * A p.1 p.2), Real.norm_eq_abs (G' p.2 z)]
    exact mul_le_mul_of_nonneg_left (hb p.2 z) (norm_nonneg _)
  have he : (∑' w, ∑' y, G x y * A y w * G' w z) =
      ∑' y, ∑' w, G x y * A y w * G' w z := hs.tsum_comm
  have hleft : (∑' w, ∑' y, G x y * A y w * G' w z) = kerMul kerOne G' x z := by
    unfold kerMul
    apply tsum_congr
    intro w
    rw [tsum_mul_right, (hi x w).2.tsum_eq]
  have hright : (∑' y, ∑' w, G x y * A y w * G' w z) = kerMul G kerOne x z := by
    unfold kerMul
    apply tsum_congr
    intro y
    simp only [mul_assoc, tsum_mul_left, (hi' y z).1.tsum_eq]
  rw [hleft, hright, kerMul_one_left, kerMul_one_right] at he
  exact he

/-- Reindex both coordinates of a plane inverse. -/
theorem inverse_reindex {A G : Lattice → Lattice → ℝ}
    (hi : IsPlaneInverse A G) (e : Lattice ≃ Lattice)
    (he : ∀ x y, A (e x) (e y) = A x y) :
    IsPlaneInverse A (fun x y => G (e x) (e y)) := by
  intro x y
  have hδ : kerOne (e x) (e y) = kerOne x y := by
    simp [kerOne, e.injective.eq_iff]
  constructor
  · have h := e.hasSum_iff.mpr (hi (e x) (e y)).1
    simpa [Function.comp_def, he, hδ] using h
  · have h := e.hasSum_iff.mpr (hi (e x) (e y)).2
    simpa [Function.comp_def, he, hδ] using h

end SigmaModel.CutInverse

