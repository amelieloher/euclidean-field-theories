module

public import SigmaModel.Proofs.Exp.Translation.MatrixReindex

/-! Reindexing a finite diagonal walk by an equivalence of its support (L1463, L2112). -/

public section

open scoped Matrix

namespace SigmaModel.TorusWeightsProof

open ExpTranslation

/-- A diagonal walk depends only on the kernel entries on its finite support. -/
theorem walkDiag_equiv {H J : Type} [DecidableEq H] [DecidableEq J]
    {S : Finset H} {T : Finset J} (e : S ≃ T)
    (A B : H → H → ℝ) (A' B' : J → J → ℝ)
    (hA : ∀ x y : S, A' (e x) (e y) = A x y)
    (hB : ∀ x y : S, B' (e x) (e y) = B x y) (j : ℕ) (x : S) :
    walkDiag T A' B' j (e x) = walkDiag S A B j x := by
  unfold walkDiag
  rw [dite_eq_left (e x).property, dite_eq_left x.property]
  let R := pullMatrix e
  have hR (K : H → H → ℝ) (K' : J → J → ℝ)
      (hK : ∀ a b : S, K' (e a) (e b) = K a b) :
      R (Matrix.of fun a b : T => K' a b) = Matrix.of (fun a b : S => K a b) := by
    ext a b
    exact hK a b
  rw [← hR A A' hA, ← hR B B' hB, ← map_pow R, ← map_mul R]
  rfl

end SigmaModel.TorusWeightsProof
