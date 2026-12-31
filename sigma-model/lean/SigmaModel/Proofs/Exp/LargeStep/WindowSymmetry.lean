module

public import SigmaModel.Statements.Exp.Prediction

/-!
# Reindexing finite covariance windows (Margins, L1378–L1394)
-/

public section

open scoped Matrix

namespace SigmaModel.Margins

theorem windowCov_turn {V : Type} [DecidableEq V] (A A' d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (x y : V) (e : V ≃ V) (hA : ∀ a b, A' (e a) (e b) = A a b)
    (hd : ∀ a b, d (e a) (e b) = d a b) :
    windowCov A' d (E.map e.toEmbedding) r v (e x) (e y) =
      windowCov A d E r v x y := by
  classical
  -- The two precision matrices use different names but agree after reindexing.
  have hWin (a b : V) :
      windowInv A' d (E.map e.toEmbedding) r v (e a) (e b) = windowInv A d E r v a b := by
    have hm (z : V) : e z ∈ window d (E.map e.toEmbedding) r (e b) ↔ z ∈ window d E r b := by
      simp [window, hd]
    let f : window d E r b ≃ window d (E.map e.toEmbedding) r (e b) :=
      { toFun z := ⟨e z, (hm z).2 z.2⟩
        invFun z := ⟨e.symm z, (hm _).1 (by simpa only [Equiv.apply_symm_apply] using z.2)⟩
        left_inv z := Subtype.ext (e.symm_apply_apply z)
        right_inv z := Subtype.ext (e.apply_symm_apply z) }
    unfold windowInv
    by_cases h : a ∈ window d E r b ∧ b ∈ window d E r b
    · have h' : e a ∈ window d (E.map e.toEmbedding) r (e b) ∧
        e b ∈ window d (E.map e.toEmbedding) r (e b) := ⟨(hm a).2 h.1, (hm b).2 h.2⟩
      rw [dite_eq_left h', dite_eq_left h]
      let M : Matrix (window d (E.map e.toEmbedding) r (e b))
        (window d (E.map e.toEmbedding) r (e b)) ℝ :=
        Matrix.of fun x y => A' x y + if x = y then v else 0
      have he : M.submatrix f f = Matrix.of (fun x y : window d E r b =>
          A x y + if x = y then v else 0) := by
        ext x y
        simp [M, Matrix.submatrix, hA, f]
      rw [← he, Matrix.inv_submatrix_equiv]
      rfl
    · have h' : ¬ (e a ∈ window d (E.map e.toEmbedding) r (e b) ∧
        e b ∈ window d (E.map e.toEmbedding) r (e b)) := by
        simpa only [hm] using h
      rw [dite_eq_right h', dite_eq_right h]
  unfold windowCov
  rw [hWin x y, hWin y x]

end SigmaModel.Margins
