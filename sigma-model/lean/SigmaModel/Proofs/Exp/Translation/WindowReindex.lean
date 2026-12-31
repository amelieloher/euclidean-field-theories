module

public import SigmaModel.Defs.Obs.Tangent
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Reindexing windows and their resolvents for WeightTranslation (L1157–L1194, L1752). -/

public section

open scoped Matrix

namespace SigmaModel.ExpTranslation

variable {V : Type} [DecidableEq V]

theorem windowInv_reindex (A d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (e : V ≃ V) (hA : ∀ x y, A (e x) (e y) = A x y)
    (hd : ∀ x y, d (e x) (e y) = d x y) (x y : V) :
    windowInv A d (E.map e.toEmbedding) r v (e x) (e y) =
      windowInv A d E r v x y := by
  classical
  have hm (z : V) : e z ∈ window d (E.map e.toEmbedding) r (e y) ↔
      z ∈ window d E r y := by
    simp [window, hd]
  let f : window d E r y ≃ window d (E.map e.toEmbedding) r (e y) :=
    e.subtypeEquiv (fun z => (hm z).symm)
  unfold windowInv
  by_cases h : x ∈ window d E r y ∧ y ∈ window d E r y
  · have h' : e x ∈ window d (E.map e.toEmbedding) r (e y) ∧
        e y ∈ window d (E.map e.toEmbedding) r (e y) := ⟨(hm x).2 h.1, (hm y).2 h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    let M : Matrix (window d (E.map e.toEmbedding) r (e y))
        (window d (E.map e.toEmbedding) r (e y)) ℝ :=
      Matrix.of fun x y => A x y + if x = y then v else 0
    have he : M.submatrix f f = Matrix.of (fun x y : window d E r y =>
        A x y + if x = y then v else 0) := by
      ext i j
      simp [M, Matrix.submatrix, hA, f]
    rw [← he, Matrix.inv_submatrix_equiv]
    rfl
  · have h' : ¬ (e x ∈ window d (E.map e.toEmbedding) r (e y) ∧
        e y ∈ window d (E.map e.toEmbedding) r (e y)) := by
      simpa only [hm] using h
    rw [dite_eq_right h', dite_eq_right h]

theorem windowCov_reindex (A d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (e : V ≃ V) (hA : ∀ x y, A (e x) (e y) = A x y)
    (hd : ∀ x y, d (e x) (e y) = d x y) (x y : V) :
    windowCov A d (E.map e.toEmbedding) r v (e x) (e y) = windowCov A d E r v x y := by
  simp only [windowCov, windowInv_reindex A d E r v e hA hd]

theorem windowLog_reindex (A d : V → V → ℝ) (E : Finset V) (r : ℝ)
    (e : V ≃ V) (hA : ∀ x y, A (e x) (e y) = A x y)
    (hd : ∀ x y, d (e x) (e y) = d x y) (x : V) :
    windowLog A d (E.map e.toEmbedding) r (e x) = windowLog A d E r x := by
  simp only [windowLog, windowInv_reindex A d E r _ e hA hd]

theorem windowDefect_reindex (A d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (e : V ≃ V) (hA : ∀ x y, A (e x) (e y) = A x y)
    (hd : ∀ x y, d (e x) (e y) = d x y) (x y : V) :
    windowDefect A d (E.map e.toEmbedding) r v (e x) (e y) =
      windowDefect A d E r v x y := by
  classical
  simp only [windowDefect, Finset.mem_map, Equiv.toEmbedding_apply, e.injective.eq_iff,
    exists_eq_right, Finset.sum_map, hA, windowCov_reindex A d E r v e hA hd]

theorem walkDiag_reindex (A B A' B' : V → V → ℝ) (E : Finset V) (j : ℕ)
    (e : V ≃ V) (hA : ∀ x y, A' (e x) (e y) = A x y)
    (hB : ∀ x y, B' (e x) (e y) = B x y) (x : V) :
    walkDiag (E.map e.toEmbedding) A' B' j (e x) = walkDiag E A B j x := by
  classical
  have hm (z : V) : z ∈ E ↔ e z ∈ E.map e.toEmbedding := by simp
  let f : E ≃ E.map e.toEmbedding := e.subtypeEquiv hm
  unfold walkDiag
  by_cases hx : x ∈ E
  · rw [dite_eq_left ((hm x).1 hx), dite_eq_left hx]
    let R := Matrix.reindexRingEquiv ℝ f.symm
    have hR (K K' : V → V → ℝ) (hK : ∀ x y, K' (e x) (e y) = K x y) :
        R (Matrix.of fun a b : E.map e.toEmbedding => K' a b) =
          Matrix.of (fun a b : E => K a b) := by
      ext i k
      exact hK i k
    rw [← hR A A' hA, ← hR B B' hB, ← map_pow R, ← map_mul R]
    rfl
  · rw [dite_eq_right (fun h => hx ((hm x).2 h)), dite_eq_right hx]

end SigmaModel.ExpTranslation

