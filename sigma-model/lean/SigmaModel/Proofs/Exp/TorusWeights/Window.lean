module

public import SigmaModel.Defs.Obs.Tangent
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Reindexing restricted windows for TorusSelectionIntegral (paper L1505, L2112). -/

public section

namespace SigmaModel

open scoped Matrix

/-- Two finite window systems with the same precision entries and radius tests. -/
structure WindowCorrespondence {U V : Type} (E : Finset U) (F : Finset V)
    (A d : U → U → ℝ) (B e : V → V → ℝ) (r : ℝ) where
  equiv : E ≃ F
  precision : ∀ x y : E, B (equiv x) (equiv y) = A x y
  radius : ∀ x y : E, e (equiv x) (equiv y) ≤ r ↔ d x y ≤ r

namespace WindowCorrespondence

variable {U V : Type} [DecidableEq U] [DecidableEq V] {E : Finset U} {F : Finset V}
    {A d : U → U → ℝ} {B e : V → V → ℝ} {r : ℝ}
    (h : WindowCorrespondence E F A d B e r)

/-- The inverse of each principal window transports along the same finite equivalence. -/
theorem inv (v : ℝ) (x y : E) :
    windowInv B e F r v (h.equiv y) (h.equiv x) = windowInv A d E r v y x := by
  classical
  have hmem (z : E) :
      (h.equiv z : V) ∈ window e F r (h.equiv x) ↔ (z : U) ∈ window d E r x := by
    simp only [window, Finset.mem_filter, h.radius, (h.equiv z).property, z.property,
      true_and]
  let f : window d E r x ≃ window e F r (h.equiv x) :=
    { toFun := fun z =>
        ⟨h.equiv ⟨z, (Finset.mem_filter.mp z.property).1⟩,
          (hmem ⟨z, (Finset.mem_filter.mp z.property).1⟩).mpr z.property⟩
      invFun := fun z =>
        ⟨h.equiv.symm ⟨z, (Finset.mem_filter.mp z.property).1⟩, by
          apply (hmem _).mp
          simpa only [Equiv.apply_symm_apply] using z.property⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  unfold windowInv
  by_cases hx : (y : U) ∈ window d E r x ∧ (x : U) ∈ window d E r x
  · have hy : (h.equiv y : V) ∈ window e F r (h.equiv x) ∧
        (h.equiv x : V) ∈ window e F r (h.equiv x) :=
      ⟨(hmem y).mpr hx.1, (hmem x).mpr hx.2⟩
    rw [dite_eq_left hy, dite_eq_left hx]
    let M : Matrix (window e F r (h.equiv x)) (window e F r (h.equiv x)) ℝ :=
      Matrix.of fun a b => B a b + if a = b then v else 0
    have he : M.submatrix f f = Matrix.of (fun a b : window d E r x =>
        A a b + if a = b then v else 0) := by
      ext i j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, f.injective.eq_iff]
      congr 1
      exact h.precision _ _
    rw [← he, Matrix.inv_submatrix_equiv]
    rfl
  · have hy : ¬ ((h.equiv y : V) ∈ window e F r (h.equiv x) ∧
        (h.equiv x : V) ∈ window e F r (h.equiv x)) := by
      simpa only [hmem] using hx
    rw [dite_eq_right hy, dite_eq_right hx]

/-- The symmetrized covariance agrees on corresponding coordinates. -/
theorem cov (v : ℝ) (x y : E) :
    windowCov B e F r v (h.equiv y) (h.equiv x) = windowCov A d E r v y x := by
  simp only [windowCov, h.inv]

/-- The window diagonal logarithm agrees at each corresponding coordinate. -/
theorem log (x : E) :
    windowLog B e F r (h.equiv x) = windowLog A d E r x := by
  simp only [windowLog, h.inv]

/-- The window defect agrees as well, because the intermediate coordinates are reindexed. -/
theorem defect (v : ℝ) (x y : E) :
    windowDefect B e F r v (h.equiv y) (h.equiv x) = windowDefect A d E r v y x := by
  classical
  have hx : (h.equiv x : V) ∈ F ∧ (h.equiv y : V) ∈ F :=
    ⟨(h.equiv x).property, (h.equiv y).property⟩
  have he : ((h.equiv y : V) = (h.equiv x : V)) ↔ (y : U) = (x : U) := by
    constructor
    · intro he
      exact congrArg Subtype.val (h.equiv.injective (Subtype.ext he))
    · intro he
      exact congrArg (fun z : E => (h.equiv z : V)) (Subtype.ext he)
  simp only [windowDefect, hx.1, hx.2, x.property, y.property, and_self, ite_true, he]
  congr 1
  rw [← Finset.sum_attach F, ← Finset.sum_attach E]
  symm
  exact Fintype.sum_equiv h.equiv _ _ fun z => by
    simp only [h.precision, h.cov]
    have hz : ((h.equiv y : V) = (h.equiv z : V)) ↔ (y : U) = (z : U) := by
      constructor
      · intro hz
        exact congrArg Subtype.val (h.equiv.injective (Subtype.ext hz))
      · intro hz
        exact congrArg (fun a : E => (h.equiv a : V)) (Subtype.ext hz)
    simp only [hz]

end WindowCorrespondence
end SigmaModel
