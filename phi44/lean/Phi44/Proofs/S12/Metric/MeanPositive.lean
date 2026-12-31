module

public import Phi44.Defs.S7.Torus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Positivity and symmetry of the averaged form

The pointwise transported form is positive and symmetric. Its entry
integrals give a positive symmetric mean, used in Step 6 of Lemma 12.2
to convert the form upper bound to an entry upper bound.
-/

open Filter MeasureTheory Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {μ : Measure Ω}

/-- An entrywise integral preserves symmetry and positivity of a form. -/
public theorem metric_mean_form_positive (A : Ω → Matrix X X ℝ)
    (hInt : ∀ x y, Integrable (fun ω => A ω x y) μ)
    (hA : ∀ ω, (A ω).IsSymm ∧ FormLE 0 (A ω)) :
    let M := Matrix.of fun x y => ∫ ω, A ω x y ∂μ
    M.IsSymm ∧ FormLE 0 M := by
  intro M
  constructor
  · change Mᵀ = M
    ext x y
    simp only [transpose_apply, M, Matrix.of_apply]
    congr 1
    funext ω
    exact (hA ω).1.apply x y
  · intro v
    rw [zero_mulVec, dotProduct_zero]
    have hi (x y) : Integrable (fun ω => v x * A ω x y * v y) μ :=
      ((hInt x y).const_mul _).mul_const _
    have he : v ⬝ᵥ (M *ᵥ v) = ∫ ω, v ⬝ᵥ (A ω *ᵥ v) ∂μ := by
      simp only [dot_mulVec_eq_sum_sum, M, Matrix.of_apply]
      rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi x y))]
      simp_rw [integral_finsetSum _ (fun x _ => hi x _), integral_mul_const, integral_const_mul]
    rw [he]
    apply integral_nonneg
    intro ω
    change (0 : ℝ) ≤ v ⬝ᵥ (A ω *ᵥ v)
    simpa only [zero_mulVec, dotProduct_zero] using (hA ω).2 v

end Phi44.Proofs
