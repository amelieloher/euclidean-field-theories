module

public import SigmaModel.Defs.Geom.Profile
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Invariance of the continuum half Dirichlet energy density under rigid motions of the
source plane. General facts, used for JoinContDeleteOne, P2:L4152–4154 and L4509 (a phase
or reflection of a round profile is an orthogonal change of frame). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.JoinContDeleteOne

private theorem sum_norm_sq_apply_eq_adjoint {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (d : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F) (L : E →L[ℝ] F) :
    ∑ i, ‖L (d i)‖ ^ 2 = ∑ k, ‖ContinuousLinearMap.adjoint L (f k)‖ ^ 2 := by
  have h1 (i : ι) :
      ‖L (d i)‖ ^ 2 = ∑ k, ⟪ContinuousLinearMap.adjoint L (f k), d i⟫_ℝ ^ 2 := by
    rw [← f.sum_sq_inner_right (L (d i))]
    simp only [ContinuousLinearMap.adjoint_inner_left]
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => d.sum_sq_inner_left _

/-- The Hilbert–Schmidt square of a linear map does not depend on the orthonormal basis. -/
theorem sum_norm_sq_apply_orthonormalBasis {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) (L : E →L[ℝ] F) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ j, ‖L (c j)‖ ^ 2 := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  rw [sum_norm_sq_apply_eq_adjoint b (stdOrthonormalBasis ℝ F),
    sum_norm_sq_apply_eq_adjoint c (stdOrthonormalBasis ℝ F)]

/-- An orthogonal change of the source frame commutes with the energy density. -/
theorem insertionEnergyDensity_comp_isometry (q : E2 → Amb 3) (O : E2 ≃ₗᵢ[ℝ] E2) (x : E2) :
    insertionEnergyDensity (fun y => q (O y)) x = insertionEnergyDensity q (O x) := by
  have hf : fderiv ℝ (fun y => q (O y)) x =
      (fderiv ℝ q (O x)).comp (O.toContinuousLinearEquiv : E2 →L[ℝ] E2) :=
    O.toContinuousLinearEquiv.comp_right_fderiv
  have h := sum_norm_sq_apply_orthonormalBasis
    ((EuclideanSpace.basisFun (Fin 2) ℝ).map O) (EuclideanSpace.basisFun (Fin 2) ℝ)
    (fderiv ℝ q (O x))
  simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] at h
  unfold insertionEnergyDensity
  rw [hf]
  exact congrArg (· / 2) h

/-- A translation of the source commutes with the energy density. -/
theorem insertionEnergyDensity_comp_sub (q : E2 → Amb 3) (z x : E2) :
    insertionEnergyDensity (fun y => q (y - z)) x = insertionEnergyDensity q (x - z) := by
  unfold insertionEnergyDensity
  rw [fderiv_comp_sub]

/-- The energy density vanishes where the field is locally constant. -/
theorem insertionEnergyDensity_eq_zero_of_eventuallyEq_const {q : E2 → Amb 3} {c : Amb 3}
    {x : E2} (h : q =ᶠ[nhds x] fun _ => c) : insertionEnergyDensity q x = 0 := by
  unfold insertionEnergyDensity
  rw [h.fderiv_eq]
  simp

end SigmaModel.JoinContDeleteOne
