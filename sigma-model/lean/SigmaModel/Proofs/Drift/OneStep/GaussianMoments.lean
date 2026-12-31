module

public import SigmaModel.Defs.Drift.Tensors
import SigmaModel.Proofs.Drift.PlaneMap.Polynomial
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-!
# Mixed Gaussian moments for the highest-degree prediction

L2385 and L2396. On a finite lattice, each slot of a shifted action
tensor is affine in the Gaussian coordinates. Its mixed moments are
integrable, and integrating the shift yields a smooth polynomial in the mean.
-/

public section

open MeasureTheory MvPolynomial

namespace SigmaModel.DriftMapOneStepBounds

section

variable {d m : ℕ} {X η : Type*} [Fintype X] [DecidableEq X]

private noncomputable def fieldBasis (p : X × Fin d) : X → Amb d :=
  Pi.single p.1 (EuclideanSpace.single p.2 1)

private theorem field_basis_expansion (v : X → Amb d) :
    ∑ p : X × Fin d, v p.1 p.2 • fieldBasis p = v := by
  classical
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply, fieldBasis, Pi.single_apply, Pi.smul_apply, smul_ite,
    smul_zero]
  have h (y : X) : (∑ i : Fin d, if x = y then v y i • EuclideanSpace.single i 1 else 0) =
      if x = y then v x else 0 := by
    by_cases hxy : x = y
    · subst y
      simp only [ite_true]
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v x)
    · simp [hxy]
  simp_rw [h]
  simp

private theorem slot_polynomial (B : (X → Amb d) [×m]→L[ℝ] ℝ)
    (p : Fin m → X × Fin d → MvPolynomial η ℝ) :
    ∃ q : MvPolynomial η ℝ, ∀ z (u : Fin m → X → Amb d),
      (∀ j (k : X × Fin d), (p j k).eval z = u j k.1 k.2) → q.eval z = B u := by
  classical
  refine ⟨∑ J : Fin m → X × Fin d, C (B (fun j => fieldBasis (J j))) * ∏ j, p j (J j),
    fun z u hu => ?_⟩
  simp only [eval_sum, eval_mul, eval_C, map_prod, hu]
  have he : (fun j => ∑ k : X × Fin d, u j k.1 k.2 • fieldBasis k) = u :=
    funext fun j => field_basis_expansion (u j)
  conv_rhs => rw [← he]
  rw [B.map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [B.map_smul_univ]
  exact mul_comm _ _

/-- Euclidean tangent field of the Gaussian coordinate vector. -/
@[expose] def noiseField (z : X × Fin d → ℝ) : X → Amb d :=
  fun x => WithLp.toLp 2 (fun i => z (x, i))

/-- Replacing any collection of Gaussian slots by a deterministic field preserves
integrability of the action tensor. -/
theorem gaussian_tensor_integrable (B : (X → Amb d) [×m]→L[ℝ] ℝ)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) (v : X → Amb d) (s : Finset (Fin m)) :
    Integrable (fun z => B (s.piecewise (fun _ => v) (fun _ => noiseField z)))
      (Bg.gaussianCoords 0 S) := by
  classical
  obtain ⟨p, hp⟩ := slot_polynomial B
    (fun j k => if j ∈ s then C (v k.1 k.2) else MvPolynomial.X k)
  refine (Bg.WickStep.integrableEval S p).congr (Filter.Eventually.of_forall fun z => hp z _ ?_)
  intro j k
  by_cases hj : j ∈ s
  · simp [Finset.piecewise, hj]
  · simp only [Finset.piecewise, ite_eq_right hj, eval_X]
    rfl

/-- The Gaussian expectation of the translated action is smooth in the translation. -/
theorem gaussian_shifted_tensor_smooth (B : (X → Amb d) [×m]→L[ℝ] ℝ)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun v : X → Amb d =>
      ∫ z, B ((fun _ => v) + fun _ => noiseField z) ∂Bg.gaussianCoords 0 S) := by
  let p (_ : Fin m) (k : X × Fin d) : MvPolynomial ((X × Fin d) ⊕ (X × Fin d)) ℝ :=
    MvPolynomial.X (.inl k) + MvPolynomial.X (.inr k)
  obtain ⟨q, hq⟩ := slot_polynomial B p
  obtain ⟨r, hr⟩ := DriftPlaneMap.gaussian_integral_polynomial S q
  have hEq (v : X → Amb d) :
      (∫ z, B ((fun _ => v) + fun _ => noiseField z) ∂Bg.gaussianCoords 0 S) =
        r.eval (fun k => v k.1 k.2) := by
    rw [← hr]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => (hq _ _ fun j k => ?_).symm
    simp only [p, eval_add, eval_X, Sum.elim_inl, Sum.elim_inr]
    rfl
  simp_rw [hEq]
  apply DriftPlaneMap.polynomial_contDiff
  intro k
  let l : (X → Amb d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k.2).comp (ContinuousLinearMap.proj k.1)
  exact l.contDiff

end

end SigmaModel.DriftMapOneStepBounds
