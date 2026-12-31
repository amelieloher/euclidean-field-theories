module

public import SigmaModel.Proofs.Moves.Bridge
public import SigmaModel.Proofs.Cal.RestrictedLipschitz.SphereLipschitz
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A bound on the area Jacobian of a map which moves few coordinates

If `F` fixes all coordinates outside `Mv` and the derivatives of the moved coordinates along the
moved coordinates are at most `B`, then the area Jacobian of `F` is bounded in terms of `B` and
the number of moved coordinates only. Used for `CalRestrictedLipschitz` (P2:L4803–4813).
-/

public section

open SigmaModel.Compact Set Module

namespace SigmaModel.CalRestrictedLipschitz

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The determinant of a matrix which is the identity outside the rows of `p`. -/
private theorem abs_det_le_of_rows {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ)
    (p : m → Prop) [DecidablePred p] (hid : ∀ i, ¬p i → ∀ j, A i j = if i = j then 1 else 0)
    {x : ℝ} (hx : ∀ i j, p i → p j → |A i j| ≤ x) :
    |A.det| ≤ (Fintype.card {i // p i}).factorial * x ^ Fintype.card {i // p i} := by
  have h0 : ∀ i, ¬p i → ∀ j, p j → A i j = 0 := by
    intro i hi j hj
    rw [hid i hi, ite_eq_right]
    rintro rfl
    exact hi hj
  have h1 : A.toSquareBlockProp (fun i => ¬p i) = 1 := by
    ext i j
    change A i.val j.val = (1 : Matrix {i // ¬p i} {i // ¬p i} ℝ) i j
    rw [hid i.val i.property, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det A p h0, h1, Matrix.det_one, mul_one]
  have h := Matrix.det_le (A := A.toSquareBlockProp p) (abv := AbsoluteValue.abs) (x := x)
    (fun i j => hx i.val j.val i.property j.property)
  rwa [nsmul_eq_mul] at h

/-- The determinant of a linear map of fields which is the identity outside `Mv`. -/
private theorem abs_det_le_of_fields (L : (I → Amb n) →ₗ[ℝ] (I → Amb n)) (Mv : Finset I)
    (hfixed : ∀ i ∉ Mv, ∀ h : I → Amb n, L h i = h i) {x : ℝ}
    (hmoved : ∀ i ∈ Mv, ∀ j ∈ Mv, ∀ h : Amb n, ‖h‖ ≤ 1 → ‖L (Pi.single j h) i‖ ≤ x) :
    |LinearMap.det L| ≤ (Mv.card * n).factorial * x ^ (Mv.card * n) := by
  obtain ⟨b, hbsingle, hentry⟩ : ∃ b : Basis (I × Fin n) ℝ (I → Amb n),
      (∀ j : I × Fin n, b j = Pi.single j.1 (EuclideanSpace.basisFun (Fin n) ℝ j.2)) ∧
      ∀ i j : I × Fin n, LinearMap.toMatrix b b L i j = (L (b j) i.1) i.2 := by
    refine ⟨(Pi.basis fun _ : I => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
      (Equiv.sigmaEquivProd I (Fin n)), fun j => ?_, fun i j => ?_⟩
    · rw [Basis.reindex_apply]
      change (Pi.basis fun _ : I => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) ⟨j.1, j.2⟩ = _
      rw [Pi.basis_apply, OrthonormalBasis.coe_toBasis]
    · rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply]
      change (Pi.basis fun _ : I => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).repr _
        ⟨i.1, i.2⟩ = _
      rw [Pi.basis_repr, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hcard : Fintype.card {i : I × Fin n // i.1 ∈ Mv} = Mv.card * n := by
    have e : {i : I × Fin n // i.1 ∈ Mv} ≃ ↥Mv × Fin n :=
      { toFun := fun i => (⟨i.val.1, i.property⟩, i.val.2)
        invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have key : ∀ A : Matrix (I × Fin n) (I × Fin n) ℝ,
      (∀ i : I × Fin n, i.1 ∉ Mv → ∀ j, A i j = if i = j then 1 else 0) →
      (∀ i j : I × Fin n, i.1 ∈ Mv → j.1 ∈ Mv → |A i j| ≤ x) →
      |A.det| ≤ (Mv.card * n).factorial * x ^ (Mv.card * n) := by
    intro A h1 h2
    have h := abs_det_le_of_rows A (fun i => i.1 ∈ Mv) h1 h2
    rwa [hcard] at h
  rw [← LinearMap.det_toMatrix b]
  refine key _ ?_ ?_
  · intro i hi j
    rw [hentry, hfixed i.1 hi, hbsingle]
    obtain ⟨i1, i2⟩ := i
    obtain ⟨j1, j2⟩ := j
    by_cases h : i1 = j1
    · subst h
      rw [Pi.single_eq_same, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      simp [Prod.ext_iff]
    · rw [Pi.single_eq_of_ne h, ite_eq_right]
      · simp
      · simp [Prod.ext_iff, h]
  · intro i j hi hj
    rw [hentry, hbsingle, ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ?_
    exact hmoved i.1 hi j.1 hj _ (le_of_eq (OrthonormalBasis.norm_eq_one _ _))

section

variable (F : Config I n → Config I n) (q : Config I n)
  (hF : ∀ i, DifferentiableAt ℝ (normalizedExtension (fun p => (F p i : Amb n)))
    (Bg.ambientConfig q))

omit [DecidableEq I] in
include hF in
/-- The derivative of the radial lift at a unit configuration. -/
private theorem hasFDerivAt_radial :
    HasFDerivAt (radialMap F) (ContinuousLinearMap.pi fun i =>
      ‖Bg.ambientConfig q i‖ •
          fderiv ℝ (normalizedExtension (fun p => (F p i : Amb n))) (Bg.ambientConfig q) +
        (fderiv ℝ (fun v : I → Amb n => ‖v i‖) (Bg.ambientConfig q)).smulRight
          (normalizedExtension (fun p => (F p i : Amb n)) (Bg.ambientConfig q)))
      (Bg.ambientConfig q) := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  have hne : Bg.ambientConfig q i ≠ 0 := (ambient_mem_chart q).1 i
  have hnorm : DifferentiableAt ℝ (fun v : I → Amb n => ‖v i‖) (Bg.ambientConfig q) :=
    (differentiableAt_apply i (Bg.ambientConfig q)).norm ℝ hne
  exact hnorm.hasFDerivAt.smul (hF i).hasFDerivAt

omit [DecidableEq I] in
include hF in
/-- Coordinates which `F` fixes are fixed by the derivative. -/
private theorem fderiv_radial_fixed (i : I) (hi : ∀ p, F p i = p i) (h : I → Amb n) :
    fderiv ℝ (radialMap F) (Bg.ambientConfig q) h i = h i := by
  have hrad := (hasFDerivAt_radial F q hF).differentiableAt
  have h1 : (fun v => radialMap F v i) =ᶠ[nhds (Bg.ambientConfig q)] fun v => v i := by
    filter_upwards [isOpen_chart.mem_nhds (ambient_mem_chart q)] with v hv
    have hv' : ∀ j, v j ≠ 0 := hv.1
    unfold radialMap normalizedExtension
    rw [dite_eq_left hv']
    simp only [hi]
    change ‖v i‖ • (‖v i‖⁻¹ • v i) = v i
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (hv' i))]
  have h2 := (hasFDerivAt_pi'.mp hrad.hasFDerivAt) i
  have h3 := h2.congr_of_eventuallyEq h1.symm
  have h4 := h3.unique (hasFDerivAt_apply i (Bg.ambientConfig q))
  exact congrArg (fun T : (I → Amb n) →L[ℝ] Amb n => T h) h4

include hF in
/-- A bound for the derivative of the radial lift along one coordinate. -/
private theorem norm_fderiv_radial_le (i j : I) {B : ℝ} (h : Amb n) (hh : ‖h‖ ≤ 1)
    (hder : ‖fderiv ℝ (normalizedExtension (fun p => (F p i : Amb n))) (Bg.ambientConfig q)
      (Pi.single j h)‖ ≤ B) :
    ‖fderiv ℝ (radialMap F) (Bg.ambientConfig q) (Pi.single j h) i‖ ≤ 1 + B := by
  have h1 : fderiv ℝ (radialMap F) (Bg.ambientConfig q) (Pi.single j h) i =
      ‖Bg.ambientConfig q i‖ •
          fderiv ℝ (normalizedExtension (fun p => (F p i : Amb n))) (Bg.ambientConfig q)
            (Pi.single j h) +
        fderiv ℝ (fun v : I → Amb n => ‖v i‖) (Bg.ambientConfig q) (Pi.single j h) •
          normalizedExtension (fun p => (F p i : Amb n)) (Bg.ambientConfig q) := by
    rw [(hasFDerivAt_radial F q hF).fderiv]
    rfl
  have h2 : ‖Bg.ambientConfig q i‖ = 1 := by
    change ‖(q i : Amb n)‖ = 1
    simp
  have h3 : normalizedExtension (fun p => (F p i : Amb n)) (Bg.ambientConfig q) =
      (F q i : Amb n) := ext_ambient (fun p => (F p i : Amb n)) q
  have h4 : ‖fderiv ℝ (fun v : I → Amb n => ‖v i‖) (Bg.ambientConfig q)‖ ≤
      ((1 : NNReal) : ℝ) := by
    refine norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul fun u v => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← dist_eq_norm]
    exact dist_le_pi_dist u v i
  have h5 : ‖Pi.single (M := fun _ : I => Amb n) j h‖ ≤ 1 := by
    rw [Pi.norm_single]
    exact hh
  have h6 : ‖fderiv ℝ (fun v : I → Amb n => ‖v i‖) (Bg.ambientConfig q) (Pi.single j h)‖ ≤ 1 := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [NNReal.coe_one] at h4
    exact (mul_le_mul h4 h5 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [h1, h2, one_smul, h3, add_comm (1 : ℝ)]
  refine (norm_add_le _ _).trans (add_le_add hder ?_)
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
  exact h6

end

/-- **Jacobian bound.** -/
theorem areaJac_le_of_moving (F : Config I n → Config I n) (Mv : Finset I)
    (hfix : ∀ q i, i ∉ Mv → F q i = q i) (q : Config I n)
    (hF : ∀ i, DifferentiableAt ℝ (normalizedExtension (fun p => (F p i : Amb n)))
      (Bg.ambientConfig q))
    {B : ℝ} (hder : ∀ i ∈ Mv, ∀ j ∈ Mv, ∀ h : Amb n, ‖h‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension (fun p => (F p i : Amb n))) (Bg.ambientConfig q)
        (Pi.single j h)‖ ≤ B) :
    areaJac F q ≤ (Mv.card * n).factorial * (1 + B) ^ (Mv.card * n) :=
  abs_det_le_of_fields (fderiv ℝ (radialMap F) (Bg.ambientConfig q)).toLinearMap Mv
    (fun i hi h => fderiv_radial_fixed F q hF i (fun p => hfix p i hi) h)
    (fun i hi j hj h hh => norm_fderiv_radial_le F q hF i j h hh (hder i hi j hj h hh))

end SigmaModel.CalRestrictedLipschitz
