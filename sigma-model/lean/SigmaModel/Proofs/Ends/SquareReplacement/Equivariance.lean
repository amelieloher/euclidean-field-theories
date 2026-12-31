module

public import SigmaModel.Proofs.Ends.SquareReplacement.Rule

/-! Conjugation of square replacement marks by orthogonal maps (P2:L1769). -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage
open scoped InnerProductSpace

namespace SigmaModel.CompactSquareReplacement
noncomputable section

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev matrix := (Matrix.toEuclideanLin : Mat ≃ₗ[ℝ] (Amb 3 →ₗ[ℝ] Amb 3)).symm

private theorem matrix_mul (a b : Amb 3 →ₗ[ℝ] Amb 3) :
    matrix (a.comp b) = matrix a * matrix b := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  simp

private theorem matrix_orthogonal (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    matrix a.toLinearEquiv.toLinearMap ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  let A := matrix a.toLinearEquiv.toLinearMap
  apply (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (Matrix.toEuclideanLin A).adjoint.comp (Matrix.toEuclideanLin A) = LinearMap.id
  have hA : Matrix.toEuclideanLin A = a.toLinearEquiv.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  rw [hA]
  ext1 x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
  exact a.inner_map_map y x

private theorem mul_matrix_symm (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    matrix a.toLinearEquiv.toLinearMap * matrix a.symm.toLinearEquiv.toLinearMap = 1 := by
  rw [← matrix_mul]
  have h : a.toLinearEquiv.toLinearMap.comp a.symm.toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => a.apply_symm_apply v
  rw [h]
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_one]
  exact LinearEquiv.apply_symm_apply _ _

private def conjugate (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (g : G) : G := by
  let A := matrix a.toLinearEquiv.toLinearMap
  let B := matrix a.symm.toLinearEquiv.toLinearMap
  refine ⟨A * g.1 * B, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩⟩
  · exact mul_mem (mul_mem (matrix_orthogonal a)
      (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1) (matrix_orthogonal a.symm)
  · rw [Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2,
      mul_one, ← Matrix.det_mul, mul_matrix_symm, Matrix.det_one]

private theorem conjugate_continuous (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    Continuous (conjugate a) :=
  ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const).subtype_mk _

private theorem conjugate_inverse (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (g : G) :
    conjugate a.symm (conjugate a g) = g := by
  apply Subtype.ext
  let A := matrix a.toLinearEquiv.toLinearMap
  let B := matrix a.symm.toLinearEquiv.toLinearMap
  have h : B * A = 1 := mul_matrix_symm a.symm
  change B * (A * g.1 * B) * A = g.1
  calc
    _ = (B * A) * g.1 * (B * A) := by simp only [mul_assoc]
    _ = _ := by rw [h, one_mul, mul_one]

private def conjugation (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) : G ≃* G where
  toFun := conjugate a
  invFun := conjugate a.symm
  left_inv := conjugate_inverse a
  right_inv := conjugate_inverse a.symm
  map_mul' g h := by
    apply Subtype.ext
    let A := matrix a.toLinearEquiv.toLinearMap
    let B := matrix a.symm.toLinearEquiv.toLinearMap
    have hBA : B * A = 1 := mul_matrix_symm a.symm
    change A * (g.1 * h.1) * B = (A * g.1 * B) * (A * h.1 * B)
    calc
      _ = (A * g.1) * ((B * A) * h.1) * B := by rw [hBA, one_mul, mul_assoc A g.1 h.1]
      _ = _ := by simp only [mul_assoc]

private theorem conjugation_preserves (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) :
    MeasurePreserving (conjugate a)
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) := by
  let K := (⊤ : TopologicalSpace.PositiveCompacts G)
  let μ := Measure.haarMeasure K
  have hm := (conjugate_continuous a).measurable
  have hH : (μ.map (conjugate a)).IsHaarMeasure :=
    (conjugation a).isHaarMeasure_map μ (conjugate_continuous a) (conjugate_continuous a.symm)
  refine ⟨hm, ((Measure.haarMeasure_eq_iff K (μ.map (conjugate a))).2 ?_).symm⟩
  rw [show (K : Set G) = Set.univ from rfl, Measure.map_apply hm MeasurableSet.univ]
  exact Measure.haarMeasure_self (K₀ := K)

private theorem rotate_conjugate (a : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (g : G) (q : Sph 3) :
    rotate (conjugate a g) (rotSpin a q) = rotSpin a (rotate g q) := by
  apply Subtype.ext
  change Matrix.toEuclideanLin
    (matrix a.toLinearEquiv.toLinearMap * g.1 * matrix a.symm.toLinearEquiv.toLinearMap)
    (a (q : Amb 3)) = a (Matrix.toEuclideanLin g.1 (q : Amb 3))
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  simp [LinearMap.comp_apply]

variable {R : ℕ} [NeZero R]

theorem rule_equivariant (y : Site R R) (r D : ℕ)
    {w : Config (Site R R ⊕ Site R R) 3 → ℝ} {Bw : ℕ → ℝ}
    (hw : SquareWeight w y r D Bw) : (rule y r D w).RotationEquivariant := by
  intro a
  let e : G ≃ₜ G :=
    ⟨(conjugation a).toEquiv, conjugate_continuous a, conjugate_continuous a.symm⟩
  let E := Homeomorph.piCongrRight fun _ : ball y r => e
  have hE : MeasurePreserving E (marks y r) (marks y r) :=
    measurePreserving_pi _ _ fun _ => conjugation_preserves a
  have ht (O : ball y r → G) (q : Config (Site R R) 3) :
      turn y r (E O) (rotConfig a q) = rotConfig a (turn y r O q) := by
    funext x
    by_cases hx : x ∈ ball y r
    · rw [turn_in _ _ hx]
      change rotate (conjugate a (O ⟨x, hx⟩)) (rotSpin a (q x)) =
        rotSpin a (turn y r O q x)
      rw [turn_in _ _ hx, rotate_conjugate]
    · rw [turn_out _ _ hx]
      change rotSpin a (q x) = rotSpin a (turn y r O q x)
      rw [turn_out _ _ hx]
  refine ⟨E, hE, fun (s : Config (Site R R) 3 × Config Empty 3) (O : ball y r → G) =>
    ⟨rfl, rfl, ?_, Prod.ext (ht O s.1) rfl⟩⟩
  change w (joinState (rotConfig a s.1, turn y r (E O) (rotConfig a s.1))) =
    w (joinState (s.1, turn y r O s.1))
  rw [ht]
  have he (q q' : Config (Site R R) 3) :
      joinState (rotConfig a q, rotConfig a q') = rotConfig a (joinState (q, q')) := by
    funext x
    cases x <;> rfl
  rw [he]
  exact hw.2.2.1 a _

end
end SigmaModel.CompactSquareReplacement
