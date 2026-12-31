module

public import SigmaModel.Proofs.Bg.Laws.Poly.PolyGroupAverage
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Averaging local spin polynomials over the full orthogonal group (L6623).
The matrix action and compactness arguments adapt the existing special-orthogonal
constructions in `SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit` and
`SigmaModel.Proofs.Bg.Sphere.Group.Compact` to include both components.
-/

public section

open MeasureTheory Matrix
open scoped Matrix InnerProductSpace

namespace SigmaModel.MassPlaneSlab

private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private theorem compact_O (n : ℕ) : CompactSpace (O n) := by
  let M := Matrix (Fin n) (Fin n) ℝ
  have hc : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set M) := by
    convert isClosed_eq (continuous_id.mul continuous_id.matrix_transpose :
      Continuous fun A : M => A * Aᵀ) continuous_const using 1
    ext A
    exact Matrix.mem_orthogonalGroup_iff _ _
  let cube : Set M := Set.univ.pi (fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1)
  have hcube : IsCompact cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine isCompact_iff_compactSpace.mp (hcube.of_isClosed_subset hc ?_)
  intro A hA
  have hA' := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hA
  intro i _ j _
  have hii := congrArg (fun B : M => B i i) hA'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  have hs : (A i j) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [pow_two, one_pow, ← hii]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq' hs zero_le_one

private theorem topological_O (n : ℕ) : IsTopologicalGroup (O n) := by
  exact { continuous_mul := (continuous_subtype_val.comp continuous_fst |>.matrix_mul
              (continuous_subtype_val.comp continuous_snd)).subtype_mk _
          continuous_inv := (continuous_subtype_val.matrix_transpose).subtype_mk _ }

private theorem mul_apply {n : ℕ} (g h : O n) (v : Amb n) :
    Matrix.toEuclideanLin (g * h).1 v =
      Matrix.toEuclideanLin g.1 (Matrix.toEuclideanLin h.1 v) := by
  change Matrix.toEuclideanLin (g.1 * h.1) v = _
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem norm_apply {n : ℕ} (g : O n) (v : Amb n) :
    ‖Matrix.toEuclideanLin g.1 v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 g.2
  change inner ℝ x ((Matrix.toEuclideanLin g.1ᵀ ∘ₗ Matrix.toEuclideanLin g.1) y) = _
  rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]

private noncomputable def action {n : ℕ} (g : O n) : Amb n ≃ₗᵢ[ℝ] Amb n where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin g.1)
    (Matrix.toEuclideanLin g⁻¹.1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← mul_apply, mul_inv_cancel]
      simp [Matrix.toLpLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← mul_apply, inv_mul_cancel]
      simp [Matrix.toLpLin_one])
  norm_map' := norm_apply g

private theorem action_surjective (n : ℕ) : Function.Surjective (action (n := n)) := by
  intro u
  let A := Matrix.toEuclideanLin.symm u.toLinearEquiv.toLinearMap
  have hA : Matrix.toEuclideanLin A = u.toLinearEquiv.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have horth : Aᵀ * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA]
    ext1 x
    apply ext_inner_left ℝ
    simp [LinearMap.adjoint_inner_right, LinearIsometryEquiv.inner_map_map]
  refine ⟨⟨A, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 horth⟩, ?_⟩
  apply LinearIsometryEquiv.ext
  intro v
  exact LinearMap.congr_fun hA v

private theorem continuous_action {n : ℕ} (v : Amb n) :
    Continuous fun g : O n => action g v := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  exact (L.continuous.comp continuous_subtype_val).clm_apply continuous_const

/-- Averaging a real spin polynomial over all orthogonal transformations keeps its
finite coordinates and contracts its L² error to an almost everywhere invariant test. -/
theorem invariant_polynomial {ι : Type*} [Countable ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hμ : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig g) μ μ)
    (F : Config ι n → ℝ) (hF : MemLp F 2 μ)
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, (fun q => F (rotConfig g q)) =ᵐ[μ] F)
    (I : Finset ι) (p : MvPolynomial (I × Fin n) ℝ) :
    ∃ p' : MvPolynomial (I × Fin n) ℝ,
      (∀ g q, Bg.spinPolynomial I p' (rotConfig g q) = Bg.spinPolynomial I p' q) ∧
      eLpNorm (fun q => Bg.spinPolynomial I p' q - F q) 2 μ ≤
        eLpNorm (fun q => Bg.spinPolynomial I p q - F q) 2 μ := by
  let : CompactSpace (O n) := compact_O n
  let : IsTopologicalGroup (O n) := topological_O n
  let : MeasurableSpace (O n) := borel _
  let : BorelSpace (O n) := ⟨rfl⟩
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) := by
    change SecondCountableTopology (Fin n → Fin n → ℝ)
    infer_instance
  let : SecondCountableTopology (O n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let K : TopologicalSpace.PositiveCompacts (O n) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let haar := (Measure.haarMeasure K).inv
  let : IsProbabilityMeasure haar := ⟨by
    rw [Measure.inv_apply, Set.inv_univ]
    exact Measure.haarMeasure_self (K₀ := K)⟩
  let : haar.IsMulRightInvariant := by
    unfold haar
    infer_instance
  obtain ⟨p', -, hi, he⟩ := Bg.PolyGroupAverage.proof ι ℝ (O n) haar n action
    (fun g h v => mul_apply g h v) continuous_action I p
  refine ⟨p', ?_, he μ F hF (fun g => hμ (action g)) (fun g => hInv (action g))⟩
  intro g q
  obtain ⟨a, rfl⟩ := action_surjective n g
  exact hi a q

end SigmaModel.MassPlaneSlab
