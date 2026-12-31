module

public import SigmaModel.Proofs.Exp.TransferBound.StepChart
public import SigmaModel.Proofs.Exp.TransferBound.BaseMeasure
public import SigmaModel.Proofs.Exp.TransferBound.Budget

/-!
# Base sample majorant for DensityTransferBound (L1488–L1491)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg Classical
open scoped Matrix

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (B : Finset G') (μ : Finset (Mark G G'))
  (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (V : Config G' n)
  {j : ℕ} (A : Fin j → G' → Skew n)

open Classical in
/-- Coordinate of a reference sample in the retained tangent field. -/
@[expose] def stepProjected (hI : I ⊆ X.free B μ)
    (Z : X.free B μ × Fin n → ℝ) : AmbientIndex I n → ℝ :=
  projectionMatrix (stepPoles X I V) *ᵥ
    (flatten (stepMean X B μ η I V A 0) + X.eps • marginalCoords X B μ I hI Z)

theorem stepProjected_measurable (hI : I ⊆ X.free B μ) :
    Measurable (stepProjected X B μ η I V A hI) := by
  classical
  have hm := marginalCoords_measurable X B μ I hI
  unfold stepProjected Matrix.mulVec dotProduct
  fun_prop

theorem stepProjected_law (hI : I ⊆ X.free B μ) (hC : (X.matC B μ).PosSemidef) :
    (baseAmbientLaw (stepPoles X I V) (stepMean X B μ η I V A 0)
      X.eps (marginalCov X B μ I hI)).map
        (fun w => projectionMatrix (stepPoles X I V) *ᵥ w) =
      (X.noise n B μ).map (stepProjected X B μ η I V A hI) := by
  classical
  have hQ : (marginalCov X B μ I hI).PosSemidef := by
    unfold marginalCov
    exact hC.submatrix _
  rw [base_projected_law _ _ _ _ hQ]
  rw [← marginalCoords_law X B μ I hI hC]
  rw [Measure.map_map]
  · rfl
  · unfold Matrix.mulVec dotProduct
    fun_prop
  · exact marginalCoords_measurable X B μ I hI

theorem stepMean_base_projected :
    projectionMatrix (stepPoles X I V) *ᵥ flatten (stepMean X B μ η I V A 0) =
      flatten (stepMean X B μ η I V A 0) := by
  classical
  rw [projectionMatrix_action]
  congr 1
  funext i
  have h := stepMean_tangent X B μ η I V A 0 i
  rw [stepFrames_zero] at h
  change inner ℝ (stepPoles X I V i : Amb n) (stepMean X B μ η I V A 0 i) = 0 at h
  rw [tang, h, zero_smul, sub_zero]

/-- Standardized tangent field at the projected reference sample. -/
theorem stepProjected_standard (hI : I ⊆ X.free B μ) (hg : 0 < X.eps)
    (Z : X.free B μ × Fin n → ℝ) :
    X.eps⁻¹ • (stepProjected X B μ η I V A hI Z - flatten (stepMean X B μ η I V A 0)) =
      projectionMatrix (stepPoles X I V) *ᵥ marginalCoords X B μ I hI Z := by
  classical
  rw [stepProjected, Matrix.mulVec_add, Matrix.mulVec_smul,
    stepMean_base_projected X B μ η I V A]
  rw [add_comm, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]

/-- The sum of squared retained tangent coordinates is the prescribed Y. -/
theorem stepProjected_moment (hI : I ⊆ X.free B μ) (hg : 0 < X.eps)
    (Z : X.free B μ × Fin n → ℝ) :
    (∑ p, (X.eps⁻¹ • (stepProjected X B μ η I V A hI Z -
      flatten (stepMean X B μ η I V A 0))) p ^ 2) =
      ∑ x : X.free B μ, if x.1 ∈ I then
        ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖ ^ 2 else 0 := by
  classical
  rw [stepProjected_standard X B μ η I V A hI hg Z,
    ← flatten_unflatten (marginalCoords X B μ I hI Z),
    projectionMatrix_action, Fintype.sum_prod_type]
  simp only [flatten, ← EuclideanSpace.real_norm_sq_eq]
  let e := freeEmbedding X B μ I hI
  symm
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : I))
  · intro x hx
    exact Finset.mem_univ _
  · intro a ha b hb hab
    exact Subtype.ext (congrArg (fun i : I => (i : G)) hab)
  · intro i _
    exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩, by rfl⟩
  · intro x hx
    simp only [stepPoles, unflatten, marginalCoords, freeEmbedding]
    rfl

private theorem unflatten_affine {κ : Type} (v w : κ → Amb n) (g : ℝ)
    (i : κ) : unflatten (flatten v + g • flatten w) i = v i + g • w i := by
  apply WithLp.ofLp_injective
  funext k
  rfl

private theorem stepMean_zero (i : I) :
    stepMean X B μ η I V A 0 i = X.mu ⟨B,μ,V,X.withFixed B μ V η⟩ i := by
  have hr : rotateSpins A 0 V = V := by
    funext y
    apply Subtype.ext
    rw [← frameRotation_spin, frameRotation_zero]
  simp only [stepMean, hr]

private theorem marginal_unflatten (hI : I ⊆ X.free B μ)
    (Z : X.free B μ × Fin n → ℝ) (i : I) :
    unflatten (marginalCoords X B μ I hI Z) i =
      WithLp.toLp 2 (fun k => Z (freeEmbedding X B μ I hI i,k)) := by
  rfl

/-- Reading the projected field at the base output gives the same spins as the sample. -/
theorem stepProjected_read (hI : I ⊆ X.free B μ)
    (Z : X.free B μ × Fin n → ℝ) :
    (fun i : I => chartSpin (stepPoles X I V i)
      (unflatten (stepProjected X B μ η I V A hI Z) i)) =
      (fun i : I => X.sample B μ V η Z i) := by
  classical
  funext i
  rw [stepProjected, Matrix.mulVec_add, Matrix.mulVec_smul,
    stepMean_base_projected X B μ η I V A,
    ← flatten_unflatten (marginalCoords X B μ I hI Z), projectionMatrix_action,
    unflatten_affine, stepMean_zero, marginal_unflatten]
  rw [StepOn.sample]
  dsimp only
  rw [dite_eq_left (hI i.property), tangentSample]
  rfl

end

end SigmaModel.DensityTransferBound



