module

public import SigmaModel.Proofs.Exp.Invariant.Rotation
public import SigmaModel.Proofs.Exp.Invariant.MeasurableEnergy
public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Reflection
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# WeightInvariant: the sample and its invariant probability laws (L1333, L1750)
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace SigmaModel.ExpInvariant

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')

theorem chartSpin_rot (h : Amb n ≃ₗᵢ[ℝ] Amb n) (T : Sph n) (z : Amb n) :
    chartSpin (rotSpin h T) (h z) = rotSpin h (chartSpin T z) := by
  have he : tang (rotSpin h T : Amb n) (h z) = h (tang (T : Amb n) z) := tang_rot h _ _
  have hn : ‖tang (rotSpin h T : Amb n) (h z)‖ = ‖tang (T : Amb n) z‖ := by
    rw [he, h.norm_map]
  by_cases hz : ‖tang (T : Amb n) z‖ ≤ 1
  · have hz' : ‖tang (rotSpin h T : Amb n) (h z)‖ ≤ 1 := hn ▸ hz
    rw [chartSpin, dite_eq_left hz', chartSpin, dite_eq_left hz]
    apply Subtype.ext
    change √(1 - ‖tang (rotSpin h T : Amb n) (h z)‖ ^ 2) • h (T : Amb n) +
      tang (rotSpin h T : Amb n) (h z) = h (√(1 - ‖tang (T : Amb n) z‖ ^ 2) •
      (T : Amb n) + tang (T : Amb n) z)
    rw [hn, he, map_add, map_smul]
  · have hz' : ¬ ‖tang (rotSpin h T : Amb n) (h z)‖ ≤ 1 := hn ▸ hz
    rw [chartSpin, dite_eq_right hz', chartSpin, dite_eq_right hz]
    apply Subtype.ext
    exact (map_neg h (T : Amb n)).symm

variable (B : Finset G') (m : Finset (Mark G G'))

theorem withFixed_rot (h : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G' n)
    (η : Config (X.fixed B m) n) :
    X.withFixed B m (rotConfig h V) (rotConfig h η) = rotConfig h (X.withFixed B m V η) := by
  classical
  funext x
  by_cases hx : x ∈ X.fixed B m <;> simp [StepOn.withFixed, hx, rotConfig, StepOn.parent]

/-- The coordinate action rotates each site by the same orthogonal map. -/
noncomputable def rotateNoise (h : Amb n ≃ₗᵢ[ℝ] Amb n)
    (Z : X.free B m × Fin n → ℝ) : X.free B m × Fin n → ℝ :=
  fun x => h (WithLp.toLp 2 fun i => Z (x.1, i)) x.2

theorem sample_rot (h : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G' n)
    (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ) :
    X.sample B m (rotConfig h V) (rotConfig h η) (rotateNoise X B m h Z) =
      rotConfig h (X.sample B m V η Z) := by
  classical
  funext x
  have hq := withFixed_rot X B m h V η
  by_cases hx : x ∈ X.free B m
  · simp only [StepOn.sample, hx, dite_true, hq, rotConfig]
    change chartSpin (rotSpin h (X.parent V x)) _ = rotSpin h (chartSpin (X.parent V x) _)
    rw [← chartSpin_rot]
    congr 1
    have hz (y : X.free B m) :
        (WithLp.toLp 2 fun i => rotateNoise X B m h Z (y,i)) =
          h (WithLp.toLp 2 fun i => Z (y,i)) := by
      apply PiLp.ext
      intro i
      rfl
    change X.mu (rotateState h ⟨B,m,V,X.withFixed B m V η⟩) x +
      X.eps • tang (h (X.parent V x : Amb n)) (WithLp.toLp 2 fun i =>
        rotateNoise X B m h Z (⟨x,hx⟩,i)) =
      h (X.mu ⟨B,m,V,X.withFixed B m V η⟩ x +
        X.eps • tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (⟨x,hx⟩,i)))
    rw [mu_rot, hz, tang_rot, map_add, map_smul]
  · simp only [StepOn.sample, hx, dite_false, hq, rotConfig]

theorem probability_noise : IsProbabilityMeasure (X.noise n B m) := by
  classical
  unfold StepOn.noise Bg.gaussianCoords
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]

section Gaussian

open Matrix

/-- Coordinate matrix of a common orthogonal action, as in Spin/Output/GaussianRotation.lean. -/
private noncomputable def noiseMatrix {I : Type} [DecidableEq I]
    (h : Amb n ≃ₗᵢ[ℝ] Amb n) : Matrix (I × Fin n) (I × Fin n) ℝ :=
  (1 : Matrix I I ℝ) ⊗ₖ Bg.spinMatrix h.toContinuousLinearMap

private theorem spinMatrix_orthogonal (h : Amb n ≃ₗᵢ[ℝ] Amb n) :
    let A := Bg.spinMatrix h.toContinuousLinearMap
    A * Aᵀ = 1 := by
  intro A
  have he : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hv := h.inner_map_map (EuclideanSpace.basisFun (ι := Fin n) ℝ i)
      (EuclideanSpace.basisFun (ι := Fin n) ℝ j)
    rw [(EuclideanSpace.basisFun (ι := Fin n) ℝ).inner_eq_ite, PiLp.inner_apply] at hv
    simpa [A, Bg.spinMatrix, EuclideanSpace.basisFun_apply, RCLike.inner_apply, mul_comm] using hv
  exact mul_eq_one_comm.mp he

private theorem noiseMatrix_cov {I : Type} [Fintype I] [DecidableEq I]
    (h : Amb n ≃ₗᵢ[ℝ] Amb n) (C : Matrix I I ℝ) :
    noiseMatrix h * (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (noiseMatrix h)ᵀ =
      C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [noiseMatrix, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    spinMatrix_orthogonal]

private theorem noiseMatrix_apply {I : Type} [Fintype I] [DecidableEq I]
    (h : Amb n ≃ₗᵢ[ℝ] Amb n) (z : I × Fin n → ℝ) (x : I) (i : Fin n) :
    (noiseMatrix h *ᵥ z) (x,i) = h (WithLp.toLp 2 fun j => z (x,j)) i := by
  let A := Bg.spinMatrix h.toContinuousLinearMap
  have hA := Bg.Shortest.spinMatrix_toContinuousLinearMap h.toContinuousLinearMap
  have he : (A *ᵥ (fun j => z (x,j))) i = h (WithLp.toLp 2 fun j => z (x,j)) i :=
    congrArg (fun F : Amb n →L[ℝ] Amb n => F (WithLp.toLp 2 fun j => z (x,j)) i) hA
  rw [← he, mulVec, dotProduct, Fintype.sum_prod_type]
  simp [noiseMatrix, Matrix.one_apply, Matrix.mulVec, dotProduct, A, ite_mul]

private theorem gaussian_map {I : Type} [Fintype I] [DecidableEq I]
    (P A : Matrix I I ℝ) (hP : P.PosSemidef) :
    (Bg.gaussianCoords 0 P).map (fun z => A *ᵥ z) = Bg.gaussianCoords 0 (A * P * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have h := Bg.GaussianAffineImage.proof (0 : EuclideanSpace ℝ I) 0 P A hP
  change (multivariateGaussian 0 P).map (fun z => 0 + L z) =
    multivariateGaussian (0 + L 0) (A * P * Aᵀ) at h
  simp only [zero_add, map_zero] at h
  have hL : Measurable (fun z : I → ℝ => A *ᵥ z) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hE : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
  unfold Bg.gaussianCoords
  rw [Measure.map_map hL hE]
  change (multivariateGaussian 0 P).map (WithLp.ofLp ∘ L) = _
  rw [← Measure.map_map hE L.continuous.measurable, h]
  rfl

end Gaussian

theorem noise_rotate_map (h : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (X.noise n B m).map (rotateNoise X B m h) = X.noise n B m := by
  classical
  let C := X.matC B m
  let P := C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hr : rotateNoise X B m h = fun Z => noiseMatrix h *ᵥ Z := by
    funext Z x
    exact (noiseMatrix_apply h Z x.1 x.2).symm
  change (Bg.gaussianCoords 0 P).map _ = Bg.gaussianCoords 0 P
  by_cases hp : P.PosSemidef
  · rw [hr, gaussian_map _ _ hp]
    exact congrArg (Bg.gaussianCoords 0) (noiseMatrix_cov h C)
  · unfold Bg.gaussianCoords
    rw [multivariateGaussian_of_not_posSemidef _ hp]
    simp only [Measure.map_dirac, hr, Matrix.mulVec_zero]

theorem rotConfig_measure {I : Type} [Fintype I] (h : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig h : Config I n → Config I n) (productUnif I n)
      (productUnif I n) :=
  Bg.ProductRotation.proof n (fun _ : I => h)

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_chartSpin_joint {T : Ω → Sph n} {z : Ω → Amb n}
    (hT : Measurable T) (hz : Measurable z) : Measurable (fun p => chartSpin (T p) (z p)) := by
  have ht := measurable_subtype_coe.comp hT
  have hp := measurable_tang ht hz
  have he (p : Ω) : (chartSpin (T p) (z p) : Amb n) =
      if ‖tang (T p : Amb n) (z p)‖ ≤ 1 then
        √(1 - ‖tang (T p : Amb n) (z p)‖ ^ 2) • (T p : Amb n) +
          tang (T p : Amb n) (z p) else -(T p : Amb n) := by
    by_cases h : ‖tang (T p : Amb n) (z p)‖ ≤ 1
    · rw [chartSpin, dite_eq_left h, ite_eq_left h]
    · rw [chartSpin, dite_eq_right h, ite_eq_right h]
      rfl
  have hm : Measurable (fun p => (chartSpin (T p) (z p) : Amb n)) := by
    simp_rw [he]
    exact Measurable.ite (measurableSet_le hp.norm measurable_const)
      ((((measurable_const.sub (hp.norm.pow_const 2)).sqrt).smul ht).add hp) ht.neg
  exact hm.subtype_mk

theorem measurable_withFixed {V : Ω → Config G' n} {η : Ω → Config (X.fixed B m) n}
    (hV : Measurable V) (hη : Measurable η) :
    Measurable (fun p => X.withFixed B m (V p) (η p)) := by
  classical
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ X.fixed B m
  · simpa only [StepOn.withFixed, hx, dite_true] using (show Measurable (fun p => η p ⟨x,hx⟩) from
      (measurable_pi_apply (⟨x,hx⟩ : X.fixed B m)).comp hη)
  · simpa only [StepOn.withFixed, hx, dite_false] using measurable_parent X hV x

theorem measurable_noiseVector {I : Type*} {Z : Ω → I × Fin n → ℝ}
    (hZ : Measurable Z) (x : I) : Measurable (fun p => WithLp.toLp 2 fun i => Z p (x,i)) := by
  have h : Measurable (fun p i => Z p (x,i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (x,i)).comp hZ
  exact (show Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Amb n) by fun_prop).comp h

theorem measurable_sample {V : Ω → Config G' n} {η : Ω → Config (X.fixed B m) n}
    {Z : Ω → X.free B m × Fin n → ℝ} (hV : Measurable V) (hη : Measurable η)
    (hZ : Measurable Z) : Measurable (fun p => X.sample B m (V p) (η p) (Z p)) := by
  classical
  have hq := measurable_withFixed X B m hV hη
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ X.free B m
  · simp only [StepOn.sample, hx, dite_true, tangentSample]
    apply measurable_chartSpin_joint (measurable_parent X hV x)
    exact (measurable_mu X B m hq hV x).add
      ((measurable_tang (measurable_subtype_coe.comp (measurable_parent X hV x))
        (measurable_noiseVector hZ ⟨x,hx⟩)).const_smul X.eps)
  · simpa only [StepOn.sample, hx, dite_false] using
      (show Measurable (fun p => X.withFixed B m (V p) (η p) x) from
      (measurable_pi_apply x).comp hq)

theorem measurable_rotateNoise (h : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (rotateNoise X B m h) := by
  apply Measurable.of_eval
  intro x
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) x.2).measurable.comp
    ((h.continuous.measurable).comp (measurable_noiseVector measurable_id x.1))

end Measurability

end SigmaModel.ExpInvariant


