module

public import SigmaModel.Proofs.Exp.TransferBound.DensityLaw
public import SigmaModel.Proofs.Exp.TransferBound.Projection
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Exp.TransferBound.Augmented

/-!
# Mixed-coordinate expression of the local Gaussian integral (L1507–L1514)

The additional radial Gaussian has no effect on the spin readout. Its covariance is the
identity on the radial directions; its quadratic term in the transported density is fixed.
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix
open scoped Matrix ENNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The inverse rotation of the raw ambient Gaussian coordinates. -/
@[expose] def inverseRotationMatrix (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ :=
  siteMatrix (fun i => (R i).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Centered covariance before removing the dependent radial coordinates. -/
@[expose] def inverseRotationCov (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (C : Matrix ι ι ℝ) :
    Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ :=
  inverseRotationMatrix R * componentwise n C * (inverseRotationMatrix R)ᵀ

/-- The nonsingular extension of the tangent covariance by independent radial coordinates. -/
@[expose] def extendedCov (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (C : Matrix ι ι ℝ) :
    Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ :=
  let P := projectionMatrix T
  P * inverseRotationCov R C * P + (1 - P)

theorem inverseRotationCov_lower (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (C : Matrix ι ι ℝ) (γ : ℝ) (h : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (inverseRotationCov R C - γ • 1).PosSemidef :=
  projected_covariance_lower C (inverseRotationMatrix R) γ h (rotationMatrix_orthogonal R)

theorem extendedCov_lower (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (C : Matrix ι ι ℝ) (γ : ℝ) (hγ : γ ≤ 1) (h : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (extendedCov T R C - γ • 1).PosSemidef :=
  augmented_lower _ _ (projectionMatrix_hermitian T) (projectionMatrix_idem T) γ hγ
    (inverseRotationCov_lower R C γ h)

theorem extendedCov_posDef (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (C : Matrix ι ι ℝ) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (h : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (extendedCov T R C).PosDef := by
  have hG := extendedCov_lower T R C γ hγ₁ h
  have hp : (γ • (1 : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  convert hp.add_posSemidef hG using 1
  abel

/-- Read spins in the moving frames on a raw ambient-coordinate field. -/
@[expose] def rotateRead (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : ι → Amb n) : Config ι n :=
  fun i => rotatedSphere (R i) (chartSpin (T i) (v i))

open Classical in
/-- Read the same spins in fixed coordinates, with held physical spins unchanged. -/
@[expose] def heldRead (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : ι → Amb n) : Config ι n :=
  fun i => if i ∈ S then chartSpin (T i) (v i) else rotateRead T R v i

omit [Fintype ι] [DecidableEq ι] in
theorem rotateRead_measurable (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (rotateRead T R) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (rotatedSphere (R i)) :=
    ((R i).continuous.measurable.comp measurable_subtype_coe).subtype_mk
  exact h.comp ((chartSpin_measurable (T i)).comp (measurable_pi_apply i))

omit [Fintype ι] in
theorem heldRead_measurable (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (heldRead T S R) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simpa only [heldRead, hi, ite_true, Function.comp_def] using
      (chartSpin_measurable (T i)).comp (measurable_pi_apply i)
  · simpa only [heldRead, hi, ite_false, Function.comp_def] using
      (measurable_pi_apply i).comp (rotateRead_measurable T R)

omit [Fintype ι] in
theorem rotateRead_transport (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8) :
    rotateRead T R (transportField T S R v) = heldRead T S R v := by
  classical
  funext i
  by_cases hi : i ∈ S
  · apply Subtype.ext
    simp only [rotateRead, transportField, hi, ite_true, heldRead, rotatedSphere]
    exact heldCoordinate_spin (T i) (R i) (v i) (transport_good T S R hR i hi _ (hv i hi))
  · simp [rotateRead, transportField, hi, heldRead]

/-- The readout is constant in the independent radial coordinates. -/
theorem rotateRead_projection (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : AmbientIndex ι n → ℝ) :
    rotateRead T R (unflatten (projectionMatrix T *ᵥ v)) =
      rotateRead T R (unflatten v) := by
  rw [← flatten_unflatten v, projectionMatrix_action, unflatten_flatten, unflatten_flatten]
  funext i
  simp only [rotateRead]
  congr 1
  apply chartSpin_congr_proj
  exact tangL_idem (T i) _

/-- The mean after moving back to the base frame. -/
@[expose] def frameMean (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n) : ι → Amb n :=
  fun i => (R i).symm (m i)

/-- The log Gaussian exponent after the fixed-spin chart transport. -/
@[expose] def movingExponent (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : ι → Amb n) (g : ℝ) (C : Matrix ι ι ℝ) (v : ι → Amb n) : ℝ :=
  let G := extendedCov T R C
  let y := flatten (fun i => g⁻¹ • (transportField T S R v i - frameMean R m i))
  (- (1 / 2 : ℝ)) * (Real.log G.det + y ⬝ᵥ (G⁻¹ *ᵥ y))

/-- The ordinary raw spin sample, with the rotated pole at each site. -/
@[expose] def movedSample (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n)
    (g : ℝ) (w : AmbientIndex ι n → ℝ) : Config ι n :=
  fun i => chartSpin (rotatedSphere (R i) (T i)) (m i + g • unflatten w i)

theorem movedSample_raw (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n)
    (g : ℝ) (w : AmbientIndex ι n → ℝ) :
    movedSample T R m g w = rotateRead T R
      (unflatten (flatten (frameMean R m) + (g • inverseRotationMatrix R) *ᵥ w)) := by
  rw [Matrix.smul_mulVec, ← flatten_unflatten w]
  rw [inverseRotationMatrix, siteMatrix_action]
  funext i
  apply Subtype.ext
  change ((chartSpin (rotatedSphere (R i) (T i)) (m i + g • unflatten w i) : Sph n) : Amb n) =
    R i (chartSpin (T i) (unflatten _ i) : Amb n)
  have he : unflatten (flatten (frameMean R m) +
      g • flatten (fun i => (R i).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (unflatten w i))) i = (R i).symm (m i + g • unflatten w i) := by
    simp only [unflatten, flatten, Pi.add_apply, Pi.smul_apply, frameMean, map_add, map_smul]
    rfl
  rw [he, ← chartSpin_isometry (R i) (T i) (rotatedSphere (R i) (T i)) rfl,
    LinearIsometryEquiv.apply_symm_apply]


private theorem rotated_gaussian_law (T : ι → Sph n)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n)
    (g : ℝ) (C : Matrix ι ι ℝ) (hC : C.PosDef)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (Φ : Config ι n → W) (hΦ : Measurable Φ) :
    (∫ Z, Φ (movedSample T R m g Z) ∂Bg.gaussianCoords 0 (componentwise n C)) =
      ∫ w, Φ (rotateRead T R (unflatten w)) ∂
        Bg.gaussianCoords (flatten (frameMean R m)) ((g ^ 2) • extendedCov T R C) := by
  let α := AmbientIndex ι n
  let M := inverseRotationMatrix R
  let P := projectionMatrix T
  let C' := inverseRotationCov R C
  let G := extendedCov T R C
  let b := flatten (frameMean R m)
  let f : (α → ℝ) → W := fun z => Φ (rotateRead T R (unflatten z))
  let L : (α → ℝ) → α → ℝ := fun z => b + (g • M) *ᵥ z
  have hC' : C'.PosSemidef :=
    by simpa only [C', inverseRotationCov, M, conjTranspose_eq_transpose_of_trivial] using
      (componentwise_posDef (n := n) hC).posSemidef.mul_mul_conjTranspose_same M
  have hf : Measurable f :=
    hΦ.comp ((rotateRead_measurable T R).comp unflatten_preserves_volume.measurable)
  have hL : Measurable L := by unfold L Matrix.mulVec dotProduct; fun_prop
  have hmap := affine_gaussian_coords 0 b (componentwise n C)
    (componentwise_posDef (n := n) hC).posSemidef (g • M)
  simp only [Matrix.mulVec_zero, add_zero, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two] at hmap
  have he (z : α → ℝ) : Φ (movedSample T R m g z) = f (L z) := by
    rw [movedSample_raw]
  have hproj (z : α → ℝ) : f (P *ᵥ z) = f z := by
    unfold f P
    rw [rotateRead_projection]
  have hP : Measurable (fun z : α → ℝ => P *ᵥ z) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hLaw := augmented_projection_law P C' (projectionMatrix_hermitian T)
    (projectionMatrix_idem T) hC' b g
  dsimp only at hLaw
  calc
    _ = ∫ z, f (L z) ∂Bg.gaussianCoords 0 (componentwise n C) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∫ z, f z ∂Bg.gaussianCoords b ((g ^ 2) • C') := by
      rw [← integral_map hL.aemeasurable hf.aestronglyMeasurable]
      exact congrArg (fun μ => ∫ z, f z ∂μ) hmap
    _ = ∫ z, f (P *ᵥ z) ∂Bg.gaussianCoords b ((g ^ 2) • C') :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (hproj z).symm)
    _ = ∫ z, f z ∂(Bg.gaussianCoords b ((g ^ 2) • C')).map (fun z => P *ᵥ z) :=
      (integral_map hP.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ z, f (P *ᵥ z) ∂Bg.gaussianCoords b ((g ^ 2) • G) := by
      rw [← hLaw, integral_map hP.aemeasurable hf.aestronglyMeasurable]
      rfl
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hproj)

/-- The ordinary density formula written in product ambient coordinates. -/
theorem ambient_gaussian_density {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (G : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ) (hG : G.PosDef)
    (b : ι → Amb n) (g : ℝ) (hg : 0 < g)
    (f : (ι → Amb n) → W) (hf : Measurable f) :
    (∫ z, f (unflatten z) ∂Bg.gaussianCoords (flatten b) ((g ^ 2) • G)) =
      gaussianScale (Fintype.card (AmbientIndex ι n)) g •
        ∫ v, Real.exp (-(1 / 2 : ℝ) * (Real.log G.det +
          flatten (fun i => g⁻¹ • (v i - b i)) ⬝ᵥ
            (G⁻¹ *ᵥ flatten (fun i => g⁻¹ • (v i - b i))))) • f v := by
  let α := AmbientIndex ι n
  let p : (α → ℝ) → ℝ := fun z =>
    let y := g⁻¹ • (z - flatten b)
    Real.exp (-(1 / 2 : ℝ) * (Real.log G.det + y ⬝ᵥ (G⁻¹ *ᵥ y)))
  have hp : Measurable p := by unfold p dotProduct Matrix.mulVec; fun_prop
  let c := gaussianScale (Fintype.card α) g
  have hc : 0 < c := gaussianScale_pos _ hg
  let h : (ι → Amb n) → W := fun v => p (flatten v) • f v
  have hh : Measurable h := by
    have hflat : Measurable (flatten (ι := ι) (n := n)) := by
      apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply i.2).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable.comp (measurable_pi_apply i.1))
    exact (hp.comp hflat).smul hf
  rw [scaled_gaussian_density G hG (flatten b) g hg]
  have hm : Measurable (fun z => ENNReal.ofReal (c * p z)) :=
    (hp.const_mul c).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  have he (z : α → ℝ) : (ENNReal.ofReal (c * p z)).toReal • f (unflatten z) =
      c • (p z • f (unflatten z)) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_pos _).le), smul_smul]
  simp only [he]
  rw [integral_smul]
  congr 1
  change (∫ z, p z • f (unflatten z)) = ∫ v, h v
  rw [← unflatten_preserves_volume.map_eq,
    integral_map unflatten_preserves_volume.measurable.aemeasurable hh.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [h])

private theorem chart_weight_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (Φ : Config ι n → W) (F : (ι → Amb n) → ℝ)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    (∫ v, F v • Φ (rotateRead T R v)) =
      ∫ v in transportDomain T S,
        (F (transportField T S R v) * |(fderiv ℝ (transportField T S R) v).det|) •
          Φ (heldRead T S R v) := by
  let h : (ι → Amb n) → W := fun v => F v • Φ (rotateRead T R v)
  have hcap' : Function.support h ⊆ transportField T S R '' transportDomain T S := by
    intro v hv
    apply transport_coverage_cap T S R v hR
    have hn : Φ (rotateRead T R v) ≠ 0 := fun hz => hv (by simp [h, hz])
    have hh := hcap _ hn
    intro i hi
    exact hh i hi
  change (∫ v, h v) = _
  rw [transportField_integral T S R (transport_good T S R hR) h hcap']
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (transportDomain_open T S).measurableSet] with v hv
  simp only [h, rotateRead_transport T S R v hv hR, smul_smul]
  rw [mul_comm]

/-- Express the Gaussian integral after holding selected physical spins fixed. -/
theorem mixed_gaussian_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n)
    (g : ℝ) (hg : 0 < g) (C : Matrix ι ι ℝ) (hC : C.PosDef)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hcl : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (Φ : Config ι n → W) (hΦ : Measurable Φ)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    (∫ Z, Φ (movedSample T R m g Z) ∂Bg.gaussianCoords 0 (componentwise n C)) =
      gaussianScale (Fintype.card (AmbientIndex ι n)) g •
        ∫ v in transportDomain T S,
          (Real.exp (movingExponent T S R m g C v) *
            |(fderiv ℝ (transportField T S R) v).det|) • Φ (heldRead T S R v) := by
  rw [rotated_gaussian_law T R m g C hC Φ hΦ]
  have hG := extendedCov_posDef T R C γ hγ hγ₁ hcl
  rw [ambient_gaussian_density _ hG (frameMean R m) g hg
    (fun v => Φ (rotateRead T R v)) (hΦ.comp (rotateRead_measurable T R))]
  congr 1
  exact chart_weight_integral T S R Φ (fun v => Real.exp (-(1 / 2 : ℝ) *
      (Real.log (extendedCov T R C).det +
      flatten (fun i => g⁻¹ • (v i - frameMean R m i)) ⬝ᵥ
        ((extendedCov T R C)⁻¹ *ᵥ flatten (fun i => g⁻¹ • (v i - frameMean R m i))))))
    hR hcap

end

end SigmaModel.DensityTransferBound
