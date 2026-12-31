module

public import SigmaModel.Proofs.Exp.TransferBound.RelativeMoving
public import SigmaModel.Proofs.Exp.TransferBound.WeightedIntegral

/-!
# Base measure comparison for DensityTransferBound (L1507–L1514)

The polynomial and test at the base output depend only on the projected field.
The independent radial Gaussian therefore contributes no moment cost.
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg
open scoped Matrix ENNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
theorem transportField_refl (T : ι → Sph n) (S : Finset ι)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S) :
    transportField T S (fun _ => LinearIsometryEquiv.refl ℝ (Amb n)) v = v := by
  classical
  funext i
  by_cases hi : i ∈ S
  · simp only [transportField, hi, ite_true]
    exact heldCoordinate_refl (T i) ((hv i hi).le.trans (by norm_num))
  · simp [transportField, hi]

omit [Fintype ι] in
theorem transportField_det_refl (T : ι → Sph n) (S : Finset ι)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S) :
    |(fderiv ℝ (transportField T S (fun _ => LinearIsometryEquiv.refl ℝ (Amb n))) v).det| = 1 := by
  have he : transportField T S (fun _ => LinearIsometryEquiv.refl ℝ (Amb n)) =ᶠ[nhds v] id :=
    Filter.mem_of_superset ((transportDomain_open T S).mem_nhds hv)
      (fun w hw => transportField_refl T S w hw)
  rw [he.fderiv_eq, fderiv_id]
  simp [ContinuousLinearMap.det]

/-- The Gaussian reference law for the base raw coordinate, including independent radial noise. -/
def baseAmbientLaw (T : ι → Sph n) (m : ι → Amb n) (g : ℝ) (C : Matrix ι ι ℝ) :
    Measure (AmbientIndex ι n → ℝ) :=
  gaussianCoords (flatten m) ((g ^ 2) •
    extendedCov T (fun _ => LinearIsometryEquiv.refl ℝ (Amb n)) C)

/-- The normalized log density at the base output. -/
theorem base_weight_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ι → Sph n) (S : Finset ι) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : E → ι → Amb n) (g : ℝ) (Q : Matrix ι ι ℝ)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S)
    (hR : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n)) :
    movingWeight T S R m g Q v 0 =
      Real.exp (-(1 / 2 : ℝ) *
        (Real.log (extendedCov T (R 0) Q).det +
          (g⁻¹ • (flatten v - flatten (m 0))) ⬝ᵥ
            ((extendedCov T (R 0) Q)⁻¹ *ᵥ (g⁻¹ • (flatten v - flatten (m 0)))))) := by
  have hr : R 0 = fun _ => LinearIsometryEquiv.refl ℝ (Amb n) := funext hR
  rw [movingWeight, hr, transportField_det_refl T S v hv, mul_one, movingExponent,
    transportField_refl T S v hv]
  rfl

/-- At the base output the projected Gaussian equals the original projected noise law. -/
theorem base_projected_law (T : ι → Sph n) (m : ι → Amb n) (g : ℝ)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    (baseAmbientLaw T m g C).map (fun w => projectionMatrix T *ᵥ w) =
      (gaussianCoords 0 (componentwise n C)).map
        (fun w => projectionMatrix T *ᵥ (flatten m + g • w)) := by
  let P := projectionMatrix T
  let R : ι → Amb n ≃ₗᵢ[ℝ] Amb n := fun _ => LinearIsometryEquiv.refl ℝ (Amb n)
  have hR : inverseRotationMatrix R = 1 := by
    unfold inverseRotationMatrix
    exact siteMatrix_one
  have hG : extendedCov T R C = P * componentwise n C * P + (1 - P) := by
    simp [extendedCov, inverseRotationCov, hR, P]
  have hS : (componentwise n C).PosSemidef :=
    hC.kronecker Matrix.PosSemidef.one
  unfold baseAmbientLaw
  rw [show (fun _ : ι => LinearIsometryEquiv.refl ℝ (Amb n)) = R from rfl, hG]
  rw [augmented_projection_law P _ (projectionMatrix_hermitian T) (projectionMatrix_idem T)
    hS (flatten m) g]
  have h := affine_gaussian_coords 0 (flatten m) _ hS
    (g • (1 : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ))
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, add_zero,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_two] at h
  change _ = (gaussianCoords 0 (componentwise n C)).map
    ((fun w => P *ᵥ w) ∘ (fun w => flatten m + g • w))
  rw [← Measure.map_map]
  · rw [h]
  · unfold Matrix.mulVec dotProduct
    fun_prop
  · fun_prop

/-- Transfer the integrable reference majorant to the chart density at the base output. -/
theorem base_majorant {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (ν : Measure Ω)
    (T : ι → Sph n) (S : Finset ι) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : E → ι → Amb n) (g : ℝ) (hg : 0 < g) (C : Matrix ι ι ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (Q : Ω → AmbientIndex ι n → ℝ) (hQ : Measurable Q)
    (hLaw : (baseAmbientLaw T (m 0) g C).map (fun w => projectionMatrix T *ᵥ w) = ν.map Q)
    (H : (AmbientIndex ι n → ℝ) → ℝ) (hH : AEStronglyMeasurable H (ν.map Q))
    (hH₀ : ∀ w, 0 ≤ H w) (Φ : Ω → ℝ) (hΦ : Integrable Φ ν)
    (hBound : ∀ᵐ Z ∂ν, H (Q Z) ≤ Φ Z) :
    let c := gaussianScale (Fintype.card (AmbientIndex ι n)) g
    let p := fun v => movingWeight T S R m g C v 0 * H (projectionMatrix T *ᵥ flatten v)
    Integrable p (volume.restrict (transportDomain T S)) ∧
      c * (∫ v in transportDomain T S, p v) ≤ ∫ Z, Φ Z ∂ν := by
  intro c p
  classical
  let α := AmbientIndex ι n
  let P := projectionMatrix T
  let G := extendedCov T (R 0) C
  let b := flatten (m 0)
  let q : (α → ℝ) → ℝ := fun w =>
    Real.exp (-(1 / 2 : ℝ) * (Real.log G.det +
      (g⁻¹ • (w - b)) ⬝ᵥ (G⁻¹ *ᵥ (g⁻¹ • (w - b)))))
  let f : (α → ℝ) → ℝ := fun w => H (P *ᵥ w)
  have hG := extendedCov_posDef T (R 0) C γ hγ hγ₁ hC
  have hc : 0 < c := gaussianScale_pos _ hg
  have hq : Measurable q := by unfold q dotProduct Matrix.mulVec; fun_prop
  have hP : Measurable (fun w : α → ℝ => P *ᵥ w) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨hi, hb⟩ := projected_majorant (baseAmbientLaw T (m 0) g C) ν
    (fun w => P *ᵥ w) Q hP hQ hLaw H hH hH₀ Φ hΦ hBound
  have hr : R 0 = fun _ => LinearIsometryEquiv.refl ℝ (Amb n) := funext hR
  have hμ : baseAmbientLaw T (m 0) g C =
      volume.withDensity (fun w => ENNReal.ofReal (c * q w)) := by
    unfold baseAmbientLaw
    rw [← hr, scaled_gaussian_density G hG b g hg]
  rw [hμ] at hi hb
  have he (w : α → ℝ) : (ENNReal.ofReal (c * q w)).toReal • f w = (c * q w) * f w := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_pos _).le), smul_eq_mul]
  have hfin : ∀ᵐ w ∂(volume : Measure (α → ℝ)), ENNReal.ofReal (c * q w) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi' : Integrable (fun w => (c * q w) * f w) := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (hq.const_mul c).ennreal_ofReal hfin).mp hi
    change Integrable (fun w => (ENNReal.ofReal (c * q w)).toReal • f w) volume at h
    simpa only [he] using h
  rw [integral_withDensity_eq_integral_toReal_smul (hq.const_mul c).ennreal_ofReal hfin] at hb
  change (∫ w, (ENNReal.ofReal (c * q w)).toReal • f w) ≤ _ at hb
  simp only [he] at hb
  let h : (ι → Amb n) → ℝ := fun v => (c * q (flatten v)) * f (flatten v)
  have hm := unflatten_preserves_volume (ι := ι) (n := n)
  have he' : (fun w => h (unflatten w)) = fun w => (c * q w) * f w := by
    funext w
    simp [h, flatten_unflatten]
  have hh : Integrable h := by
    let e := (MeasurableEquiv.curry ι (Fin n) ℝ).trans
      (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin n → ℝ))
    apply (hm.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (fun w => h (unflatten w)) volume
    rw [he']
    exact hi'
  have hp : ∀ v ∈ transportDomain T S, c * p v = h v := by
    intro v hv
    rw [show p v = movingWeight T S R m g C v 0 * f (flatten v) from rfl,
      base_weight_formula T S R m g C v hv hR]
    dsimp [h, q, G, b]
    ring
  have hp' : Integrable (fun v => c * p v) (volume.restrict (transportDomain T S)) :=
    hh.restrict.congr ((ae_restrict_mem (transportDomain_open T S).measurableSet).mono
      fun v hv => (hp v hv).symm)
  refine ⟨?_, ?_⟩
  · have h := hp'.const_mul c⁻¹
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    change c⁻¹ * (c * p v) = p v
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · rw [← integral_const_mul]
    calc
      _ = ∫ v in transportDomain T S, h v :=
        integral_congr_ae ((ae_restrict_mem (transportDomain_open T S).measurableSet).mono hp)
      _ ≤ ∫ v, h v := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun v => mul_nonneg
          (mul_nonneg hc.le (Real.exp_pos _).le) (hH₀ _)) hh
      _ = ∫ w, (c * q w) * f w := by
        rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
          (by rw [hm.map_eq]; exact hh.aestronglyMeasurable)]
        rw [he']
      _ ≤ _ := hb

end

end SigmaModel.DensityTransferBound
