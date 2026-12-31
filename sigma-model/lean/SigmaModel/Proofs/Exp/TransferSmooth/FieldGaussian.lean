module

public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import Mathlib.MeasureTheory.Integral.Pi

/-! Lebesgue coordinates for the ambient Gaussian in `DensityTransferSmooth` (L1333, L1514).
The volume argument follows the coordinate equivalence in
`SigmaModel/Proofs/Obs/Gaussian/TangentIntegral.lean`. -/

public section

namespace SigmaModel.TransferSmooth

open Matrix MeasureTheory GaussianCoordinates
open scoped Matrix ENNReal

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem curry_volume :
    MeasurePreserving (MeasurableEquiv.curry ι (Fin n) ℝ) volume volume := by
  let e := MeasurableEquiv.curry ι (Fin n) ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,
    (Measure.pi_eq (μ := fun _ : ι × Fin n => volume) fun s _ => ?_).symm⟩
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : Fin n => s (i, j))) := by
    ext f
    simp [e, Prod.forall]
  rw [he]
  change Measure.pi (fun _ : ι => volume) _ = _
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  exact Measure.pi_pi _ _

/-- Flattening and unflattening the ambient coordinates preserve volume. -/
theorem unflatten_volume :
    MeasurePreserving (unflatten (ι := ι) (n := n)) volume volume := by
  let e := MeasurableEquiv.piCongrRight (fun _ : ι =>
    MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have he : MeasurePreserving e := volume_preserving_pi
    (fun _ => PiLp.volume_preserving_toLp _)
  exact curry_volume.trans he

variable [DecidableEq ι]

/-- The density relative to product Lebesgue measure in the ambient field space. -/
@[expose] def fieldDensity (C : Matrix ι ι ℝ) (v : ι → Amb n) : ℝ :=
  let S := componentwise n C
  (Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card (AmbientIndex ι n) : ℝ) / 2))⁻¹ *
    Real.exp (-(flatten v ⬝ᵥ (S⁻¹ *ᵥ flatten v)) / 2)

/-- Ambient Gaussian integration can use the ordinary product Lebesgue integral. -/
theorem gaussian_field_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : Matrix ι ι ℝ) (hC : C.PosDef) (f : (ι → Amb n) → W) :
    (∫ z, f (unflatten z) ∂Bg.gaussianCoords 0 (componentwise n C)) =
      ∫ v, fieldDensity C v • f v := by
  let S := componentwise n C
  let p (z : AmbientIndex ι n → ℝ) := ENNReal.ofReal
    ((Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card (AmbientIndex ι n) : ℝ) / 2))⁻¹ *
      Real.exp (-(z ⬝ᵥ (S⁻¹ *ᵥ z)) / 2))
  have hp : Measurable p := by
    unfold p dotProduct mulVec
    fun_prop
  have htop : ∀ᵐ z ∂(volume : Measure (AmbientIndex ι n → ℝ)), p z < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [Bg.GaussianDensity.proof 0 _ (componentwise_posDef hC)]
  simp only [sub_zero]
  change ∫ z, f (unflatten z) ∂volume.withDensity p = _
  rw [integral_withDensity_eq_integral_toReal_smul hp htop]
  have he (z : AmbientIndex ι n → ℝ) : (p z).toReal = fieldDensity C (unflatten z) := by
    unfold p fieldDensity
    rw [flatten_unflatten, ENNReal.toReal_ofReal (by positivity)]
  simp only [he]
  let e := (MeasurableEquiv.curry ι (Fin n) ℝ).trans
    (MeasurableEquiv.piCongrRight (fun _ : ι => MeasurableEquiv.toLp 2 (Fin n → ℝ)))
  exact unflatten_volume.integral_comp e.measurableEmbedding (fun v => fieldDensity C v • f v)

/-- The Gaussian precision, as a continuous bilinear form on the field space. -/
def fieldPrecision (C : Matrix ι ι ℝ) : (ι → Amb n) →L[ℝ] (ι → Amb n) →L[ℝ] ℝ :=
  let coord (p : AmbientIndex ι n) : (ι → Amb n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p.2).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp
        (ContinuousLinearMap.proj p.1))
  ∑ i, ∑ j, ((componentwise n C)⁻¹ i j) •
    (coord i).smulRight (coord j)

theorem fieldPrecision_apply (C : Matrix ι ι ℝ) (v w : ι → Amb n) :
    fieldPrecision C v w = flatten v ⬝ᵥ ((componentwise n C)⁻¹ *ᵥ flatten w) := by
  simp only [fieldPrecision, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum,
    flatten]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (componentwise n C)⁻¹ i j * ((v i.1).ofLp i.2 * (w j.1).ofLp j.2) =
    (v i.1).ofLp i.2 * ((componentwise n C)⁻¹ i j * (w j.1).ofLp j.2)
  ring

theorem fieldPrecision_pos (C : Matrix ι ι ℝ) (hC : C.PosDef) (v : ι → Amb n) (hv : v ≠ 0) :
    0 < fieldPrecision C v v := by
  rw [fieldPrecision_apply]
  have hn : flatten v ≠ 0 := by
    intro h
    apply hv
    have h' := congrArg (unflatten (n := n) (ι := ι)) h
    have hzero : unflatten (0 : AmbientIndex ι n → ℝ) = 0 := by
      funext i; rfl
    simpa only [unflatten_flatten, hzero] using h'
  simpa only [star_trivial] using (componentwise_posDef (n := n) hC).inv.dotProduct_mulVec_pos hn

omit [DecidableEq ι] in
/-- The wider Gaussian used for domination is integrable in product ambient coordinates. -/
theorem integrable_wideGaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ι → Amb n => Real.exp (-a * ‖v‖ ^ 2)) := by
  let b := a / (Fintype.card (AmbientIndex ι n) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  let f := fun v : ι → Amb n => Real.exp (-a * ‖v‖ ^ 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  apply (unflatten_volume.integrable_comp hf.aestronglyMeasurable).mp
  have hi : Integrable (fun z : AmbientIndex ι n → ℝ =>
      ∏ i, Real.exp (-b * (z i) ^ 2)) :=
    Integrable.fintype_prod (f := fun _ => fun z : ℝ => Real.exp (-b * z ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hb)
  have hsum (z : AmbientIndex ι n → ℝ) :
      ∑ i, (z i) ^ 2 ≤ Fintype.card (AmbientIndex ι n) * ‖unflatten z‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : AmbientIndex ι n, ‖unflatten z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h₁ : ‖z i‖ ≤ ‖unflatten z i.1‖ :=
          PiLp.norm_apply_le (unflatten z i.1) i.2
        have h₂ := h₁.trans (norm_le_pi_norm (unflatten z) i.1)
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      _ = _ := by simp [nsmul_eq_mul]
  apply hi.mono' (hf.aestronglyMeasurable.comp_measurable unflatten_volume.measurable)
  filter_upwards with z
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (hsum z) hb.le
  have hc : b * Fintype.card (AmbientIndex ι n) ≤ a := by
    dsimp [b]
    rw [div_mul_eq_mul_div, div_le_iff₀
      (by positivity : 0 < (Fintype.card (AmbientIndex ι n) : ℝ) + 1)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖unflatten z‖)]

end

end SigmaModel.TransferSmooth




