module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.Units.Pathwise
import KPZ.Proofs.SHF.Units.Law
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Maps.MapNoise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The change of the unit of length (SHF paper, Lemma 2.1)

Proofs of `KPZ.SHF.Units.partMass.Stmt` and `KPZ.SHF.Units.partFlow.Stmt`
(`paper-shf/sections/02-setting.tex:47-57`, Lemma 2.1 `l.units`).

Let `ξ'` be the image of the noise `ξ₁` under the change of units `(r, z) ↦ (r/R², z/R)`, a
white noise on `ℝ × 𝕋_{l/R}` (`KPZ.mapNoise_isWhiteNoise`, `KPZ.spaceTimeMaps`; trivially for
`l = 0`). At every sample point, the masses and the flow of `ξ₁` with cutoff `ε` are those of
`ξ'` with cutoff `ε/R`, read in the old units (`KPZ.SHF.Units.lintegral_weight_unitChange`,
`KPZ.SHF.Units.kernelFlow_eq_dilate`). The laws of masses and flows do not depend on the white
noise (`KPZ.SHF.Units.sameFddLaw_bridgeMass`, `KPZ.SHF.Units.sameFddLaw_kernelFlow`), so `ξ'`
may be replaced by `ξ₂`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

open _root_.KPZ.SHF.Units

/-- The image noise in the new units is a white noise, for every side. -/
private theorem unitNoise_isWhiteNoise {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {R : ℝ} (hR : 0 < R) :
    IsWhiteNoise (l / ENNReal.ofReal R) (unitNoise R ξ) P := by
  have hS : Measurable (spaceTimeUnitChange R) := by
    unfold spaceTimeUnitChange
    fun_prop
  have hmeas : (spaceTimeMeasure l).map (spaceTimeUnitChange R) =
      ENNReal.ofReal ((R⁻¹ ^ 2) ^ 2)⁻¹ • spaceTimeMeasure (l / ENNReal.ofReal R) := by
    rcases eq_or_ne l 0 with rfl | hl
    · rw [ENNReal.zero_div, spaceTimeMeasure_zero, Measure.map_zero, smul_zero]
    · exact ((spaceTimeMaps l (pos_iff_ne_zero.mpr hl)).2.2 R hR).2
  exact (mapNoise_isWhiteNoise l (l / ENNReal.ofReal R) (spaceTimeUnitChange R) (R⁻¹ ^ 2) hS
    (pow_ne_zero 2 (inv_ne_zero hR.ne')) hmeas Ω P ξ hξ).1

private theorem measurableSet_of_isActiveSet {I : Set ℝ} (h : IsActiveSet I) : MeasurableSet I := by
  obtain ⟨J, hJ, rfl⟩ := h
  exact MeasurableSet.sUnion J.countable_toSet fun K hK => (hJ K hK).1.measurableSet

/-- **Lemma 2.1, the masses** (`02-setting.tex:47-53`). -/
public theorem units_partMass : Units.partMass.Stmt := by
  intro η ε v R hε hv hR l Ω₁ Ω₂ _ _ P₁ P₂ _ _ ξ₁ ξ₂ hξ₁ hξ₂
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hL := sameFddLaw_bridgeMass η (div_pos hε hR) hv.le
    (unitNoise_isWhiteNoise hξ₁.toIsWhiteNoise hR) hξ₂.toIsWhiteNoise
    (fun q : {I : Set ℝ // IsActiveSet I} × ℝ × ℝ × Plane × Plane => q.1.1 ∩ Icc q.2.1 q.2.2.1)
    (fun q => (measurableSet_of_isActiveSet q.1.2).inter measurableSet_Icc)
    (fun q => (measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    (fun q => q.2.1) (fun q => q.2.2.1) (fun q => q.2.2.2.1) (fun q => q.2.2.2.2)
  have e₁ : (fun q : {I : Set ℝ // IsActiveSet I} × ℝ × ℝ × Plane × Plane =>
      mass η ε v ξ₁ ((fun u => R ^ 2 * u) '' q.1.1) (R ^ 2 * q.2.1) (R ^ 2 * q.2.2.1)
        (Kernel.const Ω₁ (Measure.dirac (R • q.2.2.2.1, R • q.2.2.2.2)))) =
      fun q ω => ∫⁻ X, ENNReal.ofReal (weight η (ε / R) v (unitNoise R ξ₁)
        (q.1.1 ∩ Icc q.2.1 q.2.2.1) X ω) ∂bridge q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    funext q ω
    have hIm : MeasurableSet ((fun u => R ^ 2 * u) '' q.1.1) :=
      (MeasurableEquiv.mulLeft₀ (R ^ 2) h2).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_of_isActiveSet q.1.2)
    rw [mass, Kernel.const_apply, lintegral_dirac]
    dsimp only
    rw [lintegral_weight_unitChange η hε hv.le ξ₁ hR hIm,
      preimage_image_eq _ (mul_right_injective₀ h2), mul_div_cancel_left₀ _ h2,
      mul_div_cancel_left₀ _ h2, inv_smul_smul₀ hR.ne', inv_smul_smul₀ hR.ne']
  have e₂ : (fun q : {I : Set ℝ // IsActiveSet I} × ℝ × ℝ × Plane × Plane =>
      mass η (ε / R) v ξ₂ q.1.1 q.2.1 q.2.2.1
        (Kernel.const Ω₂ (Measure.dirac (q.2.2.2.1, q.2.2.2.2)))) =
      fun q ω => ∫⁻ X, ENNReal.ofReal (weight η (ε / R) v ξ₂
        (q.1.1 ∩ Icc q.2.1 q.2.2.1) X ω) ∂bridge q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    funext q ω
    rw [mass, Kernel.const_apply, lintegral_dirac]
  rw [e₁, e₂]
  exact hL

/-- The pairings of a dilated flow. -/
private theorem flowPairings_dilate {Ω : Type*} (Z : Flow Ω) (R : ℝ) (q : FlowTest) (ω : Ω) :
    flowPairings (dilate R Z) q ω =
      ∫ z, R ^ 2 * q.1.2.2 (R • z.1, R • z.2) ∂(Z (q.1.1 / R ^ 2) (q.1.2.1 / R ^ 2) ω) := by
  have hφ : Measurable fun z : Plane × Plane => (R • z.1, R • z.2) := by fun_prop
  rw [flowPairings, pairing, dilate, integral_smul_measure,
    integral_map hφ.aemeasurable (map_continuous q.1.2.2).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul, ← integral_const_mul]

/-- **Lemma 2.1, the flows** (`02-setting.tex:47-53`). -/
public theorem units_partFlow : Units.partFlow.Stmt := by
  intro η ε v R hε hv hR l Ω₁ Ω₂ _ _ P₁ P₂ _ _ ξ₁ ξ₂ hξ₁ hξ₂
  have hL := sameFddLaw_kernelFlow η (div_pos hε hR) hv.le
    (unitNoise_isWhiteNoise hξ₁.toIsWhiteNoise hR) hξ₂.toIsWhiteNoise
    (fun q : FlowTest => q.1.1 / R ^ 2) (fun q => q.1.2.1 / R ^ 2)
    (fun q z => R ^ 2 * q.1.2.2 (R • z.1, R • z.2))
    (fun q => (continuous_const.mul
      ((map_continuous q.1.2.2).comp (by fun_prop))).stronglyMeasurable)
  have e₁ : flowPairings (kernelFlow η ε v ξ₁) =
      fun q ω => ∫ z, R ^ 2 * q.1.2.2 (R • z.1, R • z.2)
        ∂(kernelFlow η (ε / R) v (unitNoise R ξ₁) (q.1.1 / R ^ 2) (q.1.2.1 / R ^ 2) ω) := by
    funext q ω
    rw [← flowPairings_dilate, flowPairings, flowPairings, pairing, pairing,
      kernelFlow_eq_dilate η hε hv.le ξ₁ hR]
  have e₂ : flowPairings (dilate R (kernelFlow η (ε / R) v ξ₂)) =
      fun q ω => ∫ z, R ^ 2 * q.1.2.2 (R • z.1, R • z.2)
        ∂(kernelFlow η (ε / R) v ξ₂ (q.1.1 / R ^ 2) (q.1.2.1 / R ^ 2) ω) := by
    funext q ω
    exact flowPairings_dilate _ R q ω
  rw [e₁, e₂]
  exact hL

end KPZ.SHF
