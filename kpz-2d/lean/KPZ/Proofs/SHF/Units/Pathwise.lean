module

public import KPZ.Statements.SHF.Setting
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Common.Bridge
import KPZ.Proofs.SHF.Scaling
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The change of the unit of length, at every sample point (SHF paper, Lemma 2.1)

For `R > 0` and a noise `ξ` on `ℝ × 𝕋_l`, `unitNoise R ξ` is the image noise on `ℝ × 𝕋_{l/R}`
under the change of units `(r, z) ↦ (r/R², z/R)` (`KPZ.mapNoise`, `KPZ.spaceTimeUnitChange`).
At every sample point:

* `bridge_map_unitChange`: the bridge from `(S, x)` to `(T, y)` read in the new units is the
  bridge from `(S/R², x/R)` to `(T/R², y/R)`, for all real `S, T` (no order needed: both sides
  are the same affine image of the standard bridge);
* `weight_unitChange`: the weights agree (`KPZ.weightTransform` for `l > 0`; for `l = 0` the
  noise space is trivial and the identity is the scaling `w_{ε/R}(0) = R² w_ε(0)`);
* `lintegral_weight_unitChange`: the bridge masses agree;
* `kernelFlow_eq_dilate`: the flow of `ξ` with cutoff `ε` is `dilate R` of the flow of the image
  noise with cutoff `ε/R`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.Units

/-- The noise `ξ` on `ℝ × 𝕋_l` read in the unit of length `R`: the image noise on `ℝ × 𝕋_{l/R}`. -/
public noncomputable abbrev unitNoise {l : ℝ≥0∞} {Ω : Type*} (R : ℝ) (ξ : NoiseSpace l → Ω → ℝ) :
    NoiseSpace (l / ENNReal.ofReal R) → Ω → ℝ :=
  mapNoise (l' := l / ENNReal.ofReal R) (spaceTimeUnitChange R) (R⁻¹ ^ 2) ξ

/-- The space-time measure of side `0` vanishes (the cell is empty). -/
public theorem spaceTimeMeasure_zero : spaceTimeMeasure 0 = 0 := by
  have h : cell 0 = ∅ := by
    ext x
    simp [cell]
  simp [spaceTimeMeasure, h]

/-- The noise space of side `0` is trivial. -/
public theorem noiseSpace_zero_eq (f g : NoiseSpace 0) : f = g :=
  Lp.ext (ae_iff.mpr ((DFunLike.congr_fun spaceTimeMeasure_zero _).trans (by simp)))

public theorem unitChange_inv_unitChange {R : ℝ} (hR : R ≠ 0) (X : Path) :
    Path.unitChange R⁻¹ (Path.unitChange R X) = X := by
  ext ρ
  simp only [Path.unitChange, ContinuousMap.coe_mk, inv_inv, smul_smul, mul_inv_cancel₀ hR,
    one_smul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR), one_mul]

public theorem measurable_unitChange (a : ℝ) : Measurable (Path.unitChange a) :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => a⁻¹ • X (a ^ 2 * u)
    exact (measurable_const_smul a⁻¹).comp (ContinuousMap.measurable_eval (a ^ 2 * u))

/-- The change of units of paths as a measurable equivalence. -/
noncomputable def unitEquiv {R : ℝ} (hR : R ≠ 0) : Path ≃ᵐ Path where
  toFun := Path.unitChange R
  invFun := Path.unitChange R⁻¹
  left_inv X := unitChange_inv_unitChange hR X
  right_inv X := by
    have := unitChange_inv_unitChange (inv_ne_zero hR) X
    rwa [inv_inv] at this
  measurable_toFun := measurable_unitChange R
  measurable_invFun := measurable_unitChange R⁻¹

/-- The bridge path in the new units, pathwise. -/
theorem unitChange_bridgePath {R : ℝ} (hR : 0 < R) (S T : ℝ) (x y : Plane)
    (b : C(unitInterval, Plane)) :
    Path.unitChange R (bridgePath S T x y b) =
      bridgePath (S / R ^ 2) (T / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) b := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hdiff : T / R ^ 2 - S / R ^ 2 = (T - S) / R ^ 2 := by ring
  have harg (ρ : ℝ) : (ρ - S / R ^ 2) / (T / R ^ 2 - S / R ^ 2) = (R ^ 2 * ρ - S) / (T - S) := by
    rw [hdiff, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ h2, mul_comm]
  have hsq : Real.sqrt (T / R ^ 2 - S / R ^ 2) = R⁻¹ * Real.sqrt (T - S) := by
    rw [hdiff, Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le, div_eq_inv_mul]
  ext ρ
  simp only [Path.unitChange, bridgePath, ContinuousMap.coe_mk, harg, hsq]
  simp only [smul_add, smul_sub, smul_smul, mul_comm R⁻¹]

/-- **Bridges in the new units**, for all real `S, T`. -/
public theorem bridge_map_unitChange {R : ℝ} (hR : 0 < R) (S T : ℝ) (x y : Plane) :
    (bridge S T x y).map (Path.unitChange R) =
      bridge (S / R ^ 2) (T / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  rw [bridge, bridge, Measure.map_map (measurable_unitChange R)
    (measurable_bridgePath_fixed S T x y)]
  congr 1
  funext b
  exact unitChange_bridgePath hR S T x y b

private theorem pairPotential_zero_div (η : Mollifier) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (v : ℝ) : pairPotential η (ε / R) v 0 = R ^ 2 * pairPotential η ε v 0 := by
  simp only [pairPotential, rescale, smul_zero]
  field_simp

/-- **Weights in the new units**, at every sample point and every path, for every side `l`. -/
public theorem weight_unitChange (η : Mollifier) {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v)
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R)
    {J : Set ℝ} (hJ : MeasurableSet J) (hb : Bornology.IsBounded J) (X : Path) (ω : Ω) :
    weight η (ε / R) v (unitNoise R ξ) ((fun ρ => R ^ 2 * ρ) ⁻¹' J) (X.unitChange R) ω =
      weight η ε v ξ J X ω := by
  rcases eq_or_ne l 0 with rfl | hl
  · have hξ : unitNoise R ξ (pathProfile η (ε / R) v (0 / ENNReal.ofReal R)
          ((fun ρ => R ^ 2 * ρ) ⁻¹' J) (X.unitChange R)) ω =
        ξ (pathProfile η ε v 0 J X) ω := by
      exact congrArg (fun h => ξ h ω) (noiseSpace_zero_eq _ _)
    rw [weight, weight, hξ]
    congr 2
    have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    rw [Real.volume_preimage_mul_left h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr (pow_pos hR 2)), pairPotential_zero_div η hε hR]
    field_simp
  · exact (weightTransform η ε v l hε hv (pos_iff_ne_zero.mpr hl) Ω ξ J hJ hb X ω).2.2 R hR

/-- `(R² ·)⁻¹' [S, T] = [S/R², T/R²]`. -/
public theorem preimage_sq_mul_Icc {R : ℝ} (hR : 0 < R) (S T : ℝ) :
    (fun ρ => R ^ 2 * ρ) ⁻¹' Icc S T = Icc (S / R ^ 2) (T / R ^ 2) := by
  have h2 : 0 < R ^ 2 := pow_pos hR 2
  ext ρ
  simp only [mem_preimage, mem_Icc, div_le_iff₀ h2, le_div_iff₀ h2, mul_comm ρ]

/-- **Bridge masses in the new units**, at every sample point, for every side and all real
`S, T`. -/
public theorem lintegral_weight_unitChange (η : Mollifier) {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v)
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R)
    {J : Set ℝ} (hJ : MeasurableSet J) (S T : ℝ) (x y : Plane) (ω : Ω) :
    ∫⁻ X, ENNReal.ofReal (weight η ε v ξ (J ∩ Icc S T) X ω) ∂bridge S T x y =
      ∫⁻ X, ENNReal.ofReal (weight η (ε / R) v (unitNoise R ξ)
          ((fun ρ => R ^ 2 * ρ) ⁻¹' J ∩ Icc (S / R ^ 2) (T / R ^ 2)) X ω)
        ∂bridge (S / R ^ 2) (T / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  rw [← bridge_map_unitChange hR, ← preimage_sq_mul_Icc hR, ← preimage_inter]
  change _ = ∫⁻ X, _ ∂(bridge S T x y).map (unitEquiv hR.ne')
  rw [lintegral_map_equiv]
  refine lintegral_congr fun X => ?_
  rw [show (unitEquiv hR.ne') X = X.unitChange R from rfl,
    weight_unitChange η hε hv ξ hR (hJ.inter measurableSet_Icc)
      ((Metric.isBounded_Icc S T).subset inter_subset_right)]

/-- A density on the plane pairs and its image under `z ↦ R z`: if `g' (z/R) = R² g z`, then
`g dz = R² · (image of g' dz under z ↦ R z)`. -/
public theorem withDensity_eq_smul_map {R : ℝ} (hR : 0 < R) {g g' : Plane × Plane → ℝ≥0∞}
    (h : ∀ z, g' (R⁻¹ • z) = ENNReal.ofReal (R ^ 2) * g z) :
    (volume : Measure (Plane × Plane)).withDensity g =
      ENNReal.ofReal (R ^ 2) •
        ((volume : Measure (Plane × Plane)).withDensity g').map
          (fun z : Plane × Plane => (R • z.1, R • z.2)) := by
  have hφ : Measurable (fun z : Plane × Plane => (R • z.1, R • z.2)) := by fun_prop
  have hfin : Module.finrank ℝ (Plane × Plane) = 4 := by simp [Module.finrank_prod]
  let e : (Plane × Plane) ≃ᵐ (Plane × Plane) := MeasurableEquiv.smul₀ R hR.ne'
  have : (volume : Measure (Plane × Plane)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hmap : (volume : Measure (Plane × Plane)).map e =
      ENNReal.ofReal |(R ^ 4)⁻¹| • volume := by
    rw [← hfin]
    exact Measure.map_addHaar_smul volume hR.ne'
  ext A hA
  rw [Measure.smul_apply, Measure.map_apply hφ hA, withDensity_apply _ (hφ hA),
    withDensity_apply _ hA, smul_eq_mul]
  have key : ∫⁻ z in (fun z : Plane × Plane => (R • z.1, R • z.2)) ⁻¹' A, g' z =
      ∫⁻ z, A.indicator (fun w => ENNReal.ofReal (R ^ 2) * g w) (e z) := by
    rw [← lintegral_indicator (hφ hA)]
    refine lintegral_congr fun z => ?_
    have hez : e z = (R • z.1, R • z.2) := rfl
    by_cases hz : (R • z.1, R • z.2) ∈ A
    · rw [indicator_of_mem (show z ∈ (fun z : Plane × Plane => (R • z.1, R • z.2)) ⁻¹' A
        from hz), hez, indicator_of_mem hz, ← h]
      congr 1
      ext <;> simp [smul_smul, inv_mul_cancel₀ hR.ne']
    · rw [indicator_of_notMem (show z ∉ (fun z : Plane × Plane => (R • z.1, R • z.2)) ⁻¹' A
        from hz), hez, indicator_of_notMem hz]
  rw [key, ← lintegral_map_equiv, hmap, lintegral_smul_measure,
    lintegral_indicator hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le 2),
    ← ENNReal.ofReal_mul (by positivity),
    show R ^ 2 * |(R ^ 4)⁻¹| * R ^ 2 = 1 by
      rw [abs_of_pos (by positivity)]
      field_simp,
    ENNReal.ofReal_one, one_mul]

/-- The density of the flow in the new units. -/
private theorem transitionKernel_unitChange (η : Mollifier) {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v)
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R)
    (S T : ℝ) (z : Plane × Plane) (ω : Ω) :
    transitionKernel η (ε / R) v (unitNoise R ξ) (Icc (S / R ^ 2) (T / R ^ 2)) (S / R ^ 2)
        (T / R ^ 2) (R⁻¹ • z).1 (R⁻¹ • z).2 ω =
      ENNReal.ofReal (R ^ 2) * transitionKernel η ε v ξ (Icc S T) S T z.1 z.2 ω := by
  have hm := lintegral_weight_unitChange η hε hv ξ hR (measurableSet_Icc (a := S) (b := T))
    S T z.1 z.2 ω
  rw [preimage_sq_mul_Icc hR] at hm
  have hheat : heatKernel (T / R ^ 2 - S / R ^ 2) (R⁻¹ • z.2 - R⁻¹ • z.1) =
      R ^ 2 * heatKernel (T - S) (z.2 - z.1) := by
    rw [← smul_sub, show T / R ^ 2 - S / R ^ 2 = R⁻¹ ^ 2 * (T - S) by field_simp,
      heatKernel_sq_mul_smul (inv_ne_zero hR.ne'), inv_pow, inv_inv]
  simp only [transitionKernel, Prod.smul_fst, Prod.smul_snd]
  rw [hheat, ENNReal.ofReal_mul (pow_nonneg hR.le 2), ← hm, mul_assoc]

/-- **The flow in the new units**, at every sample point: the flow of `ξ` with cutoff `ε` is
`dilate R` of the flow of the image noise with cutoff `ε/R`. -/
public theorem kernelFlow_eq_dilate (η : Mollifier) {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v)
    {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R)
    (S T : ℝ) (ω : Ω) :
    kernelFlow η ε v ξ S T ω = dilate R (kernelFlow η (ε / R) v (unitNoise R ξ)) S T ω := by
  simp only [kernelFlow, dilate]
  exact withDensity_eq_smul_map hR fun z =>
    transitionKernel_unitChange η hε hv ξ hR S T z ω

end KPZ.SHF.Units
