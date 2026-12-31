module

public import KPZ.Defs.SHF.MeasureOps
import KPZ.Proofs.SHF.Scaling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measures and flows read in another unit of length

`dilateMeasure R μ = R² · (image of μ under x ↦ R x)` is the measure `μ` of the unit of length
`R` read in the unit `1`, with densities transformed as `ν(dx) = f(x/R) dx` for `μ(dx') = f(x')
dx'` (`dilateMeasure_withDensity`). `dilatePair R ζ` is the same on pairs of points; the flow
`KPZ.SHF.dilate R Z` is `dilatePair R` of `Z` at the times divided by `R²`.

The pairings, the heat masses, the join `•_ς` (`04-stationary.tex:7`: "The operation
(e.intro.bul) commutes with the change of unit"), the recentring and the lattice isometries
commute with these dilations, with the test functions, points and times transformed
(`dilateTest`, `dilatePairTest`).
-/

public section

open MeasureTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.TheoremAProof

/-- `D_R μ = R² · (image of μ under x ↦ R x)`. -/
@[expose] noncomputable def dilateMeasure (R : ℝ) (μ : Measure Plane) : Measure Plane :=
  ENNReal.ofReal (R ^ 2) • μ.map (fun x => R • x)

/-- `R² · (image of ζ under (x, y) ↦ (R x, R y))`. -/
@[expose] noncomputable def dilatePair (R : ℝ) (ζ : Measure (Plane × Plane)) :
    Measure (Plane × Plane) :=
  ENNReal.ofReal (R ^ 2) • ζ.map (fun z : Plane × Plane => (R • z.1, R • z.2))

theorem dilate_eq_dilatePair {Ω : Type*} (R : ℝ) (Z : Flow Ω) (s t : ℝ) (ω : Ω) :
    dilate R Z s t ω = dilatePair R (Z (s / R ^ 2) (t / R ^ 2) ω) := rfl

/-- The test `x ↦ R² g(R x)`. -/
@[expose] noncomputable def dilateTest {R : ℝ} (hR : R ≠ 0) (g : C_c(Plane, ℝ)) :
    C_c(Plane, ℝ) where
  toFun x := R ^ 2 * g (R • x)
  continuous_toFun := continuous_const.mul ((map_continuous g).comp (continuous_const_smul R))
  hasCompactSupport' := by
    have h1 : HasCompactSupport (fun x : Plane => g (R • x)) :=
      g.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R hR)
    exact HasCompactSupport.mul_left (f := fun _ => R ^ 2) h1

/-- The test `(x, y) ↦ R² f(R x, R y)`. -/
@[expose] noncomputable def dilatePairTest {R : ℝ} (hR : R ≠ 0) (f : C_c(Plane × Plane, ℝ)) :
    C_c(Plane × Plane, ℝ) where
  toFun z := R ^ 2 * f (R • z.1, R • z.2)
  continuous_toFun := continuous_const.mul ((map_continuous f).comp
    (((continuous_const_smul R).comp continuous_fst).prodMk
      ((continuous_const_smul R).comp continuous_snd)))
  hasCompactSupport' := by
    have h1 : HasCompactSupport (fun z : Plane × Plane => f (R • z.1, R • z.2)) :=
      f.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (α := Plane × Plane) R hR)
    exact HasCompactSupport.mul_left (f := fun _ => R ^ 2) h1

theorem dilateTest_apply {R : ℝ} (hR : R ≠ 0) (g : C_c(Plane, ℝ)) (x : Plane) :
    dilateTest hR g x = R ^ 2 * g (R • x) := rfl

theorem dilatePairTest_apply {R : ℝ} (hR : R ≠ 0) (f : C_c(Plane × Plane, ℝ))
    (z : Plane × Plane) : dilatePairTest hR f z = R ^ 2 * f (R • z.1, R • z.2) := rfl

theorem measurable_smul_plane (R : ℝ) : Measurable fun x : Plane => R • x := by fun_prop

theorem measurable_smul_pair (R : ℝ) :
    Measurable fun z : Plane × Plane => (R • z.1, R • z.2) := by fun_prop

/-- Integrals against `D_R μ`. -/
theorem lintegral_dilateMeasure (R : ℝ) (μ : Measure Plane) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(dilateMeasure R μ) = ENNReal.ofReal (R ^ 2) * ∫⁻ x, f (R • x) ∂μ := by
  rw [dilateMeasure, lintegral_smul_measure, lintegral_map hf (measurable_smul_plane R),
    smul_eq_mul]

theorem measurePairing_dilateMeasure {R : ℝ} (hR : R ≠ 0) (μ : Measure Plane)
    (g : C_c(Plane, ℝ)) :
    measurePairing (dilateMeasure R μ) g = measurePairing μ (dilateTest hR g) := by
  rw [measurePairing, measurePairing, dilateMeasure, integral_smul_measure,
    integral_map (measurable_smul_plane R).aemeasurable
      (map_continuous g).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul, ← integral_const_mul]
  rfl

theorem heatMass_dilateMeasure {R : ℝ} (hR : R ≠ 0) (b : ℝ) (μ : Measure Plane) (y : Plane) :
    heatMass b (dilateMeasure R μ) y = heatMass (b / R ^ 2) μ (R⁻¹ • y) := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hm : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) := by
    unfold heatKernel
    fun_prop
  rw [heatMass, lintegral_dilateMeasure R μ hm, heatMass, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hk : heatKernel b (y - R • x) = (R ^ 2)⁻¹ * heatKernel (b / R ^ 2) (R⁻¹ • y - x) := by
    rw [← heatKernel_sq_mul_smul hR, mul_div_cancel₀ _ h2, smul_sub, smul_smul,
      mul_inv_cancel₀ hR, one_smul]
  rw [hk, ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg R)), ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg R), mul_inv_cancel₀ h2, ENNReal.ofReal_one, one_mul]

theorem dilateMeasure_smul (R : ℝ) (c : ℝ≥0∞) (μ : Measure Plane) :
    dilateMeasure R (c • μ) = c • dilateMeasure R μ := by
  rw [dilateMeasure, dilateMeasure, Measure.map_smul _ (measurable_smul_plane R).aemeasurable,
    smul_comm]

theorem recenter_dilateMeasure {R : ℝ} (hR : R ≠ 0) (z : Plane) (μ : Measure Plane) :
    recenter z (dilateMeasure R μ) = dilateMeasure R (recenter (R⁻¹ • z) μ) := by
  have hs : Measurable fun x : Plane => x - z := by fun_prop
  have hs' : Measurable fun x : Plane => x - R⁻¹ • z := by fun_prop
  rw [recenter, recenter, dilateMeasure, dilateMeasure, Measure.map_smul _ hs.aemeasurable,
    Measure.map_map hs (measurable_smul_plane R), Measure.map_map (measurable_smul_plane R) hs']
  congr 2
  funext x
  simp [smul_sub, smul_smul, mul_inv_cancel₀ hR]

theorem map_dilateMeasure (A : Plane ≃ₗᵢ[ℝ] Plane) (R : ℝ) (μ : Measure Plane) :
    (dilateMeasure R μ).map A = dilateMeasure R (μ.map A) := by
  have hA : Measurable A := A.continuous.measurable
  rw [dilateMeasure, dilateMeasure, Measure.map_smul _ hA.aemeasurable,
    Measure.map_map hA (measurable_smul_plane R),
    Measure.map_map (measurable_smul_plane R) hA]
  congr 2
  funext x
  simp

theorem dilateMeasure_inv {R : ℝ} (hR : R ≠ 0) (μ : Measure Plane) :
    dilateMeasure R⁻¹ (dilateMeasure R μ) = μ := by
  rw [dilateMeasure, dilateMeasure, Measure.map_smul _ (measurable_smul_plane _).aemeasurable,
    smul_smul,
    Measure.map_map (measurable_smul_plane R⁻¹) (measurable_smul_plane R), ← ENNReal.ofReal_mul
      (sq_nonneg _), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR), ENNReal.ofReal_one, one_smul]
  have : ((fun x : Plane => R⁻¹ • x) ∘ fun x => R • x) = id := by
    funext x
    simp [smul_smul, inv_mul_cancel₀ hR]
  rw [this, Measure.map_id]

theorem measurable_dilateMeasure (R : ℝ) : Measurable (dilateMeasure R) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [dilateMeasure, Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.map_apply (measurable_smul_plane R) hA]
  exact (Measure.measurable_coe (measurable_smul_plane R hA)).const_mul _

/-- `D_R` of a density. -/
theorem dilateMeasure_withDensity {R : ℝ} (hR : 0 < R) (f : Plane → ℝ≥0∞) :
    dilateMeasure R ((volume : Measure Plane).withDensity f) =
      (volume : Measure Plane).withDensity fun x => f (R⁻¹ • x) := by
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ R hR.ne'
  have hmap : (volume : Measure Plane).map e = ENNReal.ofReal |(R ^ 2)⁻¹| • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure Plane) hR.ne'
    rw [finrank_euclideanSpace_fin] at h
    exact h
  ext A hA
  rw [dilateMeasure, Measure.smul_apply, Measure.map_apply (measurable_smul_plane R) hA,
    withDensity_apply _ (measurable_smul_plane R hA), withDensity_apply _ hA, smul_eq_mul]
  have key : ∫⁻ x in (fun x : Plane => R • x) ⁻¹' A, f x =
      ∫⁻ x, A.indicator (fun y => f (R⁻¹ • y)) (e x) := by
    rw [← lintegral_indicator (measurable_smul_plane R hA)]
    refine lintegral_congr fun x => ?_
    have hex : e x = R • x := rfl
    by_cases hx : R • x ∈ A
    · rw [indicator_of_mem (show x ∈ (fun x : Plane => R • x) ⁻¹' A from hx), hex,
        indicator_of_mem hx, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    · rw [indicator_of_notMem (show x ∉ (fun x : Plane => R • x) ⁻¹' A from hx), hex,
        indicator_of_notMem hx]
  rw [key, ← lintegral_map_equiv, hmap, lintegral_smul_measure, lintegral_indicator hA,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R),
    abs_of_pos (inv_pos.2 (pow_pos hR 2)), mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'),
    ENNReal.ofReal_one, one_mul]

/-- The density of the join after a dilation. -/
theorem joinDensity_dilate {R : ℝ} (hR : R ≠ 0) (ν : Measure Plane) (ς : ℝ) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel ς (R • x - y)) ∂(dilateMeasure R ν) =
      ∫⁻ y, ENNReal.ofReal (heatKernel (ς / R ^ 2) (x - y)) ∂ν := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  let e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ R hR
  rw [dilateMeasure, lintegral_smul_measure, smul_eq_mul,
    show (fun y : Plane => R • y) = e from rfl, lintegral_map_equiv,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have hk : heatKernel ς (R • x - e y) = (R ^ 2)⁻¹ * heatKernel (ς / R ^ 2) (x - y) := by
    rw [show e y = R • y from rfl, ← smul_sub, ← heatKernel_sq_mul_smul hR,
      mul_div_cancel₀ _ h2]
  rw [hk, ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg R)), ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg R), mul_inv_cancel₀ h2, ENNReal.ofReal_one, one_mul]

/-- **The join commutes with the change of unit** (`04-stationary.tex:7`). -/
theorem heatJoin_dilate {R : ℝ} (hR : R ≠ 0) (ν : Measure Plane) (ς : ℝ)
    (ζ : Measure (Plane × Plane)) :
    heatJoin (dilateMeasure R ν) ς (dilatePair R ζ) =
      dilateMeasure R (heatJoin ν (ς / R ^ 2) ζ) := by
  let e : (Plane × Plane) ≃ᵐ (Plane × Plane) := MeasurableEquiv.smul₀ R hR
  have he : (fun z : Plane × Plane => (R • z.1, R • z.2)) = e := rfl
  ext A hA
  have hsA : MeasurableSet (Prod.snd ⁻¹' A : Set (Plane × Plane)) := measurable_snd hA
  have hRA : MeasurableSet ((fun x : Plane => R • x) ⁻¹' A) := measurable_smul_plane R hA
  have hrhs : dilateMeasure R (heatJoin ν (ς / R ^ 2) ζ) A = ENNReal.ofReal (R ^ 2) *
      heatJoin ν (ς / R ^ 2) ζ ((fun x : Plane => R • x) ⁻¹' A) := by
    rw [dilateMeasure, Measure.smul_apply, Measure.map_apply (measurable_smul_plane R) hA,
      smul_eq_mul]
  rw [hrhs, heatJoin, Measure.map_apply measurable_snd hA, withDensity_apply _ hsA,
    heatJoin, Measure.map_apply measurable_snd hRA, withDensity_apply _ (measurable_snd hRA)]
  rw [dilatePair, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, he]
  congr 1
  rw [← lintegral_indicator hsA, ← lintegral_indicator (measurable_snd hRA),
    lintegral_map_equiv]
  refine lintegral_congr fun z => ?_
  have hez : e z = (R • z.1, R • z.2) := rfl
  by_cases hz : R • z.2 ∈ A
  · rw [indicator_of_mem (show e z ∈ Prod.snd ⁻¹' A by rw [hez]; exact hz),
      indicator_of_mem (show z ∈ Prod.snd ⁻¹' ((fun x : Plane => R • x) ⁻¹' A) from hz), hez]
    exact joinDensity_dilate hR ν ς z.1
  · rw [indicator_of_notMem (show e z ∉ Prod.snd ⁻¹' A by rw [hez]; exact hz),
      indicator_of_notMem (show z ∉ Prod.snd ⁻¹' ((fun x : Plane => R • x) ⁻¹' A) from hz)]

/-- The pairings of a dilated flow. -/
theorem pairing_dilatePair {R : ℝ} (hR : R ≠ 0) (ζ : Measure (Plane × Plane))
    (f : C_c(Plane × Plane, ℝ)) :
    ∫ z, f z ∂(dilatePair R ζ) = ∫ z, dilatePairTest hR f z ∂ζ := by
  rw [dilatePair, integral_smul_measure,
    integral_map (measurable_smul_pair R).aemeasurable (map_continuous f).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul, ← integral_const_mul]
  rfl

theorem translate_dilate {Ω : Type*} {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (e : Plane) (Z : Flow Ω) :
    translate τ e (dilate R Z) = dilate R (translate (τ / R ^ 2) (R⁻¹ • e) Z) := by
  funext s t ω
  have hs : Measurable fun z : Plane × Plane => (z.1 - e, z.2 - e) := by fun_prop
  have hs' : Measurable fun z : Plane × Plane => (z.1 - R⁻¹ • e, z.2 - R⁻¹ • e) := by fun_prop
  simp only [translate, dilate, add_div]
  rw [Measure.map_smul _ hs.aemeasurable, Measure.map_map hs (measurable_smul_pair R),
    Measure.map_map (measurable_smul_pair R) hs']
  congr 2
  funext z
  simp [smul_sub, smul_smul, mul_inv_cancel₀ hR]

theorem rotate_dilate {Ω : Type*} (A : Plane ≃ₗᵢ[ℝ] Plane) (R : ℝ) (Z : Flow Ω) :
    rotate A (dilate R Z) = dilate R (rotate A Z) := by
  funext s t ω
  have hA : Measurable fun z : Plane × Plane => (A z.1, A z.2) := by
    have := A.continuous.measurable
    fun_prop
  simp only [rotate, dilate]
  rw [Measure.map_smul _ hA.aemeasurable, Measure.map_map hA (measurable_smul_pair R),
    Measure.map_map (measurable_smul_pair R) hA]
  congr 2
  funext z
  simp

end KPZ.SHF.TheoremAProof
