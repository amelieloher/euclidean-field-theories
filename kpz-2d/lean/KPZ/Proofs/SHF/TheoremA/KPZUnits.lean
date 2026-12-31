module

public import KPZ.Defs.Flow
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.SHF.Units.Pathwise
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# A solution of (2.2) in another unit of length

For `R > 0`, a solution `H` of (2.2) with cutoff `d` on `𝕋_l`, driven by `ξ`, read in the unit
of length `R` and time `R²`, `H'_t(x) = H_{R² t}(R x)`, is a solution with cutoff `d / R` on
`𝕋_{l/R}`, driven by the image noise `mapNoise (spaceTimeUnitChange R) (R⁻¹ ^ 2) ξ`, at every
sample point (`02-setting.tex:47-53`, Lemma 2.1, used in `04-stationary.tex:7`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Laplacian

namespace KPZ.SHF.TheoremAProof

/-- The height `h(R ·)`. -/
@[expose] noncomputable def dilateHeight (R : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => R • x, by fun_prop⟩

/-- The noise in the unit of length `R`. -/
@[expose] noncomputable def unitNoiseOf {l : ℝ≥0∞} {Ω : Type*} (R : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) : NoiseSpace (l / ENNReal.ofReal R) → Ω → ℝ :=
  mapNoise (l' := l / ENNReal.ofReal R) (spaceTimeUnitChange R) (R⁻¹ ^ 2) ξ

theorem dilateHeight_apply (R : ℝ) (h : Height) (x : Plane) :
    dilateHeight R h x = h (R • x) := rfl

theorem measurable_dilateHeight (R : ℝ) : Measurable (dilateHeight R) :=
  (ContinuousMap.continuous_precomp _).measurable

theorem continuous_dilateHeight (R : ℝ) : Continuous (dilateHeight R) :=
  ContinuousMap.continuous_precomp _

theorem lattice_unit {l : ℝ≥0∞} {R : ℝ} (hR : 0 < R) {a : Plane}
    (ha : a ∈ lattice (l / ENNReal.ofReal R)) : R • a ∈ lattice l := by
  obtain ⟨m, rfl⟩ := ha
  refine ⟨m, ?_⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hR.le, smul_smul, mul_div_cancel₀ _ hR.ne']

theorem isPeriodic_dilateHeight {l : ℝ≥0∞} {R : ℝ} (hR : 0 < R) {h : Height}
    (hh : IsPeriodic l h) : IsPeriodic (l / ENNReal.ofReal R) (dilateHeight R h) := by
  intro a ha x
  simp only [dilateHeight_apply, smul_add]
  exact hh _ (lattice_unit hR ha) _

/-- `w_{d/R}(0) = R² w_d(0)`. -/
theorem pairPotential_div (η : Mollifier) (d v : ℝ) {R : ℝ} (hR : 0 < R) :
    pairPotential η (d / R) v 0 = R ^ 2 * pairPotential η d v 0 := by
  unfold pairPotential rescale
  simp only [smul_zero, div_pow, inv_div]
  field_simp

theorem laplacian_dilateHeight {f : Height} (hf : ContDiff ℝ 2 f) (R : ℝ) (x : Plane) :
    Δ (dilateHeight R f : Plane → ℝ) x = R ^ 2 * Δ (f : Plane → ℝ) (R • x) := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  change Δ (fun y => f (R • y)) x = _
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  rw [iteratedFDeriv_comp_const_smul R hf]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]

theorem norm_fderiv_dilateHeight (f : Height) (R : ℝ) (x : Plane) :
    ‖fderiv ℝ (dilateHeight R f) x‖ ^ 2 = R ^ 2 * ‖fderiv ℝ f (R • x)‖ ^ 2 := by
  change ‖fderiv ℝ (fun y => f (R • y)) x‖ ^ 2 = _
  rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The noise field in the new unit is the noise field of `ξ` at the old points and times. -/
theorem noiseField_unit (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {l : ℝ≥0∞}
    (hl : 0 < l) {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) {R : ℝ} (hR : 0 < R) (r t : ℝ)
    (x : Plane) (ω : Ω) :
    noiseField η (d / R) v (unitNoiseOf R ξ) r t x ω =
      noiseField η d v ξ (R ^ 2 * r) (R ^ 2 * t) (R • x) ω := by
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hI := Units.preimage_sq_mul_Icc hR (R ^ 2 * r) (R ^ 2 * t)
  rw [mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ h2] at hI
  have hX : Path.unitChange R (ContinuousMap.const ℝ (R • x)) = ContinuousMap.const ℝ x := by
    ext ρ : 1
    simp [Path.unitChange, smul_smul, inv_mul_cancel₀ hR.ne']
  have hp := WeightAux.pullback_unit η hR hd hv hl measurableSet_Icc
    (Metric.isBounded_Icc (R ^ 2 * r) (R ^ 2 * t)) (ContinuousMap.const ℝ (R • x))
  rw [hI, hX] at hp
  simp only [noiseField, unitNoiseOf, mapNoise]
  rw [hp]

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} {s : ℝ} {h : Ω → Height} {H : ℝ → Ω → Height}

/-- The drift of (2.2) in the new unit. -/
theorem drift_unit (η : Mollifier) (d v : ℝ) {R : ℝ} (hR : 0 < R) {f : Height}
    (hf : ContDiff ℝ 2 f) (x : Plane) :
    (Δ (dilateHeight R f : Plane → ℝ) x + ‖fderiv ℝ (dilateHeight R f) x‖ ^ 2 -
        pairPotential η (d / R) v 0) / 2 =
      R ^ 2 * ((Δ (f : Plane → ℝ) (R • x) + ‖fderiv ℝ f (R • x)‖ ^ 2 -
        pairPotential η d v 0) / 2) := by
  rw [laplacian_dilateHeight hf, norm_fderiv_dilateHeight, pairPotential_div η d v hR]
  ring

/-- **A solution of (2.2) in the unit of length `R`.** -/
theorem isKPZSolution_unit (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {R : ℝ} (hR : 0 < R)
    (hH : IsKPZSolution η d v ξ P s h H) :
    IsKPZSolution η (d / R) v (unitNoiseOf R ξ) P (s / R ^ 2)
      (fun ω => dilateHeight R (h ω)) (fun t ω => dilateHeight R (H (R ^ 2 * t) ω)) := by
  have h2 : 0 < R ^ 2 := pow_pos hR 2
  have hle : ∀ t, s / R ^ 2 ≤ t → s ≤ R ^ 2 * t := fun t ht => by
    rwa [div_le_iff₀ h2, mul_comm] at ht
  have hlt : ∀ t, s / R ^ 2 < t → s < R ^ 2 * t := fun t ht => by
    rwa [div_lt_iff₀ h2, mul_comm] at ht
  refine ⟨fun t ht => (measurable_dilateHeight R).comp (hH.measurable _ (hle t ht)), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · filter_upwards [hH.periodic] with ω hp t ht
    exact isPeriodic_dilateHeight hR (hp _ (hle t ht))
  · filter_upwards [hH.initial] with ω hω
    simp only [mul_div_cancel₀ _ h2.ne', hω]
  · filter_upwards [hH.continuousOn] with ω hc
    refine (continuous_dilateHeight R).comp_continuousOn
      (hc.comp (continuous_const.mul continuous_id).continuousOn fun t ht => ?_)
    exact hle t ht
  · filter_upwards [hH.contDiff] with ω hc t ht
    exact (hc _ (hlt t ht)).comp (contDiff_const_smul R)
  · filter_upwards [hH.continuousOn_deriv, hH.contDiff] with ω hc hcd j hj
    have hmaps : MapsTo (fun p : ℝ × Plane => (R ^ 2 * p.1, R • p.2))
        (Ioi (s / R ^ 2) ×ˢ univ) (Ioi s ×ˢ univ) := fun p hp =>
      ⟨hlt p.1 hp.1, mem_univ _⟩
    have hcont := ((hc j hj).comp (by fun_prop) hmaps).const_smul (R ^ j)
    refine hcont.congr fun p hp => ?_
    have hf := (hcd _ (hlt p.1 hp.1)).of_le (show (j : WithTop ℕ∞) ≤ 2 by exact_mod_cast hj)
    change iteratedFDeriv ℝ j (fun y => H (R ^ 2 * p.1) ω (R • y)) p.2 = _
    rw [iteratedFDeriv_comp_const_smul R hf]
    rfl
  · intro a b ha hab
    have ha' := hlt a ha
    have hab' : R ^ 2 * a ≤ R ^ 2 * b := mul_le_mul_of_nonneg_left hab h2.le
    filter_upwards [hH.equation _ _ ha' hab', hH.contDiff] with ω hEq hcd x
    have hInt : (∫ q in a..b, (Δ (dilateHeight R (H (R ^ 2 * q) ω) : Plane → ℝ) x +
        ‖fderiv ℝ (dilateHeight R (H (R ^ 2 * q) ω)) x‖ ^ 2 - pairPotential η (d / R) v 0) / 2) =
        ∫ q in R ^ 2 * a..R ^ 2 * b, (Δ (H q ω : Plane → ℝ) (R • x) +
          ‖fderiv ℝ (H q ω) (R • x)‖ ^ 2 - pairPotential η d v 0) / 2 := by
      rw [← intervalIntegral.smul_integral_comp_mul_left, ← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hab] at hq
      exact drift_unit η d v hR (hcd _ (hlt q (ha.trans_le hq.1))) x
    simp only [dilateHeight_apply]
    rw [hInt, noiseField_unit η hd hv hl ξ hR]
    exact hEq (R • x)

end KPZ.SHF.TheoremAProof
