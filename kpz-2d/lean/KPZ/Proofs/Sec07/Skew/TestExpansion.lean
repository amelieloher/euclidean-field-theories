module

public import KPZ.Proofs.Sec07.Skew.MixedMoments
import KPZ.Proofs.Sec07.Tests
import KPZ.Proofs.Sec07.Linear.Quadratic
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The tested linear and quadratic coefficients in Step 1 of the proof of Lemma 7.4.
The part of the quadratic coefficient that depends only on the present
linear height is displayed as a deterministic height functional. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Skew

open Foundations Foundations.LinearField LinearExpansion

@[expose] public noncomputable def heightLinearTest (l : ℝ≥0∞) (h : Plane → ℝ)
    (u : Height) : ℝ :=
  ∫ x in cell l, h x * u x

@[expose] public noncomputable def heightLocalQuadratic (l : ℝ≥0∞) (h : Plane → ℝ)
    (u : Height) : ℝ :=
  (1/2 : ℝ) * (∫ x in cell l, h x * u x ^ 2) -
    heightLinearTest l h u * heightLinearTest l (periodize l (heatKernel 1)) u

public theorem heightLinearTest_measurable (l : ℝ≥0∞) {h : Plane → ℝ}
    (hh : Continuous h) : Measurable (heightLinearTest l h) := by
  have he : Measurable (fun z : Height × Plane => z.1 z.2) := continuous_eval.measurable
  have hi := ((hh.measurable.comp measurable_snd).mul he).stronglyMeasurable
  exact (hi.integral_prod_right' (ν := volume.restrict (cell l))).measurable

public theorem heightLocalQuadratic_measurable (l : ℝ≥0∞) {h : Plane → ℝ}
    (hh : Continuous h) (hw : Continuous (periodize l (heatKernel 1))) :
    Measurable (heightLocalQuadratic l h) := by
  have he : Measurable (fun z : Height × Plane => z.1 z.2) := continuous_eval.measurable
  have hi := ((hh.measurable.comp measurable_snd).mul (he.pow_const 2)).stronglyMeasurable
  exact ((hi.integral_prod_right' (ν := volume.restrict (cell l))).measurable.const_mul _).sub
    ((heightLinearTest_measurable l hh).mul (heightLinearTest_measurable l hw))

private theorem abs_pair_le {l : ℝ≥0∞} {h u : Plane → ℝ} (hh : IntegrableOn h (cell l))
    {N : ℝ} (hu : ∀ x, |u x| ≤ N) :
    |∫ x in cell l, h x * u x| ≤ (∫ x in cell l, ‖h x‖) * N := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hh.norm.mul_const N)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (u x)]
      exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _))

/-- Uniform in time and the noise realization at fixed cutoff and period.
These are the L³ bounds required for the cubic product in the skew entry. -/
public theorem tested_coefficients_moments (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {h : Plane → ℝ} (hh : Continuous h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ t,
      let L := stationaryHeatHeight η d 1 ξ t
      let Q := heatCorrection η d ξ t
      let a := fun ω => heightLinearTest l h (L ω)
      let b := fun ω => (∫ x in cell l, h x * Q ω x) + heightLocalQuadratic l h (L ω)
      eLpNorm a 3 P ≤ ENNReal.ofReal B ∧ eLpNorm b 3 P ≤ ENNReal.ofReal B ∧
        eLpNorm (fun ω => ∫ x in cell l, h x * Q ω x) 3 P ≤ ENNReal.ofReal B ∧
        eLpNorm (fun ω => heightLocalQuadratic l h (L ω)) 3 P ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, hdata⟩ := quadratic_data η hd.1 hd.2 hl hlt 0 (p := 6) (by norm_num)
  let w := periodize l (heatKernel 1)
  have hl₀ := zero_lt_one.trans_le hl
  have hw : Continuous w :=
    (freeHeat_periodized_spatial (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne' one_pos).1.continuous
  let V := ∫ x in cell l, ‖h x‖
  let W := ∫ x in cell l, ‖w x‖
  have hV : 0 ≤ V := integral_nonneg (fun _ => norm_nonneg _)
  have hW : 0 ≤ W := integral_nonneg (fun _ => norm_nonneg _)
  have hhI := integrable_cell_continuous hl₀ hlt hh
  have hwI := integrable_cell_continuous hl₀ hlt hw
  let A := V*C
  let D := V * (1/2+W)
  let B := A + D*C^2
  have hA : 0 ≤ A := mul_nonneg hV hC.le
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro Ω _ P _ ξ hξ t L Q a b
  obtain ⟨_, _, _, hQm, hLn, hQn, hnorm⟩ := hdata Ω P ξ hξ t
  change AEMeasurable (fun ω => spatialCnNorm 0 (L ω)) P at hLn
  change AEMeasurable (fun ω => spatialCnNorm 0 (Q ω)) P at hQn
  change StronglyMeasurable (Function.uncurry Q) at hQm
  change eLpNorm (fun ω => spatialCnNorm 0 (L ω)) (ENNReal.ofReal 6) P +
    eLpNorm (fun ω => spatialCnNorm 0 (Q ω)) (ENNReal.ofReal 6) P ≤ _ at hnorm
  rw [ENNReal.ofReal_ofNat] at hnorm
  let N := fun ω => (spatialCnNorm 0 (L ω)).toReal
  let M := fun ω => (spatialCnNorm 0 (Q ω)).toReal
  have hLBound := le_trans le_self_add hnorm
  have hQBound := le_trans le_add_self hnorm
  have hN6 : eLpNorm N 6 P ≤ ENNReal.ofReal C := (real_moment_of_enorm hLn).trans hLBound
  have hM6 : eLpNorm M 6 P ≤ ENNReal.ofReal C := (real_moment_of_enorm hQn).trans hQBound
  have hN3 : eLpNorm N 3 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (3 : ℝ≥0∞) ≤ 6)).trans hN6
  have hM3 : eLpNorm M 3 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (3 : ℝ≥0∞) ≤ 6)).trans hM6
  have hNs : eLpNorm (fun ω => N ω ^ 2) 3 P ≤ ENNReal.ofReal (C^2) := by
    let : ENNReal.HolderTriple 6 6 3 := by
      have hh : Real.HolderTriple 6 6 3 := ⟨by norm_num, by norm_num, by norm_num⟩
      simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
    have hNm : AEStronglyMeasurable N P := hLn.ennreal_toReal.aestronglyMeasurable
    rw [ENNReal.ofReal_pow hC.le, pow_two]
    rw [show (fun ω => N ω ^ 2) = N • N from funext fun ω => pow_two _]
    exact (eLpNorm_smul_le_mul_eLpNorm hNm hNm).trans (mul_le_mul' hN6 hN6)
  have ffin {U : Ω → ℝ≥0∞} (hU : MemLp U 6 P) : ∀ᵐ ω ∂P, U ω < ⊤ := by
    have h1 := hU.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    have he : eLpNorm U 1 P < ⊤ := h1
    rw [eLpNorm_one_eq_lintegral_enorm hU.aestronglyMeasurable] at he
    simpa only [enorm_eq_self] using ae_lt_top' hU.aemeasurable (by simpa only [enorm_eq_self] using he.ne)
  have hNae : ∀ᵐ ω ∂P, ∀ x, |L ω x| ≤ N ω := by
    filter_upwards [ffin (hLBound.trans_lt ENNReal.ofReal_lt_top)] with ω hω x
    exact (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, N, M] using
      HeatDuhamel.norm_iterated_le_toReal (i := 0) le_rfl hω x)
  have hMae : ∀ᵐ ω ∂P, ∀ x, |Q ω x| ≤ M ω := by
    filter_upwards [ffin (hQBound.trans_lt ENNReal.ofReal_lt_top)] with ω hω x
    exact (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, N, M] using
      HeatDuhamel.norm_iterated_le_toReal (i := 0) le_rfl hω x)
  have hL : Measurable L := by
    change Measurable (Function.uncurry (stationaryHeatHeight η d 1 ξ) ∘ (fun ω : Ω => (t,ω)))
    exact (measurable_stationaryHeatHeight hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt (N := 1) one_pos).comp
      (measurable_const.prodMk measurable_id)
  have ha : Measurable a := (heightLinearTest_measurable l hh).comp hL
  let b₁ := fun ω => ∫ x in cell l, h x * Q ω x
  let b₂ := fun ω => heightLocalQuadratic l h (L ω)
  have hb₁ : Measurable b₁ :=
    ((hh.measurable.comp measurable_snd).mul hQm.measurable).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cell l)) |>.measurable
  have hb₂ : Measurable b₂ := (heightLocalQuadratic_measurable l hh hw).comp hL
  have hscl {f g : Ω → ℝ} {D E : ℝ} (hD : 0 ≤ D) (hf : Measurable f)
      (hg : eLpNorm g 3 P ≤ ENNReal.ofReal E) (hfg : ∀ᵐ ω ∂P, ‖f ω‖ ≤ D * g ω) :
      eLpNorm f 3 P ≤ ENNReal.ofReal (D*E) := by
    refine (eLpNorm_mono_ae_real hf.aestronglyMeasurable hfg).trans ?_
    change eLpNorm (D • g) 3 P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hD, ENNReal.ofReal_mul hD]
    exact mul_le_mul_right hg _
  have hab : eLpNorm a 3 P ≤ ENNReal.ofReal A :=
    hscl hV ha hN3 (hNae.mono fun ω hω => abs_pair_le hhI hω)
  have hb₁b : eLpNorm b₁ 3 P ≤ ENNReal.ofReal A :=
    hscl hV hb₁ hM3 (hMae.mono fun ω hω => abs_pair_le hhI hω)
  have hb₂b : eLpNorm b₂ 3 P ≤ ENNReal.ofReal (D * C^2) := by
    apply hscl hD hb₂ hNs
    filter_upwards [hNae] with ω hω
    have haω := abs_pair_le hhI hω
    have hwω := abs_pair_le hwI hω
    have hsq := abs_pair_le (u := fun x => (L ω x)^2) hhI (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω x) 2)
    change |(1/2 : ℝ) * (∫ x in cell l, h x * L ω x ^ 2) -
      (∫ x in cell l, h x * L ω x) * (∫ x in cell l, w x * L ω x)| ≤ D * (N ω ^ 2)
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    calc
      _ ≤ (1/2 : ℝ) * (V * N ω ^ 2) + (V * N ω) * (W * N ω) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (mul_le_mul haω hwω (abs_nonneg _) (by unfold N; positivity))
      _ = _ := by unfold D; ring
  have hAB : ENNReal.ofReal A ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hDB : ENNReal.ofReal (D*C^2) ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hA)
  refine ⟨hab.trans hAB, ?_, hb₁b.trans hAB, hb₂b.trans hDB⟩
  change eLpNorm (b₁ + b₂) 3 P ≤ _
  unfold B
  rw [ENNReal.ofReal_add hA (by positivity)]
  exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans (add_le_add hb₁b hb₂b)

/-- The rescaled remainder in the fixed test expansion has bounded L³ norm
at every observation time and at every positive strength at most one. -/
public theorem testExpansion_rescaled_error (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {h : Plane → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hp : IsPeriodic l h)
    (hz : cellMean l h = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
      ∀ t, let s := Real.sqrt v
      let L := stationaryHeatHeight η d 1 ξ t
      let Q := heatCorrection η d ξ t
      let a := fun ω => heightLinearTest l h (L ω)
      let b := fun ω => (∫ x in cell l, h x * Q ω x) + heightLocalQuadratic l h (L ω)
      let E := fun ω => (normalizedHeightTest l h (H t ω) - s * a ω - s^2 * b ω) / s^3
      eLpNorm E 3 P ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hExp⟩ := normalizedHeightTestExpansion η d l hd.1 hd.2 hl hlt h hh hp hz 3 (by norm_num)
  refine ⟨B, hB.le, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH t s L Q a b E
  obtain ⟨_, he⟩ := hExp Ω P ξ hξ v hv hv₁ H hH t
  have hs₃ : v ^ (3/2 : ℝ) = s^3 := by
    unfold s
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hv.le]
    norm_num
  have hs : 0 < s := Real.sqrt_pos.2 hv
  have hs₂ : s^2 = v := Real.sq_sqrt hv.le
  let R := fun ω => normalizedHeightTest l h (H t ω) - s * a ω - s^2 * b ω
  have hR : eLpNorm R 3 P ≤ ENNReal.ofReal (B * s^3) := by
    rw [← hs₃]
    simpa only [R, a, b, hs₂, heightLinearTest, heightLocalQuadratic, heatCorrection, Q, L,
      add_sub_assoc, ENNReal.ofReal_ofNat] using he
  change eLpNorm (fun ω => R ω / s^3) 3 P ≤ _
  simp only [div_eq_mul_inv, mul_comm (R _) ((s^3)⁻¹)]
  change eLpNorm ((s^3)⁻¹ • R) 3 P ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_right hR _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hs.ne']

end KPZ.Skew
