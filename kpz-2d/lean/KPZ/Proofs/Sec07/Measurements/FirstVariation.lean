module

public import KPZ.Defs.StationaryLinear
public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Measurements.Test
import KPZ.Proofs.Sec07.Tests
import KPZ.Proofs.Sec07.Linear
import KPZ.Proofs.Sec07.Linear.Quadratic
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Common.Cell

/-! The L² estimate of the first variation in Step 1 of the proof of Proposition 7.5. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.Measurements
open Foundations LinearExpansion

private theorem abs_spatial {f : Plane → ℝ} (hf : spatialCnNorm 0 f < ⊤)
    (x : Plane) : |f x| ≤ (spatialCnNorm 0 f).toReal := by
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
    HeatDuhamel.norm_iterated_le_toReal (i := 0) le_rfl hf x

private theorem abs_pair_le {μ : Measure Plane} {f g : Plane → ℝ}
    (hf : Integrable f μ) {R : ℝ} (hb : ∀ x, |g x| ≤ R) :
    |∫ x, f x * g x ∂μ| ≤ (∫ x, |f x| ∂μ) * R := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.abs.mul_const R)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

private theorem add_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {a b : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f p P ≤ ENNReal.ofReal a) (hg : eLpNorm g p P ≤ ENNReal.ofReal b) :
    eLpNorm (f + g) p P ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le hp).trans (add_le_add hf hg)

private theorem quadratic_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Plane} {h w : Plane → ℝ}
    (hh : Integrable h μ) (hw : Integrable w μ)
    {A Q : Ω → Plane → ℝ} {B : ℝ} (hB : 0 < B)
    (hAn : AEMeasurable (fun ω => spatialCnNorm 0 (A ω)) P)
    (hQn : AEMeasurable (fun ω => spatialCnNorm 0 (Q ω)) P)
    (hn : eLpNorm (fun ω => spatialCnNorm 0 (A ω)) (ENNReal.ofReal 4) P +
      eLpNorm (fun ω => spatialCnNorm 0 (Q ω)) (ENNReal.ofReal 4) P ≤ ENNReal.ofReal B) :
    let quad := fun ω =>
      (∫ x, h x * Q ω x ∂μ) + (1/2 : ℝ) * (∫ x, h x * A ω x ^ 2 ∂μ) -
        (∫ x, h x * A ω x ∂μ) * (∫ x, w x * A ω x ∂μ)
    Measurable quad →
    eLpNorm quad 2 P ≤ ENNReal.ofReal
      ((∫ x, |h x| ∂μ) * (2 + ∫ x, |w x| ∂μ) * (1 + B + B)^2) := by
  intro quad hqm
  let K := ∫ x, |h x| ∂μ
  let W := ∫ x, |w x| ∂μ
  have hK : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  let M := K * (2 + W)
  have hM : 0 ≤ M := by positivity
  let a := fun ω => (spatialCnNorm 0 (A ω)).toReal
  let b := fun ω => (spatialCnNorm 0 (Q ω)).toReal
  let G := fun ω => 1 + a ω + b ω
  have haG (ω : Ω) : 0 ≤ a ω := ENNReal.toReal_nonneg
  have hbG (ω : Ω) : 0 ≤ b ω := ENNReal.toReal_nonneg
  have hG (ω : Ω) : 1 ≤ G ω := by dsimp only [G]; linarith [haG ω, hbG ω]
  have hGn : eLpNorm G (ENNReal.ofReal 4) P ≤ ENNReal.ofReal (1 + B + B) := by
    change eLpNorm (((fun _ : Ω => (1 : ℝ)) + a) + b) _ _ ≤ _
    have hc : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 4) P ≤ ENNReal.ofReal 1 := by
      rw [eLpNorm_const _ (by norm_num) (NeZero.ne P), measure_univ]
      simp
    have hp₄ : 1 ≤ ENNReal.ofReal 4 := by norm_num
    exact add_bound hp₄ (by positivity) hB.le
      (add_bound hp₄ zero_le_one hB.le hc ((real_moment_of_enorm hAn).trans (le_self_add.trans hn)))
      ((real_moment_of_enorm hQn).trans (le_add_self.trans hn))
  have hGm : AEMeasurable G P :=
    (aemeasurable_const.add hAn.ennreal_toReal).add hQn.ennreal_toReal
  have hG₂ : eLpNorm (fun ω => G ω ^ 2) 2 P ≤ ENNReal.ofReal ((1 + B + B)^2) := by
    have he := eLpNorm_norm_rpow (p := (2 : ℝ≥0∞)) G hGm.aestronglyMeasurable
      (show (0 : ℝ) < 2 by norm_num)
    have hnorm (ω : Ω) : ‖G ω‖ = G ω := Real.norm_of_nonneg (zero_le_one.trans (hG ω))
    have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = ENNReal.ofReal 4 := by norm_num
    simp only [hnorm, htwo, Real.rpow_ofNat, ENNReal.rpow_ofNat] at he
    rw [he, ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + B + B)]
    exact pow_le_pow_left' hGn 2
  have finite {f : Ω → ℝ≥0∞} (hm : AEMeasurable f P)
      (hf : eLpNorm f (ENNReal.ofReal 4) P ≤ ENNReal.ofReal B) : ∀ᵐ ω ∂P, f ω < ⊤ := by
    have hfin := hf.trans_lt ENNReal.ofReal_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable] at hfin
    simp only [enorm_eq_self, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hfin
    filter_upwards [ae_lt_top' (hm.pow_const 4) hfin.ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 4)).mp hω
  have hqb : ∀ᵐ ω ∂P, ‖quad ω‖ ≤ M * G ω ^ 2 := by
    filter_upwards [finite hAn (le_self_add.trans hn), finite hQn (le_add_self.trans hn)] with ω haω hbω
    have hA (x : Plane) : |A ω x| ≤ a ω := abs_spatial haω x
    have hQ (x : Plane) : |Q ω x| ≤ b ω := abs_spatial hbω x
    have h₁ := abs_pair_le (hh) hQ
    have h₂ := abs_pair_le (g := fun x => A ω x ^ 2) (R := a ω ^ 2) hh (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2)
    have h₃ := abs_pair_le (hh) hA
    have h₄ := abs_pair_le (hw) hA
    have ha' : a ω ≤ G ω := by dsimp only [G]; linarith [hbG ω]
    have hb' : b ω ≤ G ω ^ 2 := calc
      b ω ≤ G ω := by dsimp only [G]; linarith [haG ω]
      _ ≤ G ω ^ 2 := by nlinarith [hG ω]
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have hp₁ := abs_add_le (∫ x, h x * Q ω x ∂μ)
      ((1/2 : ℝ) * (∫ x, h x * A ω x ^ 2 ∂μ))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hp₁
    have hp₂ : |(∫ x, h x * A ω x ∂μ) * (∫ x, w x * A ω x ∂μ)| ≤ (K * G ω) * (W * G ω) := by
      rw [abs_mul]
      exact mul_le_mul (h₃.trans (mul_le_mul_of_nonneg_left ha' hK))
        (h₄.trans (mul_le_mul_of_nonneg_left ha' hW)) (abs_nonneg _) (by positivity)
    have hh₁ := h₁.trans (mul_le_mul_of_nonneg_left hb' hK)
    have hh₂ := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (haG ω) ha' 2) hK)
    change |(∫ x, h x * Q ω x ∂μ) + (1/2 : ℝ) * (∫ x, h x * A ω x ^ 2 ∂μ)| +
      |(∫ x, h x * A ω x ∂μ) * (∫ x, w x * A ω x ∂μ)| ≤ _
    change _ ≤ (K * (2 + W)) * G ω ^ 2
    nlinarith only [hp₁, hp₂, hh₁, hh₂, mul_nonneg hK (sq_nonneg (G ω))]
  calc
    _ ≤ eLpNorm (M • fun ω => G ω ^ 2) 2 P := eLpNorm_mono_ae_real hqm.aestronglyMeasurable hqb
    _ = ENNReal.ofReal M * eLpNorm (fun ω => G ω ^ 2) 2 P := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
    _ ≤ _ := by rw [ENNReal.ofReal_mul hM]; gcongr

private theorem quadratic_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Plane} [SFinite μ] {h w : Plane → ℝ} (hh : Measurable h) (hw : Measurable w)
    {A Q : Ω → Plane → ℝ} (hAx : Measurable (fun z : Ω × Plane => A z.1 z.2))
    (hQx : Measurable (fun z : Ω × Plane => Q z.1 z.2)) :
    Measurable (fun ω => (∫ x, h x * Q ω x ∂μ) +
      (1/2 : ℝ) * (∫ x, h x * A ω x ^ 2 ∂μ) -
      (∫ x, h x * A ω x ∂μ) * (∫ x, w x * A ω x ∂μ)) := by
  have pair_meas {f : Ω × Plane → ℝ} (hf : Measurable f) {g : Plane → ℝ}
      (hg : Measurable g) : Measurable (fun ω => ∫ x, g x * f (ω,x) ∂μ) :=
    ((hg.comp measurable_snd).mul hf).stronglyMeasurable.integral_prod_right'.measurable
  exact ((pair_meas hQx hh).add
      ((pair_meas (hAx.pow_const 2) hh).const_mul _)).sub
        ((pair_meas hAx hh).mul (pair_meas hAx hw))

public theorem firstVariation (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
    ∀ t : ℝ,
      let L := fun ω => ∫ x in cell l, periodize l (directionalTestNumerator η ψ d 0) x *
        stationaryHeatHeight η d 1 ξ t ω x
      let F := fun ω => directionalHeightTest η ψ d l 0 (H t ω)
      eLpNorm (fun ω => F ω - Real.sqrt v * L ω) 2 P ≤ ENNReal.ofReal (C * v) := by
  let h := periodize l (directionalTestNumerator η ψ d 0)
  let w := periodize l (heatKernel 1)
  let μ := (volume : Measure Plane).restrict (cell l)
  have hl₀ := zero_lt_one.trans_le hl
  have ha := (ENNReal.toReal_pos hl₀.ne' hlt.ne).ne'
  have hdata : ContDiff ℝ (⊤ : ℕ∞) h ∧ IsPeriodic l h ∧ cellMean l h = 0 :=
    directional_test_data η ψ hd hl hlt
  obtain ⟨hh, hp, hz⟩ := hdata
  have hw : Continuous w := (freeHeat_periodized_spatial ha one_pos).1.continuous
  have hi {f : Plane → ℝ} (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
      (KPZ.cell_subset_ball hl₀ hlt)
  let K := ∫ x, |h x| ∂μ
  let W := ∫ x, |w x| ∂μ
  have hK : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  let M := K * (2 + W)
  have hM : 0 ≤ M := by positivity
  obtain ⟨B, hB, hfield⟩ := stationaryFieldExpansion η d l hd.1 hd.2 hl hlt 0 4 (by norm_num)
  obtain ⟨J, hJ, htest⟩ := normalizedHeightTestExpansion η d l hd.1 hd.2 hl hlt h hh hp hz 2 (by norm_num)
  refine ⟨J + M * (1 + B + B)^2, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv H hH t L F
  let A := fun ω : Ω => stationaryHeatHeight η d 1 ξ t ω
  let Q := fun ω => centeredHeatDuhamel l (fun s => stationaryHeatHeight η d 1 ξ s ω)
    (fun s => stationaryHeatHeight η d 1 ξ s ω) t
  let quad := fun ω =>
    (∫ x, h x * Q ω x ∂μ) + (1/2 : ℝ) * (∫ x, h x * A ω x ^ 2 ∂μ) -
      L ω * (∫ x, w x * A ω x ∂μ)
  let E := fun ω => F ω - Real.sqrt v * L ω - v * quad ω
  obtain ⟨_, _, _, hQm, hAn, hQn, _, hn, _⟩ := hfield Ω P ξ hξ v hv.1 hv.2 H hH t
  have hEn : eLpNorm E (ENNReal.ofReal 2) P ≤ ENNReal.ofReal (J * v ^ (3 / 2 : ℝ)) :=
    (htest Ω P ξ hξ v hv.1 hv.2 H hH t).2
  change AEMeasurable (fun ω => spatialCnNorm 0 (A ω)) P at hAn
  change AEMeasurable (fun ω => spatialCnNorm 0 (Q ω)) P at hQn
  rw [← eLpNorm_spatial_eq (by norm_num : (0 : ℝ) < 4) hAn,
    ← eLpNorm_spatial_eq (by norm_num : (0 : ℝ) < 4) hQn] at hn
  rw [ENNReal.ofReal_ofNat] at hEn
  have hAall : Measurable (Function.uncurry (stationaryHeatHeight η d 1 ξ)) :=
    LinearField.measurable_stationaryHeatHeight (d := d) (N := 1) hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos
  have hAt : Measurable A := by
    change Measurable (Function.uncurry (stationaryHeatHeight η d 1 ξ) ∘ fun ω : Ω => (t, ω))
    exact hAall.comp (measurable_const.prodMk measurable_id)
  have hAx : Measurable (fun z : Ω × Plane => A z.1 z.2) :=
    (continuous_eval : Continuous (fun z : Height × Plane => z.1 z.2)).measurable.comp
      ((hAt.comp measurable_fst).prodMk measurable_snd)
  change StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) at hQm
  have hqm : Measurable quad :=
    quadratic_measurable hh.continuous.measurable hw.measurable hAx hQm.measurable
  have hq : eLpNorm quad 2 P ≤ ENNReal.ofReal (M * (1 + B + B)^2) :=
    quadratic_bound (A := fun ω => (A ω : Plane → ℝ)) (Q := Q)
      (hi hh.continuous) (hi hw) hB hAn hQn hn hqm
  have hvpow : v ^ (3 / 2 : ℝ) ≤ v := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hE : eLpNorm E 2 P ≤ ENNReal.ofReal (J * v) :=
    hEn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvpow hJ.le))
  have hqv : eLpNorm (v • quad) 2 P ≤ ENNReal.ofReal (v * (M * (1 + B + B)^2)) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hv.1.le, ENNReal.ofReal_mul hv.1.le]
    gcongr
  have heq : (fun ω => F ω - Real.sqrt v * L ω) = E + v • quad := by
    ext ω
    change _ = F ω - Real.sqrt v * L ω - v * quad ω + v * quad ω
    ring
  rw [heq]
  refine (add_bound (by norm_num) (mul_nonneg hJ.le hv.1.le) (mul_nonneg hv.1.le (mul_nonneg hM (sq_nonneg _))) hE hqv).trans_eq ?_
  congr 1
  ring

end KPZ.Measurements
