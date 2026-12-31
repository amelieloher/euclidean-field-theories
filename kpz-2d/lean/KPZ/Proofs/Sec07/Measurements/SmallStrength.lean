module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Defs.MatrixMeasurements
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Sec07.Measurements.FirstVariation
import KPZ.Proofs.Sec07.Measurements.Test
import KPZ.Proofs.Sec07.Measurements.Diagonal
import KPZ.Proofs.Sec07.Measurements.MomentError
import KPZ.Proofs.Sec07.Measurements.Rate
import KPZ.Proofs.Sec07.Covariance.FieldMoments
import KPZ.Proofs.Closed.DirectionalLinearCovariancePartField
import KPZ.Proofs.Closed.FoundationsStationarySolution
import KPZ.Proofs.Foundations.LinearField.FourierModes

/-! The diagonal energy and variance divided by the bare strength at fixed cutoff
and period, as in Step 1 of the proof of Proposition 7.5. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.Measurements
open Foundations

private theorem normalized_lp_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F L : Ω → ℝ} (hL : MemLp L 2 P)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (he : eLpNorm (fun ω => F ω - Real.sqrt v * L ω) 2 P ≤ ENNReal.ofReal (C * v)) :
    MemLp (fun ω => (Real.sqrt v)⁻¹ * F ω) 2 P ∧
    lpNorm ((fun ω => (Real.sqrt v)⁻¹ * F ω) - L) 2 P ≤ C * Real.sqrt v := by
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  let E := fun ω => F ω - s * L ω
  have hE : MemLp E 2 P :=
    he.trans_lt ENNReal.ofReal_lt_top
  have hdiff : (fun ω => s⁻¹ * F ω) - L = s⁻¹ • E := by
    funext ω
    change s⁻¹ * F ω - L ω = s⁻¹ * (F ω - s * L ω)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hsum : (fun ω => s⁻¹ * F ω) = s⁻¹ • E + L := by
    rw [← hdiff, sub_add_cancel]
  refine ⟨hsum ▸ (hE.const_smul s⁻¹).add hL, ?_⟩
  have hE' : lpNorm E 2 P ≤ C * v := by
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (mul_nonneg hC hv.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [hdiff, lpNorm_const_smul]
  change ‖s⁻¹‖ * lpNorm E 2 P ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  calc
    _ ≤ s⁻¹ * (C * v) := mul_le_mul_of_nonneg_left hE' (inv_nonneg.mpr hs.le)
    _ = _ := by
      change s⁻¹ * (C * v) = C * s
      rw [← Real.sq_sqrt hv.le]
      field_simp [hs.ne']
      change C * s^2 = s^2 * C
      ring

private theorem integral_energy_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U L : ℝ → Ω → ℝ} (hU : ∀ t, MemLp (U t) 2 P) (hL : ∀ t, MemLp (L t) 2 P)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hu : ∀ t, lpNorm (U t - L t) 2 P ≤ E)
    (hl : ∀ t, lpNorm (L t) 2 P ≤ B) (t : ℝ) :
    |(∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) - ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P| ≤
      2 * E * (2 * B + E) := by
  have hUb (r : ℝ) : lpNorm (U r) 2 P ≤ B + E :=
    (lpNorm_le_lpNorm_add_lpNorm_sub' (hL r) (by norm_num)).trans (add_le_add (hl r) (hu r))
  have h := product_error (hU 0) ((hU 0).sub (hU t)) (hL 0) ((hL 0).sub (hL t))
  have heq : U 0 - U t - (L 0 - L t) = (U 0 - L 0) - (U t - L t) := by abel
  have h₁ : lpNorm (U 0 - U t) 2 P ≤ 2 * (B + E) :=
    (lpNorm_sub_le (hU 0) (by norm_num)).trans (by linarith only [hUb 0, hUb t])
  have h₂ : lpNorm (U 0 - U t - (L 0 - L t)) 2 P ≤ 2 * E := by
    rw [heq]
    exact (lpNorm_sub_le ((hU 0).sub (hL 0)) (by norm_num)).trans (by linarith only [hu 0, hu t])
  refine h.trans ?_
  calc
    _ ≤ E * (2 * (B + E)) + B * (2 * E) := add_le_add (mul_le_mul (hu 0) h₁ lpNorm_nonneg hE)
      (mul_le_mul (hl 0) h₂ lpNorm_nonneg hB)
    _ = _ := by ring

private theorem scaled_energy_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} {F : ℝ → Ω → ℝ} :
    (fun t => ∫ ω, (s * F 0 ω) * (s * F 0 ω - s * F t ω) ∂P) =
      fun t => s^2 * ∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P := by
  funext t
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

public theorem fixed_strength_diagonal (η : Mollifier) (ψ : MatrixBump)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ M : ℝ, 0 < M ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let Φ := directionalHeightTest η ψ d l 0
      |energyPairing η d v τ μ P ξ Φ Φ / v - linearDirectionalEnergy η ψ d τ l 1| ≤
        M * Real.sqrt v ∧
      |variance Φ μ / v - directionalCovariance η ψ d l 0| ≤ M * Real.sqrt v := by
  let Φ := directionalHeightTest η ψ d l 0
  have h₀ := zero_lt_one.trans_le hl
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd.2).trans_eq ENNReal.ofReal_one).trans hl
  obtain ⟨hsm, hper, _⟩ := directional_test_data η ψ hd hl hlt
  obtain ⟨hΦ, hΦb, hΦi⟩ := normalized_test_properties h₀ hlt hsm.continuous hper
  obtain ⟨C, hC, herror⟩ := firstVariation η ψ hd hl hlt
  let B := Real.sqrt (directionalCovariance η ψ d l 0)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let M := 4 * C * (2 * B + C)
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv μ hμ
  obtain ⟨⟨H, hH⟩, _⟩ := stationarySolution η d v l hd.1 hv.1.le hdl hlt Ω P ξ hξ
  let F (t : ℝ) (ω : Ω) := Φ (H t ω)
  let L := Covariance.unitDirectionalTest η ψ d 1 ξ
  let U (t : ℝ) (ω : Ω) := (Real.sqrt v)⁻¹ * F t ω
  obtain ⟨hL, hLmom⟩ := Covariance.unitDirectionalTest_moments stationaryHeatFourierModes
    η ψ Ω P hξ hl hlt hd one_pos
  have hLn (t : ℝ) : lpNorm (L t) 2 P = B := by
    rw [lpNorm_two_real (hL t).1]
    simp only [pow_two]
    change Real.sqrt (∫ ω, L t ω * L t ω ∂P) = B
    rw [hLmom]
    simp [B]
  have hU (t : ℝ) : MemLp (U t) 2 P ∧ lpNorm (U t - L t) 2 P ≤ C * Real.sqrt v :=
    normalized_lp_error (hL t).1 hC.le hv.1
      (herror Ω P ξ hξ v hv H hH t)
  obtain ⟨hV, hI, hE⟩ := stationary_diagonal hH hμ hξ hd hv.1 hl hlt hτ (V := Φ) hΦ hΦb hΦi
  let ν := scaledObservationTimeLaw τ
  let : IsProbabilityMeasure ν := KPZ.scaledObservationTimeLaw_probability τ
  obtain ⟨_, _, hLv, hLe⟩ :=
    directionalLinearCovariance_partField η ψ Ω P l ξ hξ hl hlt d hd 1 1 one_pos one_pos
  have hLI : Integrable (fun t => ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P) ν := by
    simpa only [L, Covariance.unitDirectionalTest, Real.sqrt_one, one_mul] using (hLe τ hτ).1
  have hLE : 2 * (∫ t, ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P ∂ν) =
      linearDirectionalEnergy η ψ d τ l 1 := by
    simpa only [L, Covariance.unitDirectionalTest, Real.sqrt_one, one_mul] using (hLe τ hτ).2
  have hLV : variance (L 0) P = directionalCovariance η ψ d l 0 := by
    change variance (fun ω => ∫ x in cell l, periodize l (directionalTestNumerator η ψ d 0) x *
      stationaryHeatHeight η d 1 ξ 0 ω x) P = _
    simpa only [L, Covariance.unitDirectionalTest, Real.sqrt_one, one_mul, div_one] using hLv 0
  have hs : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hs₁ : Real.sqrt v ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv.2
  have hscale : ((Real.sqrt v)⁻¹)^2 = v⁻¹ := by rw [inv_pow, Real.sq_sqrt hv.1.le]
  have hUI : Integrable (fun t => ∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) ν := by
    change Integrable (fun t => ∫ ω, ((Real.sqrt v)⁻¹ * F 0 ω) *
      ((Real.sqrt v)⁻¹ * F 0 ω - (Real.sqrt v)⁻¹ * F t ω) ∂P) ν
    rw [scaled_energy_integral (P := P) (F := F)]
    exact hI.const_mul _
  have hUE : energyPairing η d v τ μ P ξ Φ Φ / v =
      2 * ∫ t, ∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P ∂ν := by
    rw [hE]
    change _ = 2 * ∫ t, ∫ ω, ((Real.sqrt v)⁻¹ * F 0 ω) *
      ((Real.sqrt v)⁻¹ * F 0 ω - (Real.sqrt v)⁻¹ * F t ω) ∂P ∂ν
    simp_rw [congrFun (scaled_energy_integral (P := P) (F := F))]
    rw [integral_const_mul, hscale]
    ring
  have hUV : variance Φ μ / v = variance (U 0) P := by
    rw [hV]
    change _ = variance (fun ω => (Real.sqrt v)⁻¹ * F 0 ω) P
    rw [variance_const_mul, hscale, div_eq_mul_inv, mul_comm]
  constructor
  · rw [hUE, ← hLE, ← mul_sub, ← integral_sub hUI hLI, abs_mul, abs_of_nonneg two_pos.le]
    have hb : |∫ t, ((∫ ω, U 0 ω * (U 0 ω - U t ω) ∂P) -
        ∫ ω, L 0 ω * (L 0 ω - L t ω) ∂P) ∂ν| ≤
        2 * (C * Real.sqrt v) * (2 * B + C) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * (C * Real.sqrt v) * (2 * B + C)) ?_).trans_eq
        (by simp [Measure.real])
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        refine (integral_energy_error (fun t => (hU t).1) (fun t => (hL t).1) hB
          (mul_nonneg hC.le hs) (fun t => (hU t).2) (fun t => (hLn t).le) t).trans ?_
        gcongr
        exact mul_le_of_le_one_right hC.le hs₁
    dsimp only [M]
    linarith only [hb]
  · rw [hUV, ← hLV]
    have h := variance_error (g := L 0) (hU 0).1 (hL 0).1 (hL 0).2
    have hu := (lpNorm_le_lpNorm_add_lpNorm_sub' (hL 0).1 (by norm_num)).trans
      (add_le_add (hLn 0).le (hU 0).2)
    have hCe := mul_le_of_le_one_right hC.le hs₁
    have herr := (hU 0).2
    refine h.trans ?_
    calc
      _ ≤ C * Real.sqrt v * (B + C + B) + (C * Real.sqrt v) * C := by
        rw [hLn, pow_two]
        exact add_le_add
          (mul_le_mul herr (add_le_add_left (hu.trans (add_le_add_right hCe B)) B)
            (add_nonneg lpNorm_nonneg hB) (mul_nonneg hC.le hs))
          (mul_le_mul herr (herr.trans hCe) lpNorm_nonneg (mul_nonneg hC.le hs))
      _ ≤ M * Real.sqrt v := by
        dsimp only [M]
        nlinarith only [mul_nonneg (mul_nonneg hC.le hs) (show 0 ≤ 6 * B + 2 * C by positivity)]

end KPZ.Measurements
