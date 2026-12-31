module

public import KPZ.Statements.SHF.Coupling
public import KPZ.Statements.Window
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Statements.Sec06.Spread
import KPZ.Statements.Sec10.BoundedInput
import KPZ.Statements.Sec10.Decay
import KPZ.Proofs.Closed.BoundedCovarianceDecay
import KPZ.Proofs.Common.CellTests
import KPZ.Proofs.Common.Covariance
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sec06.Spread
import KPZ.Proofs.Sec08.BoundedInput
import KPZ.Proofs.Sec10.Contrast.Association
import Mathlib.Probability.Moments.Variance

/-!
# Lemma 5.2 of the SHF paper: the covariance at every radius

Source: `paper-shf/sections/05-coupling.tex:46-68` (Lemma 5.2, `l.dom`, and its proof).

The proof of the paper, in units of `R` (`05-coupling.tex:56`): the pair `(ε/R, v)` satisfies the
one-sided condition (e.window.one) with `V' = 1 + (2π)⁻¹ log₊ R`, i.e. it lies in the window
`𝔉(C₀)` (`KPZ.Window`) with `C₀ = 1 + (2π)⁻¹ log₊ R`. In this window the library has:
* `KPZ.spreadEqSmoothedHeightDifference` (Lemma 6.1 of the original paper = (7.23) of paper 2):
  `𝒩 = 1 + E[F₂(H₀,0) - F₁(H₀,0)]/log 2 ≥ 1`;
* `KPZ.boundedStationaryInput` (Lemma 8.11 of the original paper = Lemma 4.7 of paper 2):
  `‖F₂(H₀,0) - F₁(H₀,0)‖₁ ≤ C`, hence `𝒩 ≤ 1 + C/log 2` (`spread_le`);
* `KPZ.boundedCovarianceDecay` (Lemma 8.12 of the original paper, whose proof is the localisation argument of
  `05-coupling.tex:62-67`, by Lemma 4.9 of paper 2): `|κ₁(y)| ≤ C(1 + |y|_l)^{-3}`;
* `KPZ.Contrast.stationary_covariance_nonneg` (the association of Lemma 4.10(ii) of paper 2):
  `κ₁ ≥ 0`.
`prelimitCovariance` is `κ₁` written by polarisation (`prelimitCovariance_eq`), and on the
fundamental cell the torus norm is the norm (`torusNorm_eq_norm_on_cell`).

The constant `C(R)` is `C(log₊ R)` with `C(r)` the constant of these results for the window
`𝔉(1 + |r|/(2π))`; it depends only on `η` and `log₊ R`, as printed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.Coupling

open KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- `prelimitCovariance` at `T = 1` is the mean frozen covariance `κ₁(y)` (polarisation). -/
public theorem prelimitCovariance_eq {μ : Measure Height} [IsProbabilityMeasure μ] (y : Plane)
    (hV : ∀ x, MemLp (fun q : Height × Ω => smoothedHeight 1 (flow η d v ξ 0 1 q.1 q.2) x) 2
      (μ.prod P)) :
    prelimitCovariance η d v μ P ξ 1 y = stationaryMeanCovariance η d v μ P ξ 1 1 0 y := by
  unfold prelimitCovariance stationaryMeanCovariance
  refine integral_congr_ae ?_
  filter_upwards [memLp_two_fiber (hV 0), memLp_two_fiber (hV y)] with h h0 hy
  simp only [condVariance]
  rw [variance_fun_add h0 hy, variance_fun_sub h0 hy]
  ring

/-- The spread is bounded in the window `𝔉(C₀)` (`05-coupling.tex:60`): by (7.23) and the
input bound of Lemma 4.7 of paper 2 at `t = 0`, `b = 2`. -/
public theorem spread_le (η : Mollifier) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d v : ℝ) (l : ℝ≥0∞), Window C₀ d v → d ≤ 1 → 8 ≤ l → l < ⊤ →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ → spread μ ≤ K := by
  obtain ⟨_, _, hbsi⟩ := boundedStationaryInput η C₀ 1 hC₀ one_pos
  obtain ⟨D₁, hD₁, hbsi⟩ := hbsi 2 one_le_two
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + D₁ / Real.log 2, by positivity, ?_⟩
  intro d v l hw hd₁ hl hlt μ hμ
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd₁).trans_eq ENNReal.ofReal_one).trans hl₁
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := StationaryProof.exists_regular l hl₀
  let := mΩ
  let := hP
  let := hμ.1
  let Q := μ.prod P
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ : IsRegularWhiteNoise l ζ Q := StationaryProof.product_noise hξ μ
  have hmap : Q.map (Prod.fst : Height × Ω → Height) = μ := measurePreserving_fst.map_eq
  have hind := StationaryProof.product_indep hξ μ (Ici (0 : ℝ) ×ˢ (univ : Set Plane))
  obtain ⟨hU, hUle, -⟩ := (hbsi l hl hlt (Height × Ω) Q ζ hζ d v hw hdl μ hμ Prod.fst
    measurable_fst hmap hind).2 0 2 ⟨le_rfl, zero_le_two⟩ ⟨one_le_two, le_rfl⟩ 0
  let ΔF : Height → ℝ := fun h => smoothedHeight 2 h 0 - smoothedHeight 1 h 0
  have hUeq : (fun q : Height × Ω => smoothedHeight 2 (flow η d v ζ 0 0 q.1 q) 0 -
      smoothedHeight 1 q.1 0) = fun q => ΔF q.1 := by
    funext q
    rw [Contrast.flow_at_zero]
  rw [hUeq, ENNReal.ofReal_one] at hU hUle
  obtain ⟨-, -, -, -, -, hsp, -, -⟩ :=
    spreadEqSmoothedHeightDifference η d v l hw.d_pos hd₁ hw.v_pos hl₁ hlt μ hμ
  rw [hsp]
  have hint : (∫ h, ΔF h ∂μ) = ∫ q, ΔF q.1 ∂Q := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  have habs : (∫ q, ΔF q.1 ∂Q) ≤ D₁ := by
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
    have he : (∫ q, |ΔF q.1| ∂Q) = (eLpNorm (fun q => ΔF q.1) 1 Q).toReal := by
      have hm : AEStronglyMeasurable (fun q => ΔF q.1) Q := hU.aestronglyMeasurable
      have h := integral_norm_eq_lintegral_enorm hm
      rw [eLpNorm_one_eq_lintegral_enorm hm, ← h]
      simp only [Real.norm_eq_abs]
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal hD₁.le hUle
  rw [hint]
  have := div_le_div_of_nonneg_right habs hlog.le
  linarith

/-- **Lemma 5.2 in the window `𝔉(C₀)`**, in units of the radius (`R = T = 1`): `1 ≤ 𝒩 ≤ K` and
`0 ≤ κ₁(y) ≤ K (1 + |y|)^{-3}` on the fundamental cell. -/
public theorem bound_in_window (η : Mollifier) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d v : ℝ) (l : ℝ≥0∞), Window C₀ d v → d ≤ 1 → 8 ≤ l → l < ⊤ →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ spread μ ∧ spread μ ≤ K ∧
        ∀ y ∈ cell l, 0 ≤ prelimitCovariance η d v μ P ξ 1 y ∧
          prelimitCovariance η d v μ P ξ 1 y ≤ K * (1 + ‖y‖) ^ (-3 : ℝ) := by
  obtain ⟨Ks, hKs, hspread⟩ := spread_le η hC₀
  obtain ⟨Cd, hCd, hdecay⟩ := boundedCovarianceDecay η C₀ 3 hC₀ (by norm_num)
  refine ⟨max Ks Cd, lt_max_of_lt_left hKs, ?_⟩
  intro d v l hw hd₁ hl hlt μ hμ Ω _ P _ ξ hξ
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hd₁).trans_eq ENNReal.ofReal_one).trans hl₁
  obtain ⟨-, -, -, -, -, -, -, hone⟩ :=
    spreadEqSmoothedHeightDifference η d v l hw.d_pos hd₁ hw.v_pos hl₁ hlt μ hμ
  refine ⟨hone, (hspread d v l hw hd₁ hl hlt μ hμ).trans (le_max_left _ _), fun y hy => ?_⟩
  let := hμ.1
  obtain ⟨hV, -, habs⟩ := hdecay l hl₁ hlt Ω P ξ hξ d v hw hd₁ μ hμ 1 ⟨zero_le_one, le_rfl⟩ y
  rw [prelimitCovariance_eq y hV]
  rw [torusNorm_eq_norm_on_cell hl₀ hlt hy] at habs
  refine ⟨Contrast.stationary_covariance_nonneg hw.d_pos hw.v_pos.le hdl hlt hξ hμ zero_le_one
    one_pos 0 y (hV 0) (hV y), (le_abs_self _).trans (habs.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

end KPZ.SHF.Coupling

namespace KPZ.SHF

open KPZ.SHF.Coupling

/-- `(ε/R, v)` lies in the window `𝔉(1 + |log₊ R|/(2π))` (`05-coupling.tex:56`):
`1/v - (2π)⁻¹ log(R/ε) = (2π)⁻¹ log(1/R)`. -/
private theorem window_of_radius {v R : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hR : 0 < R) :
    Window (1 + |max (Real.log R) 0| / (2 * Real.pi)) (refCutoff v / R) v where
  d_pos := div_pos (Real.exp_pos _) hR
  v_pos := hv
  v_le := hv₁.trans (le_add_of_nonneg_right (by positivity))
  log_le := by
    have hπ : 0 < 2 * Real.pi := by positivity
    have hlog : Real.log (1 / (refCutoff v / R)) = Real.log R + 2 * Real.pi / v := by
      rw [one_div_div, refCutoff, Real.log_div hR.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hr : Real.log R ≤ |max (Real.log R) 0| :=
      (le_max_left _ _).trans (le_abs_self _)
    rw [hlog]
    have he : (2 * Real.pi)⁻¹ * (Real.log R + 2 * Real.pi / v) =
        Real.log R / (2 * Real.pi) + 1 / v := by
      field_simp
    rw [he]
    have h₁ : Real.log R / (2 * Real.pi) ≤ |max (Real.log R) 0| / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hr hπ.le
    linarith

/-- **Lemma 5.2 (The covariance at every radius)** (`05-coupling.tex:46-51`, proof
`05-coupling.tex:53-67`): in units of `R_*`, for `0 < v ≤ 1`, `R ≥ ε`, `L ≥ 8R`, `T = R²`,
`1 ≤ 𝒩_R ≤ C(R)` and `0 ≤ κ_T(y) ≤ C(R)(1 + |y|/R)^{-3}` on the fundamental square, with `C(R)`
depending only on `ρ` and `log₊ R`. -/
public theorem covarianceBound : CovarianceBound.Stmt := by
  intro η
  have key (r : ℝ) := bound_in_window η (C₀ := 1 + |r| / (2 * Real.pi))
    (le_add_of_nonneg_right (by positivity))
  choose C hC hbound using key
  refine ⟨C, hC, ?_⟩
  intro v R L hv hv₁ hεR hLR μ hμ Ω _ P _ ξ hξ
  have hR : 0 < R := (Real.exp_pos _).trans_le hεR
  have hd₁ : refCutoff v / R ≤ 1 := (div_le_one hR).mpr hεR
  have hl : 8 ≤ ENNReal.ofReal (L / R) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR).mpr hLR)
  exact hbound (max (Real.log R) 0) _ v _ (window_of_radius hv hv₁ hR) hd₁ hl
    ENNReal.ofReal_lt_top μ hμ Ω P ξ hξ

end KPZ.SHF
