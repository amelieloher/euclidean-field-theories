module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Defs.Measurements
import KPZ.Proofs.Sec06.Spread
import KPZ.Proofs.Sec06.Covariance.Units
import KPZ.Proofs.Sec07.Ordered.ScaleLaw
import KPZ.Proofs.Sec07.Ordered.Moments
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# The prelimit spread in units of the radius

Source: `paper-shf/sections/05-coupling.tex:89` (Step 1 of the proof of Proposition 5.3,
`p.meas`: "by Lemma 6.1 of [ALweak] at `R` ... `𝒩^{(k)}_R = 1 + E[F_{2T}(ν^{(k)}_0,0) -
F_T(ν^{(k)}_0,0)]/log 2`").

For a stationary sequence at any length `R₀`, an index `k` with `ε_k ≤ R ≤ L_k`, and the stationary
law `μ` at `(ε_k/R, v_k, L_k/R)` (units of `R`), `spread_prelimit` writes `spread μ` through the
measure `ν^{(k)}_0 = exp(H^{(k)}_0 - F_{R₀²}(H^{(k)}_0, 0)) dx`:
`𝒩 = 1 + E[F_{2R²}(ν^{(k)}_0, 0) - F_{R²}(ν^{(k)}_0, 0)]/log 2`.
The proof: Lemma 6.1 of paper 1 (`spreadEqSmoothedHeightDifference`) in units of `R`; `μ` is the
image of the law of `H^{(k)}_0` under `h ↦ h(R ·)` (`ordered_scale_stationary`); the heat
semigroup commutes with the dilation (`smooth_rescale`); the normalising constant of `ν^{(k)}_0`
cancels in the difference (`measureHeight_withDensity`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations UniformBoundsProof

variable {η : Mollifier} {R₀ : ℝ}

/-- `F_b(h(R ·), 0) = F_{R² b}(h, 0)`. -/
private theorem smoothed_rescale_zero {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b) (h : Height) :
    smoothedHeight b (rescaleHeight R h) 0 = smoothedHeight (R ^ 2 * b) h 0 := by
  have h1 := CovarianceExpansion.smooth_rescale hR (mul_pos (pow_pos hR 2) hb) h 0
  rw [smul_zero] at h1
  rw [h1]
  congr 1
  field_simp

/-- **The prelimit spread at the radius `R`** (Step 1 of the proof of Proposition 5.3). -/
theorem spread_prelimit (S : StationarySequence η R₀) {k : ℕ} {R : ℝ} (hR : 0 < R)
    (heps : S.eps k ≤ R) (hside : R ≤ S.side k) {μ : Measure Height}
    (hμ : IsStationaryLaw η (S.eps k / R) (S.v k) (ENNReal.ofReal (S.side k / R)) μ) :
    spread μ = 1 + (∫ ω, (measureHeight (2 * R ^ 2) (S.measure k 0 ω) 0 -
      measureHeight (R ^ 2) (S.measure k 0 ω) 0) ∂S.P k) / Real.log 2 := by
  set l := ENNReal.ofReal (S.side k)
  have hε := S.eps_pos k
  have hl0 : 0 < l := ENNReal.ofReal_pos.2 (hR.trans_le hside)
  have hlt : l < ⊤ := ENNReal.ofReal_lt_top
  have hdl : ENNReal.ofReal (S.eps k) ≤ l := ENNReal.ofReal_le_ofReal (heps.trans hside)
  have hd0 : 0 < S.eps k / R := div_pos hε hR
  have hd1 : S.eps k / R ≤ 1 := (div_le_one hR).2 heps
  have hl1 : 1 ≤ ENNReal.ofReal (S.side k / R) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hR).2 hside)
  -- Lemma 6.1 of paper 1 in units of `R`
  obtain ⟨-, -, -, -, -, hsp, -, -⟩ := spreadEqSmoothedHeightDifference η (S.eps k / R) (S.v k)
    _ hd0 hd1 (S.v_pos k) hl1 ENNReal.ofReal_lt_top μ hμ
  rw [hsp]
  congr 2
  -- `μ` is the image of the law of `H^{(k)}_0` under the dilation by `R`
  set c : S.Ω k → Height := fun ω => center l (S.H k 0 ω)
  have hcm : Measurable c :=
    (StationaryProof.measurable_center hl0 hlt).comp ((S.stationary k).measurable 0)
  have hlR : ENNReal.ofReal (S.side k / R) = l / ENNReal.ofReal R :=
    ENNReal.ofReal_div_of_pos hR
  rw [hlR] at hμ
  have hS := OrderedProof.ordered_scale_stationary hε (S.v_pos k).le hdl hlt hR
    ((S.stationary k).law 0) hμ
  have hmap : μ = (S.P k).map (fun ω => rescaleHeight R (c ω)) := by
    rw [← hS.map_eq, Measure.map_map (OrderedProof.ordered_rescale_measurable R) hcm]
    rfl
  set ΔF : Height → ℝ := fun h => smoothedHeight 2 h 0 - smoothedHeight 1 h 0
  have hΔm : Measurable ΔF :=
    (OrderedProof.ordered_smooth_measurable 2).sub (OrderedProof.ordered_smooth_measurable 1)
  have hcm' : Measurable fun ω => rescaleHeight R (c ω) :=
    (OrderedProof.ordered_rescale_measurable R).comp hcm
  rw [hmap, integral_map hcm'.aemeasurable hΔm.aestronglyMeasurable]
  -- the integrands agree almost surely
  refine integral_congr_ae ?_
  filter_upwards [center_initial (S.stationary k), bounded_ae hl0 hlt (S.stationary k) 0]
    with ω hc ⟨K, hK⟩
  have hc' : c ω = S.H k 0 ω := hc
  have hup : ∀ x, S.H k 0 ω x ≤ K := fun x => (le_abs_self _).trans (hK x)
  have hmeas : Measurable (S.H k 0 ω) := (S.H k 0 ω).continuous.measurable
  simp only [ΔF, StationarySequence.measure, heightMeasure, hc']
  rw [measureHeight_withDensity (by positivity) hmeas hup,
    measureHeight_withDensity (by positivity) hmeas hup,
    smoothed_rescale_zero hR two_pos, smoothed_rescale_zero hR one_pos, mul_one, mul_comm]
  ring

end KPZ.SHF.MeasurementsProof
