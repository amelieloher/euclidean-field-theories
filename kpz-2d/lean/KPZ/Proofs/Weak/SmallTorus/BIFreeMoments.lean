module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Proofs.Sec08.BoundedInput.Seed
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.BoundedInput.Envelope
import KPZ.Proofs.Sec08.BoundedInput.Heat
import KPZ.Proofs.Sec08.BoundedInput.Norm
import KPZ.Proofs.Sec08.BoundedInput.Spatial
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Sec05.Energy.Translation
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Weak.SmallTorus.BISpatial

/-! Uniform moments of the free heat increment, for Step 5 of Lemma 8.11. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

private theorem translated_smoothing (s : ℝ) (h : Height) (y : Plane) :
    smoothedHeight s (Energy.translateHeight y h) 0 = smoothedHeight s h y := by
  unfold smoothedHeight
  congr 1
  rw [← integral_add_left_eq_self (f := fun z : Plane => heatKernel s (y - z) * Real.exp (h z)) y]
  simp only [Energy.translateHeight_apply, sub_add_eq_sub_sub, sub_self]

/-- At every center the free heat height increment has uniform finite moments up to
time four times the bounded-time horizon. -/
public theorem free_height_moment (η : Mollifier) (C₀ p T₁ : ℝ)
    (hC₀ : 1 ≤ C₀) (hp : 1 ≤ p) (hT₁ : 1 ≤ T₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ → ∀ {H : Ω → Height},
        Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ s ∈ Icc 1 (4 * T₁), ∀ y : Plane,
        eLpNorm (fun ω => smoothedHeight s (H ω) y - smoothedHeight 1 (H ω) y)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal B := by
  have hp0 := zero_lt_one.trans_le hp
  let q := p * (20 / 11)
  have hq : 1 ≤ q := by dsimp only [q]; linarith only [hp]
  obtain ⟨C, hC, hspace⟩ := stationary_spatial_bound η C₀ q hC₀ hq
  obtain ⟨L, hL, hEnv⟩ := exists_envelope
  let t := T₁ ^ (5 / 4 : ℝ)
  let h := T₁ ^ (3 / 4 : ℝ)
  have htge : T₁ ≤ t := by
    conv_lhs => rw [← Real.rpow_one T₁]
    exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
  have ht : 1 ≤ t := hT₁.trans htge
  have hh : 1 ≤ h := Real.one_le_rpow hT₁ (by norm_num)
  have hT0 := zero_lt_one.trans_le hT₁
  have hscale : h = T₁ ^ 2 / t := by
    apply (eq_div_iff (zero_lt_one.trans_le ht).ne').2
    dsimp only [h, t]
    rw [← Real.rpow_add hT0, show (3 / 4 : ℝ) + 5 / 4 = 2 by norm_num, Real.rpow_two]
  let B := 4 * T₁ + 5001 * h * (1 + (L * C) ^ (20 / 11 : ℝ))
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro d v hw l hl hdl hlt Ω _ P _ ξ hξ μ hμ H hH hmap hind s hs y
  let G (ω : Ω) := Energy.translateHeight y (H ω)
  have hG : Measurable G := (Energy.measurable_translateHeight y).comp hH
  have hmapG : P.map G = μ := by
    change P.map (Energy.translateHeight y ∘ H) = μ
    rw [← Measure.map_map (Energy.measurable_translateHeight y) hH, hmap]
    exact Energy.map_translateHeight stationaryInvariance hw.d_pos hw.v_pos.le hdl hlt hμ y
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hper := (StationaryProof.start_support hl0 hlt hμ hG hmapG).mono fun _ h => h.1
  have hinde : Indep (MeasurableSpace.comap G inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P := by
    apply indep_of_indep_of_le_left hind
    change (inferInstance : MeasurableSpace Height).comap (Energy.translateHeight y ∘ H) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Energy.measurable_translateHeight y).comap_le
  obtain ⟨Λ, _, hΛnorm, hΛae⟩ := hEnv hG hl0 hlt hper hq hC.le
    (fun r hr => (hspace hw hl hdl hlt hξ hμ hG hmapG hinde r hr).2) T₁ hT₁
  have hs' : s ≤ 4 * t := hs.2.trans (by linarith only [htge])
  let X (ω : Ω) := smoothedHeight s (H ω) y - smoothedHeight 1 (H ω) y
  have hXm : Measurable X :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)).sub
      (maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const))
  let Y (ω : Ω) := 4 * T₁ + 5001 * h * (1 + |Λ ω| ^ (20 / 11 : ℝ))
  have hXY : ∀ᵐ ω ∂P, ‖X ω‖ ≤ ‖Y ω‖ := by
    filter_upwards [hper, hΛae] with ω hω ⟨hΛ0, hen⟩
    obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl0 hlt (h := G ω) hω
    have hheat := heat_increment (G ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hK x)) hT0 ht hscale hh hΛ0 hs.1 hs' hen
    have he (s : ℝ) : smoothedHeight s (G ω) 0 = smoothedHeight s (H ω) y :=
      translated_smoothing s (H ω) y
    rw [he, he] at hheat
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp only [Y]; positivity)]
    dsimp only [Y]
    rw [abs_of_nonneg hΛ0]
    change |smoothedHeight s (H ω) y - smoothedHeight 1 (H ω) y| ≤ _
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hs.1)
    have hpos : 0 ≤ 5001 * h * (1 + Λ ω ^ (20 / 11 : ℝ)) := by positivity
    exact abs_le.mpr ⟨by linarith only [hheat.1, hs.2, hl, hpos],
      by linarith only [hheat.2, show 0 ≤ 4 * T₁ by positivity]⟩
  have hΛp := norm_rpow (X := Λ) hp0.le (by norm_num : (0 : ℝ) < 20 / 11)
    (mul_nonneg hL.le hC.le) hΛnorm
  have hc : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal 1 := by
    rw [norm_const_prob hp0, abs_one]
  have hcT : eLpNorm (fun _ : Ω => 4 * T₁) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (4 * T₁) := by
    rw [norm_const_prob hp0, abs_of_nonneg (by positivity)]
  have hY := norm_add hp (by positivity : 0 ≤ 4 * T₁) (by positivity)
    hcT (norm_smul (by positivity : 0 ≤ 5001 * h)
      (norm_add hp zero_le_one (by positivity) hc hΛp))
  exact (eLpNorm_mono_ae hXm.aestronglyMeasurable hXY).trans hY

end KPZ.BoundedInputProof.SmallTorus
