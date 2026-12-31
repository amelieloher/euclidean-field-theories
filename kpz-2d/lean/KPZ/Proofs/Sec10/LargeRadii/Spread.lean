module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Second moments of the maximiser and logarithmic averaging, as used in
the proof of Proposition 10.9. -/

open Filter MeasureTheory Set KPZ.Foundations
open scoped ENNReal

namespace KPZ.LargeRadiiProof

@[expose] public noncomputable def secondMoment (s : ℝ) (h : Height) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂maximiser s h 0

public theorem secondMoment_lower {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hl : 0 < l) (hlt : l < ⊤)
    {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hid : ∀ᵐ h : Height ∂μ, Integrable id (maximiser s h 0))
    (hsq : ∀ᵐ h : Height ∂μ, Integrable (fun x => ‖x‖ ^ 2) (maximiser s h 0))
    (hi : Integrable (secondMoment s) μ)
    (hm : Integrable (fun h : Height => ‖∫ x, x ∂maximiser s h 0‖) μ)
    (hle : D ≤ ∫ h : Height, ‖∫ x, x ∂maximiser s h 0‖ ∂μ) :
    D ^ 2 ≤ ∫ h, secondMoment s h ∂μ := by
  let m (h : Height) := ‖∫ x, x ∂maximiser s h 0‖
  let := hμ.1
  have convexSq : ConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ 2) := convexOn_pow 2
  have hpoint : ∀ᵐ h ∂μ, m h ^ 2 ≤ secondMoment s h := by
    filter_upwards [hμ.2.1, hid, hsq] with h hh hId hSq
    obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh.1
    let := HeightHeat.maximiser_probability hs h.continuous.measurable
      (fun x => (le_abs_self _).trans (hB x)) 0
    have hnorm : Integrable (fun x : Plane => ‖x‖) (maximiser s h 0) := hId.norm
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (convexSq.map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
        (ae_of_all _ fun _ => norm_nonneg _) hnorm hSq)
  have hmsq : Integrable (fun h => m h ^ 2) μ :=
    hi.mono' (hm.aestronglyMeasurable.pow 2) (hpoint.mono fun h hh => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  calc
    D ^ 2 ≤ (∫ h, m h ∂μ) ^ 2 := pow_le_pow_left₀ hD hle 2
    _ ≤ ∫ h, m h ^ 2 ∂μ :=
      convexSq.map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
        (ae_of_all _ fun _ => norm_nonneg _) hm hmsq
    _ ≤ _ := integral_mono_ae hmsq hi hpoint

public theorem secondMoment_upper {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Height} {H : Ω → Height} (hH : Measurable H) (hmap : P.map H = μ)
    {s D : ℝ} (hD : 0 ≤ D)
    (hsq : ∀ᵐ h : Height ∂μ, Integrable (fun x => ‖x‖ ^ 2) (maximiser s h 0))
    (hi : Integrable (secondMoment s) μ)
    (hZ : MemLp (fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser s (H ω) 0) ^
      (2 : ℝ)⁻¹) (ENNReal.ofReal 2) P)
    (hle : eLpNorm (fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser s (H ω) 0) ^
      (2 : ℝ)⁻¹) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal D) :
    (∫ h, secondMoment s h ∂μ) ≤ D ^ 2 := by
  let Z (ω : Ω) := (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser s (H ω) 0) ^ (2 : ℝ)⁻¹
  have hp : MeasurePreserving H P μ := ⟨hH, hmap⟩
  have hsq' := hp.quasiMeasurePreserving.ae hsq
  have he : ∀ᵐ ω ∂P, ‖Z ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (secondMoment s (H ω)) := by
    filter_upwards [hsq'] with ω ho
    change ((∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂maximiser s (H ω) 0) ^ (2 : ℝ)⁻¹) ^
      (2 : ℝ) = _
    rw [ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [Real.rpow_two, secondMoment]
    exact (ofReal_integral_eq_lintegral_ofReal ho (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hE : ENNReal.ofReal (∫ h, secondMoment s h ∂μ) =
      ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ) ∂P := by
    rw [lintegral_congr_ae he]
    change _ = ∫⁻ ω, ENNReal.ofReal ((secondMoment s ∘ H) ω) ∂P
    rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrable_comp_of_integrable hi)
      (ae_of_all _ fun ω => integral_nonneg (fun _ => sq_nonneg _) : 0 ≤ᵐ[P] secondMoment s ∘ H)]
    rw [Function.comp_def, ← integral_map hH.aemeasurable (hmap.symm ▸ hi.aestronglyMeasurable), hmap]
  have hle' : (∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal D := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : ENNReal.ofReal 2 ≠ 0)
      ENNReal.ofReal_ne_top hZ.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num), one_div] at hle
    exact hle
  have hpow := ENNReal.rpow_le_rpow hle' (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0), ← hE, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow hD] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)).mp hpow

public theorem logarithmic_average {N : ℝ → ℝ} {a b : ℝ}
    (hi : IntervalIntegrable N volume 1 2)
    (h : ∀ s ∈ Icc (1 : ℝ) 2, a / s ≤ N s ∧ N s ≤ b / s) :
    a ≤ (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2, N s) ∧
      (Real.log 2)⁻¹ * (∫ s in (1 : ℝ)..2, N s) ≤ b := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint (k : ℝ) : IntervalIntegrable (fun s => k / s) volume 1 2 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (continuousOn_const.div continuousOn_id (fun _ hs => ne_of_gt (zero_lt_one.trans_le hs.1)))
  have he (k : ℝ) : (∫ s in (1 : ℝ)..2, k / s) = k * Real.log 2 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  constructor
  · have hh := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      (hint a) hi (fun s hs => (h s hs).1)
    rw [he] at hh
    rw [← div_eq_inv_mul, le_div_iff₀ hlog]
    exact hh
  · have hh := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      hi (hint b) (fun s hs => (h s hs).2)
    rw [he] at hh
    rw [← div_eq_inv_mul, div_le_iff₀ hlog]
    exact hh

end KPZ.LargeRadiiProof
