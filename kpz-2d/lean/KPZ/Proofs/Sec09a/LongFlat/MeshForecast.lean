module

public import KPZ.Proofs.Sec09a.LongFlat.ObservationScales
public import KPZ.Statements.Sec09a.Forecast
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forecasts at the finest selected mesh

The forecast contribution in Step 4 of the proof of Lemma 9.13, in the two cases of Step 3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LongFlat

private theorem scaleForecastFactor {T δ : ℝ} (hT : 0 < T) :
    T ^ δ * Real.sqrt (T ^ (-3 * δ)) = T ^ (-δ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
  congr 1
  ring

/-- Either observation regime bounds the probability of hitting a list of size
`T^(1-3δ)` at its selected mesh. -/
theorem forecastAtObservationMesh (hfore₁ : Forecast.partI.Stmt) (hfore₂ : Forecast.partII.Stmt)
    (η : Mollifier) (Cw δ θ : ℝ) (hCw : 1 ≤ Cw) (hδ : 0 < δ) (hδ' : δ < 1 / 100) (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T r i₀ a n : ℕ, 4 ≤ T → T₀ ≤ T →
    ∀ h κ H : ℝ, ObservationBounds η d v P ξ δ κ H T r i₀ h →
    let N := r * T
    IsForecastRun N a n → ∀ K : ℕ → Ω → Finset (Fin 2 → ℤ),
      (∀ k ω, ((K k ω).card : ℝ) ≤ (T : ℝ) ^ (1 - 3 * δ)) →
      ((∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) ∨
        (∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab k N)) (K k))) →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
      {p | squareIndex (i₀ : ℤ) (p.2 k) ∈ K k p.1}) ≤
        θ + C * (T : ℝ) ^ (-δ / 2) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := hfore₁ η Cw hCw θ hθ
  obtain ⟨C₂, T₀, hC₂, hf₂⟩ := hfore₂ η Cw hCw θ hθ δ hδ hδ'
  refine ⟨C₁ * Real.sqrt 8 + C₂, T₀, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw T r i₀ a n hT hT₀ h κ H obs N hrun K hK hregional
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT₁ : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hn : (0 : ℝ) < n := by
    have := hrun.1
    have := hrun.2.1
    exact_mod_cast (show 0 < n by omega)
  let A := twoEndedGrowthSize η d v P ξ N
  let V := Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P)
  have hV : V ≤ A := le_add_of_nonneg_left zero_le_one
  have hnT (e : ℝ) : (T : ℝ) ^ (1 + e) = (T : ℝ) * (T : ℝ) ^ e := by
    rw [Real.rpow_add hTpos, Real.rpow_one]
  rw [show (1 - 3 * δ : ℝ) = 1 + (-3 * δ) by ring] at hK
  rcases obs.forecast_inputs with ⟨hr, hi, hA⟩ | ⟨hTr, hr₄, hmax, rfl, hi, hi'⟩
  · subst r
    subst i₀
    have hrun' : IsForecastRun T a n := by simpa only [N, one_mul] using hrun
    have hratio : (T : ℝ) / n ≤ 8 := (div_le_iff₀ hn).2 (by exact_mod_cast hrun'.2.1)
    have hscale : Real.sqrt ((T : ℝ) ^ (1 + -3 * δ) / n) ≤
        Real.sqrt 8 * Real.sqrt ((T : ℝ) ^ (-3 * δ)) := by
      rw [hnT, mul_div_right_comm, Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) (Real.sqrt_nonneg _)
    have hV' : V ≤ (T : ℝ) ^ δ := hV.trans hA
    have hb := hf₁ Ω P ξ hξ d v hw N a n hrun ((T : ℝ) ^ (1 + -3 * δ)) K hK hregional
    refine hb.trans ?_
    have hmain : C₁ * V * Real.sqrt ((T : ℝ) ^ (1 + -3 * δ) / n) ≤
        C₁ * Real.sqrt 8 * (T : ℝ) ^ (-δ / 2) := calc
      _ ≤ C₁ * (T : ℝ) ^ δ * (Real.sqrt 8 * Real.sqrt ((T : ℝ) ^ (-3 * δ))) := by gcongr
      _ = _ := by
        rw [← scaleForecastFactor hTpos]
        ring
    exact add_le_add le_rfl (hmain.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC₂.le) (by positivity)))
  · have hN₄ : 4 ≤ N := (by decide : 4 ≤ 64).trans hrun.1
    have hA : A ≤ hatGrowthSize η d v P ξ r * (T : ℝ) ^ δ :=
      ((le_max_left A _).trans (le_hatGrowthSizeMax hN₄ le_rfl)).trans obs.growth_cap
    have hh : 0 < hatGrowthSize η d v P ξ r :=
      zero_lt_one.trans_le ((le_max_left _ _).trans obs.height_ge)
    have hV' : V / hatGrowthSize η d v P ξ r ≤ (T : ℝ) ^ δ :=
      (div_le_iff₀ hh).2 (by rw [mul_comm]; exact hV.trans hA)
    have hlist : (T : ℝ) ^ (1 + -3 * δ) ≤ T :=
      Real.rpow_le_self_of_one_le hT₁ (by linarith)
    have hb := hf₂ Ω P ξ hξ d v hw N a n hrun r T i₀ rfl hr₄ hT₀ hTr hmax hi hi'
      ((T : ℝ) ^ (1 + -3 * δ)) K hlist hK hregional
    refine hb.trans ?_
    have hscale : (T : ℝ) ^ (1 + -3 * δ) / T = (T : ℝ) ^ (-3 * δ) := by
      rw [hnT, mul_div_cancel_left₀ _ hTpos.ne']
    have hmain : C₂ * V / hatGrowthSize η d v P ξ r * Real.sqrt ((T : ℝ) ^ (1 + -3 * δ) / T) ≤
        C₂ * (T : ℝ) ^ (-δ / 2) := calc
      _ ≤ C₂ * (T : ℝ) ^ δ * Real.sqrt ((T : ℝ) ^ (-3 * δ)) := by
        rw [hscale, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV' hC₂.le) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, scaleForecastFactor hTpos]
    exact add_le_add le_rfl (hmain.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)))

end KPZ.LongFlat
