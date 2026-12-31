module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Sec07.Linear.SeedMoment
import KPZ.Proofs.Sec07.Linear.StationaryData
import KPZ.Proofs.Sec07.Linear.Bootstrap
import KPZ.Proofs.Sec07.Linear.StationaryIdentity
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! The uniform (O(sqrt v)) estimate obtained from Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LinearExpansion

theorem stationary_sqrt_moment (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        ∀ v, 0 < v → v ≤ 1 → ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
        ∀ V : ℝ → Ω → Height, Measurable (Function.uncurry V) →
        (∀ t, ∀ᵐ ω ∂P, V t ω = center l (H t ω)) →
        ∀ t, eLpNorm (fun ω => spatialCnNorm j (V t ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (B * Real.sqrt v) := by
  have hp₂ : 1 ≤ 2*p := by linarith
  have hp₄ : 1 ≤ 2*(2*p) := by linarith
  have hp₈ : 1 ≤ 2*(2*(2*p)) := by linarith
  obtain ⟨A, hA, hseed⟩ := stationary_seed_moment η hd hd₁ hl hlt (j+1+1+1) hp₈
  obtain ⟨B, hB, h₁⟩ := improve_stationary_moment η hd hd₁ hl hlt (j+1+1)
    hp₄ (β := 1/16) (by norm_num) hA
  obtain ⟨C, hC, h₂⟩ := improve_stationary_moment η hd hd₁ hl hlt (j+1)
    hp₂ (β := 1/8) (by norm_num) hB
  obtain ⟨D, hD, h₃⟩ := improve_stationary_moment η hd hd₁ hl hlt j hp
    (β := 1/4) (by norm_num) hC
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH V hVm hV t
  have hstart (s : ℝ) : eLpNorm (fun ω => spatialCnNorm (j+1+1+1) (V s ω))
      (ENNReal.ofReal (2*(2*(2*p)))) P ≤ ENNReal.ofReal (A * v^(1/16 : ℝ)) := by
    let W := fun ω => center l (H s ω)
    have hW : Measurable W :=
      (Foundations.StationaryProof.measurable_center (zero_lt_one.trans_le hl) hlt).comp
        (hH.measurable s)
    have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
    obtain ⟨_, _, hb⟩ := stationary_norm_bound η hd hdl hlt (j+1+1+1) hp₈
    have hm := (hb v hv.le hv₁ _ (hH.law s)).2.1
    have he := (hV s).mono fun _ h => congrArg (fun F : Height => spatialCnNorm (j+1+1+1) F) h
    exact (eLpNorm_congr_ae he).trans_le
      ((eLpNorm_map_measure hm.aestronglyMeasurable hW.aemeasurable).symm.trans_le
        (hseed v hv hv₁ _ (hH.law s)))
  have hb₁ := h₁ Ω P ξ hξ v hv hv₁ H hH V hVm hV hstart
  have hb₂ := h₂ Ω P ξ hξ v hv hv₁ H hH V hVm hV
    (by simpa only [show (2*(1/16) : ℝ) = 1/8 by norm_num] using hb₁)
  have hb₃ := h₃ Ω P ξ hξ v hv hv₁ H hH V hVm hV
    (by simpa only [show (2*(1/8) : ℝ) = 1/4 by norm_num] using hb₂) t
  simpa only [Real.sqrt_eq_rpow, show (2*(1/4) : ℝ) = 1/2 by norm_num] using hb₃

end KPZ.LinearExpansion
