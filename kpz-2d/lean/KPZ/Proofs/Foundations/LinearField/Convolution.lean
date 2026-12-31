module

public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Foundations.LinearField.Moments
import KPZ.Proofs.Foundations.LinearField.Increment

/-! The stationary heat convolution of Section 7, with the original white noise. -/

open MeasureTheory ProbabilityTheory

namespace KPZ.Foundations

public theorem stationaryHeatConvolution : StationaryHeatConvolution.Stmt := by
  intro η d l hd hd₁ hl hlt N hN j p hp
  obtain ⟨C, hC, hmoment⟩ := LinearField.height_moments η hd hd₁ hl hlt hN j hp
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ
  dsimp only
  let L : ℝ → Ω → Height := stationaryHeatHeight η d N ξ
  have hm : Measurable (Function.uncurry L) :=
    LinearField.measurable_stationaryHeatHeight hξ.toIsWhiteNoise η hd hd₁ hl hlt hN
  refine ⟨hm, fun t => ?_, fun t x => ?_⟩
  · have hreg := LinearField.height_regular_ae hξ.toIsWhiteNoise η hd hd₁ hl hlt hN t
    have hL : Measurable (L t) := by
      change Measurable (Function.uncurry L ∘ fun ω => (t, ω))
      exact hm.comp (measurable_const.prodMk measurable_id)
    have hsm : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L t ω : Plane → ℝ) :=
      hreg.mono (fun _ h => h.2.2)
    exact ⟨hreg, LinearField.aemeasurable_spatialCnNorm hL hsm j,
      hmoment Ω P ξ hξ.toIsWhiteNoise t⟩
  · exact ⟨LinearField.profile_memLp η hd hd₁ hl hlt hN t x,
      LinearField.height_eval_ae hξ.toIsWhiteNoise η hd hd₁ hl hlt hN t x,
      fun r hr => LinearField.height_increment_ae hξ.toIsWhiteNoise η hd hd₁ hl hlt hN hr x⟩

end KPZ.Foundations
