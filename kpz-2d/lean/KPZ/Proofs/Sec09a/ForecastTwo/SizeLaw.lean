module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Probability.IdentDistrib

/-!
# Record scales under reversal

The reversal in Step 3 of the proof of Lemma 9.11 replaces white noise by white noise.
Consequently the mean velocity, fluctuation size and deficit used in the
record condition are the same.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

private theorem identHeight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ ζ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hζ : IsWhiteNoise ⊤ ζ P)
    {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t) :
    IdentDistrib (twoEndedHeight η d v ξ 0 t 0 0) (twoEndedHeight η d v ζ 0 t 0 0) P P := by
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have hξm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 t ht').2.1 0 0
  have hζm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ζ hζ 0 t ht').2.1 0 0
  have H := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω P ζ hζ
    1 (fun _ => 0) (fun _ => t) (fun _ => 0) (fun _ => 0) (fun _ => ht')
  refine ⟨hξm.aemeasurable, hζm.aemeasurable, ?_⟩
  let ev (f : Fin 1 → ℝ) := f 0
  have hev : Measurable ev := measurable_pi_apply _
  have Hg := congrArg (Measure.map ev) H
  have hm (ν : NoiseSpace ⊤ → Ω → ℝ) (hν : Measurable (twoEndedHeight η d v ν 0 t 0 0)) :
      (P.map (fun ω (_ : Fin 1) => twoEndedHeight η d v ν 0 t 0 0 ω)).map ev =
      P.map (twoEndedHeight η d v ν 0 t 0 0) := by
    rw [Measure.map_map hev (Measurable.of_eval fun _ => hν)]
    rfl
  rwa [hm ξ hξm, hm ζ hζm] at Hg

/-- All scales and variances used in the forecast statement agree for two
white noises on the same probability space. -/
public theorem forecastTwo_same_sizes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ ζ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hζ : IsWhiteNoise ⊤ ζ P)
    {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) :
    (∀ t : ℝ, 2 ≤ t → hatGrowthSize η d v P ξ t = hatGrowthSize η d v P ζ t) ∧
    ∀ t : ℝ, 2 ≤ t → variance (twoEndedHeight η d v ξ 0 t 0 0) P =
      variance (twoEndedHeight η d v ζ 0 t 0 0) P := by
  have hmean (t : ℝ) (ht : 2 ≤ t) :
      meanHeight η d v P ξ t = meanHeight η d v P ζ t :=
    (identHeight hξ hζ (η := η) hd hv ht).integral_eq
  have hvar (t : ℝ) (ht : 2 ≤ t) := (identHeight hξ hζ (η := η) hd hv ht).variance_eq
  have hvel : velocity η d v P ξ = velocity η d v P ζ := by
    unfold velocity
    have H : (fun t : ℝ => meanHeight η d v P ξ t / t) =ᶠ[atTop]
        fun t => meanHeight η d v P ζ t / t := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      rw [hmean t ht]
    exact congrArg Filter.lim (Filter.map_congr H)
  exact ⟨fun t ht => by rw [hatGrowthSize, hatGrowthSize, twoEndedGrowthSize, twoEndedGrowthSize,
    hvar t ht, deficit, deficit, hvel, hmean t ht], hvar⟩

end KPZ
