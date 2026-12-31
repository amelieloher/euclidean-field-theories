module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# Stationarity in kernel form

The stationarity identity used in the proof of Corollary 5.3, Steps 2 and 4 of the proof of
Proposition 5.10, the proof of Corollary 5.11 and Step 3 of the proof of Proposition 5.13.
Take an independent initial height on the product space and use Tonelli.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open StationaryProof

theorem stationaryKernel_of
    (h6 : FlowLaw.Stmt) : StationaryKernel.Stmt := by
  intro η d v l hd hv hdl hlt μ hμ Ω _ P _ ξ hξ s t hst Φ hΦ hconst
  let : IsProbabilityMeasure μ := hμ.1
  rcases hst.eq_or_lt with rfl | hst
  · have he (h : Height) (ω : Ω) : flow η d v ξ s s h ω = h := by
      apply ContinuousMap.ext
      intro x
      have hh : evolve η d v ξ s s h ω = h := by
        funext y
        simp only [evolve, lt_irrefl, ite_false]
      unfold flow
      rw [hh]
      exact congrFun (toHeight_of_continuous h.continuous) x
    simp only [he, lintegral_const, measure_univ, mul_one]
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ : IsRegularWhiteNoise l ζ (μ.prod P) := product_noise hξ μ
  have hfst : (μ.prod P).map Prod.fst = μ := measurePreserving_fst.map_eq
  have hmap := time_stationary h6 hd hv hdl hlt hμ hζ hst measurable_fst hfst
    (product_indep hξ μ (Ici s ×ˢ univ))
  have hm := measurable_flow (η := η) hd hv hdl hξ hst.le
  let U : Height × Ω → Height := fun q => flow η d v ξ s t q.1 q.2
  have hU : Measurable U := hm
  have hprod (q : Height × Ω) : flow η d v ζ s t q.1 q = U q := by
    unfold flow evolve U ζ transitionKernel weight
    rfl
  change (μ.prod P).map (fun q => center l (flow η d v ζ s t q.1 q)) = μ at hmap
  simp only [hprod] at hmap
  have hc := measurable_center (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hlt
  calc
    _ = ∫⁻ q, Φ (U q) ∂(μ.prod P) := (lintegral_prod _ (hΦ.comp hU).aemeasurable).symm
    _ = ∫⁻ q, Φ (center l (U q)) ∂(μ.prod P) := by
      apply lintegral_congr
      intro q
      have he : center l (U q) = U q + ContinuousMap.const Plane (-cellMean l (U q)) := by
        ext x
        exact sub_eq_add_neg _ _
      rw [he, hconst]
    _ = ∫⁻ h, Φ h ∂((μ.prod P).map (fun q => center l (U q))) :=
      (lintegral_map hΦ (hc.comp hU)).symm
    _ = ∫⁻ h, Φ h ∂μ := by rw [hmap]

end KPZ.Foundations
