module

public import KPZ.Statements.Foundations.MeasurementIntegrals
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Conditional prediction is the adjoint of the endpoint pullback (Proposition 7.6). -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

public theorem conditionalPredictionLp : ConditionalPredictionLp.Stmt := by
  intro Ω A mΩ mA P hP μ X hX
  let : IsProbabilityMeasure μ := ⟨by
    rw [← hX.map_eq, Measure.map_apply hX.measurable MeasurableSet.univ]
    simp⟩
  let J := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) X hX).toContinuousLinearMap
  let B := J.adjoint
  have hcoe (g : Lp ℝ 2 μ) : ⇑(J g) =ᵐ[P] fun ω => g (X ω) :=
    Lp.coeFn_compMeasurePreserving g hX
  have hpair (f : Lp ℝ 2 P) (g : Lp ℝ 2 μ) :
      ⟪B f, g⟫_ℝ = ∫ ω, f ω * g (X ω) ∂P := by
    calc
      ⟪B f, g⟫_ℝ = ⟪f, J g⟫_ℝ := J.adjoint_inner_left g f
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hcoe g] with ω hω
        simp [hω, mul_comm]
  refine ⟨B, ?_, ?_⟩
  · rw [show B = J.adjoint from rfl, ContinuousLinearMap.adjoint.norm_map]
    exact (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) X hX).norm_toContinuousLinearMap_le
  intro f
  have hm : mA.comap X ≤ mΩ := hX.measurable.comap_le
  have hi (g : Lp ℝ 2 P) : Integrable g P :=
    (Lp.memLp g).integrable (by norm_num)
  refine ⟨?_, fun g => ⟨?_, hpair f g⟩⟩
  · apply ae_eq_condExp_of_forall_setIntegral_eq hm (hi f)
    · intro s _ _
      exact ((hi (J (B f))).congr (hcoe (B f))).integrableOn
    · intro s hs _
      obtain ⟨a, ha, rfl⟩ := hs
      let g : Lp ℝ 2 μ := indicatorConstLp 2 ha (measure_ne_top μ a) 1
      have hg : (fun ω => g (X ω)) =ᵐ[P] fun ω => a.indicator (fun _ => (1 : ℝ)) (X ω) :=
        hX.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn
      have hp := hpair f g
      rw [L2.inner_def] at hp
      have hleft : (∫ x, ⟪B f x, g x⟫_ℝ ∂μ) =
          ∫ x in a, B f x ∂μ := by
        rw [← integral_indicator ha]
        apply integral_congr_ae
        filter_upwards [show ⇑g =ᵐ[μ] a.indicator (fun _ => (1 : ℝ)) from
          indicatorConstLp_coeFn] with x hx
        by_cases h : x ∈ a <;> simp [hx, h]
      rw [hleft] at hp
      rw [← integral_indicator (hX.measurable ha), ← integral_indicator (hX.measurable ha)]
      calc
        _ = ∫ x in a, B f x ∂μ := by
          rw [← integral_indicator ha]
          calc
            _ = ∫ x, a.indicator (B f) (X x) ∂P := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun x => by
                by_cases h : X x ∈ a <;> simp [h]
            _ = ∫ x, a.indicator (B f) x ∂P.map X :=
              (integral_map hX.measurable.aemeasurable
                (hX.map_eq.symm ▸ (Lp.aestronglyMeasurable (B f)).indicator ha)).symm
            _ = _ := congrArg (fun ν : Measure A => ∫ x, a.indicator (B f) x ∂ν)
              hX.map_eq
        _ = _ := hp.trans (integral_congr_ae (by
          filter_upwards [hg] with x hx
          by_cases h : X x ∈ a <;> simp [hx, h]))
    · let g := (Lp.aestronglyMeasurable (B f)).mk (B f)
      have hg : StronglyMeasurable g := (Lp.aestronglyMeasurable (B f)).stronglyMeasurable_mk
      refine ⟨g ∘ X, hg.comp_measurable ?_, hX.quasiMeasurePreserving.ae_eq_comp
        (Lp.aestronglyMeasurable (B f)).ae_eq_mk⟩
      exact fun _ hs => ⟨_, hs, rfl⟩
  · apply (memLp_one_iff_integrable.mp ?_).congr
      ((hcoe g).mono fun ω hω => congrArg (f ω * ·) hω)
    exact (Lp.memLp f).mul (Lp.memLp (J g))

end KPZ.Foundations
