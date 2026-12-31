module

public import KPZ.Statements.Sec09a.Information
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# Characterization of the discrete conditional law

The atomic formula for the law integrates to the joint probability of the event
and the value constraint, as required for the conditional information in
Section 9.1.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

public theorem condLawDiscreteCharacterization : CondLawDiscreteCharacterization.Stmt := by
  classical
  intro Ω mΩ μ hμ α mα hα hsingle X hX 𝒢 h𝒢
  let w (a : α) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (condExp 𝒢 μ ((X ⁻¹' {a}).indicator (fun _ => (1 : ℝ))) ω)
  have hw (a : α) : Measurable[𝒢] (w a) :=
    (stronglyMeasurable_condExp.measurable).ennreal_ofReal
  have happly (A : Set α) (ω : Ω) :
      condLawDiscrete μ 𝒢 X ω A = ∑' a : α, if a ∈ A then w a ω else 0 := by
    rw [condLawDiscrete, Measure.sum_apply_of_countable]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ A <;>
      simp [Measure.dirac_apply, Set.indicator, ha, w]
  have hmeas (A : Set α) : Measurable[𝒢] fun ω => condLawDiscrete μ 𝒢 X ω A := by
    simp_rw [happly]
    exact Measurable.tsum fun a => by
      by_cases ha : a ∈ A
      · simpa only [ite_eq_left ha] using hw a
      · simp only [ite_eq_right ha, measurable_const]
  have hlaw (A : Set α) :
      (fun ω => condLawDiscrete μ 𝒢 X ω A) =ᵐ[μ]
        condLExp 𝒢 μ ((X ⁻¹' A).indicator (1 : Ω → ℝ≥0∞)) := by
    let f (a : α) : Ω → ℝ≥0∞ := (X ⁻¹' {a}).indicator 1
    have hf (a : α) : Measurable[mΩ] (f a) :=
      measurable_const.indicator (hX (measurableSet_singleton a))
    have hsingle (a : α) : condLExp 𝒢 μ (f a) =ᵐ[μ] w a := by
      let g : Ω → ℝ := (X ⁻¹' {a}).indicator 1
      have hg : Integrable g μ :=
        (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton a))
      have hgn : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => by
        by_cases h : X ω = a <;> simp [g, h]
      have hfg : (fun ω => ENNReal.ofReal (g ω)) = f a := by
        funext ω
        by_cases h : X ω = a <;> simp [f, g, h]
      have he := condLExp_ofReal 𝒢 hg hgn
      rw [hfg] at he
      exact he
    let F (a : α) : Ω → ℝ≥0∞ := if a ∈ A then f a else 0
    have hF (a : α) : Measurable[mΩ] (F a) := by
      by_cases ha : a ∈ A
      · simpa only [F, ite_eq_left ha] using hf a
      · have hFa : F a = 0 := ite_eq_right ha
        rw [hFa]
        exact @measurable_const ℝ≥0∞ Ω _ mΩ 0
    have hsum : (∑' a, F a) = (X ⁻¹' A).indicator (1 : Ω → ℝ≥0∞) := by
      funext ω
      rw [ENNReal.tsum_apply, tsum_eq_single (X ω)]
      · by_cases h : X ω ∈ A <;> simp [F, f, Set.indicator, h]
      · intro a ha
        by_cases h : a ∈ A <;> simp [F, f, Set.indicator, h, Ne.symm ha]
    have hterms : ∀ᵐ ω ∂μ, ∀ a : α,
        condLExp 𝒢 μ (F a) ω = if a ∈ A then w a ω else 0 := by
      refine ae_all_iff.2 fun a => ?_
      by_cases ha : a ∈ A
      · have hFa : F a = f a := ite_eq_left ha
        rw [hFa]
        filter_upwards [hsingle a] with ω hω using hω.trans (ite_eq_left ha).symm
      · simp [F, ha]
    have hcond := condLExp_tsum (P := μ) (X := F) 𝒢 (fun a => (hF a).aemeasurable)
    rw [hsum] at hcond
    filter_upwards [hterms, hcond] with ω ht hc
    exact (happly A ω).trans ((tsum_congr ht).symm.trans
      (ENNReal.tsum_apply.symm.trans hc.symm))
  refine ⟨?_, hmeas, ?_⟩
  · have hmass := hlaw univ
    simp only [preimage_univ, indicator_univ, condLExp_one h𝒢] at hmass
    exact hmass.mono fun ω hω => ⟨hω⟩
  · intro A B hB
    rw [lintegral_congr_ae (ae_restrict_of_ae (hlaw A)),
      setLIntegral_condLExp h𝒢 μ _ hB,
      lintegral_indicator (hX (Set.to_countable A).measurableSet)]
    simp [Measure.restrict_apply, h𝒢 B hB, Set.inter_comm]

end KPZ
