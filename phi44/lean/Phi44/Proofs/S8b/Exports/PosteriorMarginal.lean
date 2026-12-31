module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.S8b.Exports.Posterior
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Marginalization of the first observation posterior from paper lines
2486–2488. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

/-- The first posterior is a measurable kernel in the observation. -/
public theorem exports_spinConditionalLaw_measurable {N : ℕ} [NeZero N] (mass g : ℝ) :
    Measurable (spinConditionalLaw N mass g) := by
  let V (y x : TorusField N) := -spinPotential N mass g y x
  let Z (y : TorusField N) := ∫ x, Real.exp (V y x)
  have hV : Measurable (fun p : TorusField N × TorusField N => V p.1 p.2) := by
    unfold V spinPotential
    fun_prop
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_right'.measurable
  let w (y x : TorusField N) := ENNReal.ofReal (Real.exp (V y x) / Z y)
  have hw : Measurable (Function.uncurry w) :=
    (hV.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  change Measurable (fun y => (volume : Measure (TorusField N)).withDensity (w y))
  exact measurable_withDensity hw

/-- Averaging the first posterior against the level-zero law recovers the spin law. -/
public theorem exports_first_posterior_marginal (hD : FlowDomain.Stmt) (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) :
    (levelLaw b Q M mass g 0).bind (spinConditionalLaw (levelSide Q b M 0) mass g) =
      spinLaw b Q M mass g := by
  let N := levelSide Q b M 0
  let ν := firstObservationLaw N mass g
  let κ := spinConditionalLaw N mass g
  let μ := spinLaw b Q M mass g
  rw [(hChain b Q M mass g hg).2.2.2.1]
  change ν.bind κ = μ
  have hκ : Measurable κ := exports_spinConditionalLaw_measurable mass g
  have hP (y : TorusField N) : IsProbabilityMeasure (κ y) :=
    ((hD b Q M mass g hg).2.1 y).isProbabilityMeasure
  let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
  let : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (firstObservationLaw (levelSide Q b M 0) mass g)
    rw [← (hChain b Q M mass g hg).2.2.2.1]
    exact ((hD b Q M mass g hg).2.2.1 0 (Nat.zero_le M)).isProbabilityMeasure
  let : IsProbabilityMeasure (ν.bind κ) :=
    isProbabilityMeasure_bind hκ.aemeasurable (Filter.Eventually.of_forall hP)
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ν.bind κ).real s = μ.real s
  have he (y : TorusField N) :
      ∫ x, s.indicator (1 : TorusField N → ℝ) x ∂κ y = (κ y).real s :=
    integral_indicator_one hs
  let F (p : TorusField N × TorusField N) := s.indicator (1 : TorusField N → ℝ) p.1
  have hF : Measurable F := (measurable_const.indicator hs).comp measurable_fst
  have hFy : ∃ c : ℝ, ∀ p, |F p| ≤ c := ⟨1, fun p => by
    dsimp only [F]
    by_cases h : p.1 ∈ s <;> simp [h]⟩
  have hPost := (firstObservationPosterior N mass g hg).2.2 F hF hFy
  change (∫ p : TorusField N × TorusField N, s.indicator (1 : TorusField N → ℝ) p.1
    ∂(μ.prod (noiseLaw N))) =
      ∫ y, ∫ x, s.indicator (1 : TorusField N → ℝ) x ∂firstPosterior N mass g y ∂ν at hPost
  simp_rw [← exports_spinConditionalLaw_eq_firstPosterior] at hPost
  change _ = ∫ y, ∫ x, s.indicator (1 : TorusField N → ℝ) x ∂κ y ∂ν at hPost
  have hmap := integral_map (μ := μ.prod (noiseLaw N))
    (φ := fun p : TorusField N × TorusField N => p.1) (f := s.indicator (1 : TorusField N → ℝ))
    measurable_fst.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable
  rw [← hmap, Measure.map_fst_prod, measure_univ, one_smul, integral_indicator_one hs] at hPost
  rw [hPost]
  simp_rw [he]
  have hmeas : Measurable (fun y => κ y s) := (Measure.measurable_coe hs).comp hκ
  rw [measureReal_def, Measure.bind_apply hs hκ.aemeasurable, ← integral_toReal hmeas.aemeasurable]
  · rfl
  · exact Filter.Eventually.of_forall fun y => by
      have := hP y
      exact measure_lt_top (κ y) s

end Phi44.Proofs
