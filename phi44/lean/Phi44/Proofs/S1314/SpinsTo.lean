module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S1314.Cubic.SourceReplacement
import Phi44.Proofs.S1314.MobilityExp.ChainMarginal
import Phi44.Proofs.S12.EChain.Marginal
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional expectations of the spins given an observation

The reverse kernels of the Markov chain in paper lines 278–284, 396 and 2488
give both recursions. The composed posterior integrates square-integrable
observables, and its marginal gives the (L^2) bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- The two recursions for prediction agree at every field. -/
public theorem predictEqSpinsTo_of (_h1 : ChainConsistency.Stmt) (_h2 : ChainDomination.Stmt)
    (_h3 : LevelLawChain.Stmt) : PredictEqSpinsTo.Stmt := by
  intro b Q M _ _ mass g _ F _ j hj
  exact ae_of_all _ (congrFun (cubic_predict_eq_spinsTo b Q M mass g F j hj))

private theorem measurable_flowEnergy_spins (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (j : ℕ) : Measurable (flowEnergy b Q M mass g j) := by
  induction j with
  | zero =>
    change Measurable (firstEnergy (levelSide Q b M 0) mass g)
    have hsite : Measurable (singleSitePotential mass g) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    unfold firstEnergy Matrix.mulVec dotProduct
    fun_prop
  | succ j ih =>
    by_cases hj : j + 1 ≤ M
    · rw [flowEnergy_succ _ _ _ _ _ _ hj, stepEnergy_eq _ _ _ _ _ _ hj]
      have htransport {n m : ℕ} (h : n = m) (H : TorusField n → ℝ) (hH : Measurable H) :
          Measurable (transportEnergy h H) := by
        subst m
        exact hH
      let V := transportEnergy (levelSide_succ Q b M j hj) (flowEnergy b Q M mass g j)
      have hV : Measurable V := htransport _ _ ih
      let n := levelSide Q b M (j + 1)
      have hm : Measurable (fun p : TorusField (b * n) × TorusField n =>
          Real.exp (-V p.1 - 1 / 2 * ∑ y, ((blockAvg b n *ᵥ p.1) y - p.2 y) ^ 2)) := by
        unfold Matrix.mulVec dotProduct
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    · rw [flowEnergy, dite_eq_right hj]
      exact measurable_const

private theorem posterior_integrable (C : ObservationChain)
    {F : TorusField (C.extSide 0) → ℂ} (hF : MemLp F 2 (C.extLaw 0))
    {ν : Measure (TorusField (C.extSide 0))} (hp : IsProbabilityMeasure ν)
    (hdom : ∃ K : ℝ≥0∞, K < ∞ ∧ ν ≤ K • C.extLaw 0) : Integrable F ν := by
  obtain ⟨K, hK, hle⟩ := hdom
  exact (hF.of_measure_le_smul hK.ne hle).integrable (by norm_num)

private theorem spins_condExp_posterior (C : ObservationChain)
    (hK : ∀ i (hi : i ≤ C.M), Measurable (C.stepLaw i hi))
    (hdom : ∀ d (h : 0 + (d + 1) ≤ C.M + 1) y,
      IsProbabilityMeasure (C.stepLawUp 0 (d + 1) h y) ∧
        ∃ K : ℝ≥0∞, K < ∞ ∧ C.stepLawUp 0 (d + 1) h y ≤ K • C.extLaw 0)
    {F : TorusField (C.extSide 0) → ℂ} (hF : MemLp F 2 (C.extLaw 0))
    (d : ℕ) (h : 0 + d ≤ C.M + 1) :
    Measurable (C.stepLawUp 0 d h) ∧
      (∀ y, IsProbabilityMeasure (C.stepLawUp 0 d h y)) ∧
      ∀ y, C.condExpUp 0 d h F y = ∫ x, F x ∂C.stepLawUp 0 d h y := by
  induction d with
  | zero =>
    exact ⟨Measure.measurable_dirac, fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac _)),
      fun y => (integral_dirac F y).symm⟩
  | succ d ih =>
    have hd : 0 + d ≤ C.M + 1 := by omega
    have hs : 0 + d ≤ C.M := by omega
    obtain ⟨hm, hp, he⟩ := ih hd
    refine ⟨(Measure.measurable_bind' hm).comp (hK _ hs), fun y => (hdom d h y).1, ?_⟩
    intro y
    let P : Kernel _ _ := ⟨C.stepLawUp 0 d hd, hm⟩
    let : IsMarkovKernel P := ⟨hp⟩
    have hi := posterior_integrable C hF (hdom d h y).1 (hdom d h y).2
    change Integrable F ((P ∘ₖ Kernel.const Unit (C.stepLaw (0 + d) hs y)) ()) at hi
    rw [ObservationChain.condExpUp, show C.stepLawUp 0 (d + 1) h y =
      (P ∘ₖ Kernel.const Unit (C.stepLaw (0 + d) hs y)) () from rfl, Kernel.integral_comp hi]
    exact integral_congr_ae (ae_of_all _ he)

/-- Conditional averaging maps the spin (L^2) space into the observation (L^2) space. -/
public theorem spinsToDomain_of (h1 : ChainConsistency.Stmt) (h2 : ChainDomination.Stmt) :
    SpinsToDomain.Stmt := by
  intro b Q M _ _ mass g hg F hF j hj
  let C := depthChain b Q M mass g
  have hd : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  have hK := EChain.measurable_stepLaw C (measurable_flowEnergy_spins b Q M mass g)
  have he := (spins_condExp_posterior C hK (h2 b Q M mass g hg 0) hF (j + 1) hd).2.2
  have hmean (y : TorusField (C.side j)) :
      C.spinsTo j hj F y = ∫ x, F x ∂C.spinsLawGiven j hj y :=
    he (castField (C.extSide_spins j).symm y)
  have hdom (y : TorusField (C.side j)) :
      ∃ K : ℝ≥0∞, K < ∞ ∧ C.spinsLawGiven j hj y ≤ K • C.extLaw 0 :=
    (h2 b Q M mass g hg 0 j hd (castField (C.extSide_spins j).symm y)).2
  obtain ⟨hm, hp, hb⟩ := MobilityExpAux.spinsLawGiven_marginal h1 h2 b Q M mass g hg j hj
  have hmem := EChain.kernelContraction hm hb hp hdom hF
  refine ⟨?_, ae_of_all (levelLaw b Q M mass g j) fun y =>
    ⟨posterior_integrable C hF (hp y) (hdom y), hmean y⟩⟩
  rw [show C.spinsTo j hj F = _ from funext hmean]
  exact hmem

end Phi44.Proofs
