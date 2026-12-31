module

public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.Foundations.Fnd.ConvexGaussian.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S7.Entry.Law
import Phi44.Proofs.S1011.Level
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Observation laws used in the susceptibility proof

The first observation marginal and the Gaussian update establish the
normalizations and slice integrability needed for the law of the chain
(paper lines 274–284, 396 and 910–914).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem chi_level_transport_volume {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) :
    MeasurePreserving (fun ψ : TorusField n => ψ ∘ siteCast h.symm)
      (volume : Measure (TorusField n)) (volume : Measure (TorusField k)) := by
  cases h
  exact MeasurePreserving.id volume

private theorem chi_level_transport_density {n k : ℕ} [NeZero n] [NeZero k] (h : n = k)
    (H : TorusField n → ℝ) (hD : HasGibbsDensity H) :
    HasGibbsDensity (transportEnergy h H) := by
  cases h
  exact hD

private theorem chi_level_energy_measurable (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (m : ℕ) : Measurable (flowEnergy b Q M mass g m) := by
  induction m with
  | zero =>
    change Measurable (firstEnergy (levelSide Q b M 0) mass g)
    have hsite : Measurable (singleSitePotential mass g) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    unfold firstEnergy dotProduct mulVec
    fun_prop
  | succ m ih =>
    by_cases h : m + 1 ≤ M
    · let N := levelSide Q b M (m + 1)
      rw [flowEnergy_succ _ _ _ _ _ _ h, stepEnergy_eq _ _ _ _ _ _ h]
      let e := levelSide_succ Q b M m h
      have hH : Measurable (transportEnergy e (flowEnergy b Q M mass g m)) :=
        ih.comp (chi_level_transport_volume e.symm).measurable
      have hm : Measurable (fun p : TorusField (b * N) × TorusField N =>
          Real.exp (-(transportEnergy e (flowEnergy b Q M mass g m)) p.1 -
            1 / 2 * ∑ i, ((blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
        unfold mulVec dotProduct
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    · simpa only [flowEnergy, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : TorusField (levelSide Q b M (m + 1)) => (0 : ℝ)))

private theorem chi_step_domain_and_density (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (m : ℕ) (hm : m + 1 ≤ M)
    (hd : HasGibbsDensity (flowEnergy b Q M mass g m)) :
    StepDomain b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m) ∧
      HasGibbsDensity (flowEnergy b Q M mass g (m + 1)) := by
  let N := levelSide Q b M (m + 1)
  let X := TorusSite (b * N)
  let Y := TorusSite N
  let e := levelSide_succ Q b M m hm
  let H := stepEnergy b Q M mass g m
  have hH : Measurable H := by
    rw [show H = _ from stepEnergy_eq b Q M mass g m hm]
    exact (chi_level_energy_measurable b Q M mass g m).comp (chi_level_transport_volume e.symm).measurable
  have hD : HasGibbsDensity H := by
    rw [show H = _ from stepEnergy_eq b Q M mass g m hm]
    exact chi_level_transport_density e _ hd
  let P := (gibbsLaw H).prod (stdGaussianField Y)
  have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hInd : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hfst : P.map Prod.fst = gibbsLaw H := measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = stdGaussianField Y := measurePreserving_snd.map_eq
  obtain ⟨_, hslice, hnext, _⟩ :=
    observationPosterior X Y _ P H (blockAvg b N) Prod.fst Prod.snd hH measurable_fst measurable_snd hInd hfst hsnd
  refine ⟨fun φ' => ?_, ?_⟩
  · change Integrable (fun ψ : TorusField (b * N) =>
        Real.exp (-H ψ - 1 / 2 * ∑ y, ((blockAvg b N *ᵥ ψ) y - φ' y) ^ 2))
    simpa only [neg_add, sub_eq_add_neg] using (hslice φ').1
  · rw [flowEnergy_succ _ _ _ _ _ _ hm]
    exact hnext

private theorem chi_flow_domain : FlowDomain.Stmt := by
  intro b Q M _ _ mass g hg
  let L := levelSide Q b M 0
  have hG := firstObservationPosterior L mass g hg
  have hd : ∀ m ≤ M, HasGibbsDensity (flowEnergy b Q M mass g m) := by
    intro m hm
    induction m with
    | zero =>
      exact (hasGibbsDensity_iff_integrable _).2
        (Entry.firstObservation_marginal firstObservationPosterior firstObservationPosteriorSite L mass g hg).1
    | succ m ih =>
      exact (chi_step_domain_and_density b Q M mass g m hm (ih (Nat.le_of_succ_le hm))).2
  refine ⟨(hasGibbsDensity_iff_integrable _).2 hG.1, ?_, hd, ?_⟩
  · intro u
    apply (hasGibbsDensity_iff_integrable _).2
    have hexp (s : TorusField L) :
        -spinPotential L mass g u s =
          (∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4)) + ∑ x, 32 * u x ^ 2 := by
      rw [spinPotential, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    change Integrable (fun s : TorusField L => Real.exp (-spinPotential L mass g u s))
    simp_rw [hexp, Real.exp_add]
    exact (hG.2.1 u).mul_const _
  · intro m hm
    exact (chi_step_domain_and_density b Q M mass g m hm (hd m (Nat.le_of_succ_le hm))).1

/-- The probability laws of the individual observations agree with the
recursive Gaussian chain. -/
public theorem chi_levelLawChain : LevelLawChain.Stmt :=
  levelLawChain_of chi_flow_domain observationPosterior firstObservationPosterior
    firstObservationPosteriorSite

end Phi44.Proofs
