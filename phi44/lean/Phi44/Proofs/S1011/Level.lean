module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.S7.Entry.Law
import Mathlib.MeasureTheory.Integral.Prod

/-! The first observation marginal and the Gaussian update of the level laws
(paper lines 278–285, 396, 592, 910–914 and 2488). -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem level_transport_volume {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) :
    MeasurePreserving (fun ψ : TorusField n => ψ ∘ siteCast h.symm)
      (volume : Measure (TorusField n)) (volume : Measure (TorusField k)) := by
  cases h
  exact MeasurePreserving.id volume

private theorem level_transport_law {n k : ℕ} [NeZero n] [NeZero k] (h : n = k) (H : TorusField n → ℝ) :
    (gibbsLaw H).map (fun ψ => ψ ∘ siteCast h.symm) =
      gibbsLaw (transportEnergy h H) := by
  cases h
  exact Measure.map_id

private theorem level_transport_density {n k : ℕ} [NeZero n] [NeZero k] (h : n = k)
    (H : TorusField n → ℝ) (hD : HasGibbsDensity H) :
    HasGibbsDensity (transportEnergy h H) := by
  cases h
  exact hD

private theorem level_energy_measurable (b Q M : ℕ) [NeZero b] [NeZero Q]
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
        ih.comp (level_transport_volume e.symm).measurable
      have hm : Measurable (fun p : TorusField (b * N) × TorusField N =>
          Real.exp (-(transportEnergy e (flowEnergy b Q M mass g m)) p.1 -
            1 / 2 * ∑ i, ((blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
        unfold mulVec dotProduct
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    · simpa only [flowEnergy, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : TorusField (levelSide Q b M (m + 1)) => (0 : ℝ)))

public theorem levelLawChain_of (h1 : Phi44.FlowDomain.Stmt) (h2 : Phi44.ObservationPosterior.Stmt)
    (h3 : Phi44.FirstObservationPosterior.Stmt) (h4 : Phi44.FirstObservationPosterior.site.Stmt) :
    Phi44.LevelLawChain.Stmt := by
  intro b Q M _ _ mass g hg
  have hd := flowInDomain_of_flowDomain h1 b Q M hg (mass := mass)
  refine ⟨(h1 b Q M mass g hg).1, hd, ?_, ?_, ?_⟩
  · intro u
    exact (h4.1 (levelSide Q b M 0) mass g hg (fun _ => u) 0).1
  · exact (Entry.firstObservation_marginal h3 h4 (levelSide Q b M 0) mass g hg).2.symm
  · intro m hm
    let N := levelSide Q b M (m + 1)
    let X := TorusSite (b * N)
    let Y := TorusSite N
    let e := levelSide_succ Q b M m hm
    let H := stepEnergy b Q M mass g m
    have hH : Measurable H := by
      rw [show H = _ from stepEnergy_eq b Q M mass g m hm]
      exact (level_energy_measurable b Q M mass g m).comp (level_transport_volume e.symm).measurable
    have hD : HasGibbsDensity H := by
      rw [show H = _ from stepEnergy_eq b Q M mass g m hm]
      exact level_transport_density e _ (hd.1 m (by omega))
    have hmap : (levelLaw b Q M mass g m).map (fun ψ => ψ ∘ siteCast e.symm) = gibbsLaw H := by
      rw [show H = _ from stepEnergy_eq b Q M mass g m hm]
      exact level_transport_law e _
    change gibbsLaw (flowEnergy b Q M mass g (m + 1)) = _
    rw [flowEnergy_succ _ _ _ _ _ _ hm, hmap]
    let P := (gibbsLaw H).prod (stdGaussianField Y)
    have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
    have : IsProbabilityMeasure P := by unfold P; infer_instance
    have hInd : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
    have hfst : P.map Prod.fst = gibbsLaw H := measurePreserving_fst.map_eq
    have hsnd : P.map Prod.snd = stdGaussianField Y := measurePreserving_snd.map_eq
    exact (h2 X Y _ P H (blockAvg b N) Prod.fst Prod.snd hH measurable_fst measurable_snd
      hInd hfst hsnd).2.2.2.2.symm

end Phi44.Proofs
