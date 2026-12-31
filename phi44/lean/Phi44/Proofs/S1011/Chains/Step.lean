module

public import Phi44.Defs.S1011.Chains
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! The tower identity and the difference of two chain expectations
(paper lines 3496 and 3506–3509). -/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs

private theorem chains_gibbsLaw_add_const {X : Type*} [Fintype X] (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext x
  simp_rw [neg_add, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos (-c)).ne']

private theorem chains_transport_data {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N')
    (H F : TorusField N → ℝ) :
    (Measurable H → Measurable (transportEnergy e H)) ∧
    (Measurable F → Measurable (transportEnergy e F)) ∧
    (HasGibbsDensity H → HasGibbsDensity (transportEnergy e H)) ∧
    (Integrable F (gibbsLaw H) → Integrable (transportEnergy e F) (gibbsLaw (transportEnergy e H))) ∧
    (∫ x, transportEnergy e F x ∂gibbsLaw (transportEnergy e H)) = ∫ x, F x ∂gibbsLaw H := by
  subst N'
  exact ⟨id, id, id, id, rfl⟩

private theorem chains_native_tower (posterior : ObservationPosterior.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {H F : TorusField (b * N) → ℝ}
    (hH : Measurable H) (hD : HasGibbsDensity H) (hF : Measurable F)
    (hInt : Integrable F (gibbsLaw H)) (hStep : StepDomain b N H)
    (hCond : Measurable (condExp b H F)) :
    (∫ x, F x ∂gibbsLaw H) = ∫ y, condExp b H F y ∂gibbsLaw (rgStep b N H) := by
  let X := TorusSite (b * N)
  let Y := TorusSite N
  let P := (gibbsLaw H).prod (stdGaussianField Y)
  let obs (p : TorusField (b * N) × TorusField N) := blockAvg b N *ᵥ p.1 + p.2
  have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hfst : P.map Prod.fst = gibbsLaw H := measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = stdGaussianField Y := measurePreserving_snd.map_eq
  have hObs : Measurable obs := by
    change Measurable (fun (p : TorusField (b * N) × TorusField N) (y : Y) =>
      (∑ x : X, blockAvg b N y x * p.1 x) + p.2 y)
    fun_prop
  have hp := posterior X Y _ P H (blockAvg b N) Prod.fst Prod.snd hH measurable_fst
    measurable_snd (indepFun_prod measurable_id measurable_id) hfst hsnd
  have hmap : P.map obs = gibbsLaw (rgStep b N H) := by
    rw [show rgStep b N H = _ from funext (rgStep_eq b H hStep)]
    simpa only [conditionalPotential, neg_add'] using hp.2.2.2.2
  have hIntP : Integrable (fun p => F p.1) P := by
    rw [← hfst] at hInt
    exact hInt.comp_aemeasurable measurable_fst.aemeasurable
  have hCE : P[fun p => F p.1 | MeasurableSpace.comap obs inferInstance] =ᵐ[P]
      fun p => condExp b H F (obs p) :=
    (hp.2.2.2.1 F hF hIntP).2
  have hm : MeasurableSpace.comap obs inferInstance ≤
      (inferInstance : MeasurableSpace (TorusField (b * N) × TorusField N)) := hObs.comap_le
  have : SigmaFinite (P.trim hm) := by infer_instance
  rw [← hfst, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
    ← hmap, integral_map hObs.aemeasurable hCond.aestronglyMeasurable,
    ← integral_congr_ae hCE, integral_condExp hm]

/-- Integrating one step of a chain recovers the fine-level expectation. -/
public theorem chains_tower (posterior : ObservationPosterior.Stmt)
    {b Q M k n : ℕ} [NeZero b] [NeZero Q]
    {H : (j : ℕ) → TorusField (levelSide Q b M j) → ℝ}
    (hChain : IsChain b Q M k n H) {i : ℕ} (hki : k ≤ i) (hin : i < n)
    (F : TorusField (levelSide Q b M i) → ℝ) (hH : Measurable (H i)) (hF : Measurable F)
    (hInt : Integrable F (gibbsLaw (H i)))
    (hCond : Measurable (condExp b (toStep (hin.trans_le hChain.le_depth) (H i))
      (toStep (hin.trans_le hChain.le_depth) F))) :
    (∫ x, F x ∂gibbsLaw (H i)) =
      ∫ y, condExp b (toStep (hin.trans_le hChain.le_depth) (H i))
        (toStep (hin.trans_le hChain.le_depth) F) y ∂gibbsLaw (H (i + 1)) := by
  let e := levelSide_succ Q b M i (hin.trans_le hChain.le_depth)
  obtain ⟨hmH, hmF, hD, hI, he⟩ := chains_transport_data e (H i) F
  obtain ⟨c, hc⟩ := hChain.step i hki hin
  rw [show H (i + 1) = _ from funext hc, chains_gibbsLaw_add_const, ← he]
  exact chains_native_tower posterior (hmH hH)
    (hD (hChain.hasGibbsDensity i hki hin.le)) (hmF hF) (hI hInt)
    (hChain.stepDomain i hki hin) hCond

/-- The difference of two chain expectations after one step, e.Dstep (line 3509). -/
public theorem chains_Dstep (posterior : ObservationPosterior.Stmt)
    {b Q M k n : ℕ} [NeZero b] [NeZero Q]
    {HA HB : (j : ℕ) → TorusField (levelSide Q b M j) → ℝ}
    (hA : IsChain b Q M k n HA) (hB : IsChain b Q M k n HB)
    {i : ℕ} (hki : k ≤ i) (hin : i < n)
    (F : TorusField (levelSide Q b M i) → ℝ)
    (hHA : Measurable (HA i)) (hHB : Measurable (HB i)) (hF : Measurable F)
    (hFA : Integrable F (gibbsLaw (HA i))) (hFB : Integrable F (gibbsLaw (HB i)))
    (hPA : Integrable (condExp b (toStep (hin.trans_le hA.le_depth) (HA i))
      (toStep (hin.trans_le hA.le_depth) F)) (gibbsLaw (HA (i + 1))))
    (hPB : Integrable (condExp b (toStep (hin.trans_le hB.le_depth) (HB i))
      (toStep (hin.trans_le hB.le_depth) F)) (gibbsLaw (HA (i + 1))))
    (hPAm : Measurable (condExp b (toStep (hin.trans_le hA.le_depth) (HA i))
      (toStep (hin.trans_le hA.le_depth) F)))
    (hPBm : Measurable (condExp b (toStep (hin.trans_le hB.le_depth) (HB i))
      (toStep (hin.trans_le hB.le_depth) F))) :
    let PA := condExp b (toStep (hin.trans_le hA.le_depth) (HA i))
      (toStep (hin.trans_le hA.le_depth) F)
    let PB := condExp b (toStep (hin.trans_le hB.le_depth) (HB i))
      (toStep (hin.trans_le hB.le_depth) F)
    (∫ x, F x ∂gibbsLaw (HA i)) - (∫ x, F x ∂gibbsLaw (HB i)) =
      ((∫ y, PB y ∂gibbsLaw (HA (i + 1))) - (∫ y, PB y ∂gibbsLaw (HB (i + 1)))) +
        ∫ y, (PA y - PB y) ∂gibbsLaw (HA (i + 1)) := by
  dsimp only
  rw [chains_tower posterior hA hki hin F hHA hF hFA hPAm,
    chains_tower posterior hB hki hin F hHB hF hFB hPBm, integral_sub hPA hPB]
  ring

end Phi44.Proofs
