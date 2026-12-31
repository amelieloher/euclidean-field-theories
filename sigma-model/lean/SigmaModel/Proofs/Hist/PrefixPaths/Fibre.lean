module

public import SigmaModel.Proofs.Hist.PrefixPaths.PathArea
public import SigmaModel.Proofs.Hist.PrefixPaths.PathWeight
public import SigmaModel.Proofs.Hist.PrefixPaths.WeightedMap

/-! # A fixed marked path prefix (P2:L1949–1963)

Change variables in the restricted input measure for a fixed marked prefix and
a single omission set at the fractional endpoint.
-/

public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist MeasureTheory
open scoped ENNReal

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
private theorem input_density (hr : RuleProperties d C P c₀ cPath) :
    d.input = (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ •
      (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) := by
  rw [StepData.input, normalize, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hr.normalizer.1
      (Filter.Eventually.of_forall (inWeight_nonneg hr))]

omit [DecidableEq Y] in
private theorem omission_density (hr : RuleProperties d C P c₀ cPath) (D : Finset X) :
    d.omittedInput D = (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ •
      (d.area.withDensity fun q => ENNReal.ofReal (omissionWeight d D q)).map Prod.fst := by
  classical
  rw [← Measure.map_smul _ measurable_fst.aemeasurable, ← withDensity_smul _
    ((omissionWeight_measurable hr D).ennreal_ofReal)]
  unfold StepData.omittedInput
  congr 1
  congr 1
  funext q
  simp only [omissionWeight, Pi.smul_apply, smul_eq_mul]
  split_ifs with hq
  · rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hr.normalizer.2.le),
      ENNReal.ofReal_inv_of_pos hr.normalizer.2]
    congr 4
    exact Finset.prod_congr rfl fun x _ => by
      split_ifs <;> rfl
  · simp

omit [DecidableEq Y] in
/-- Measure transport with the common input normalizer and the enlarged fine domain. -/
theorem fraction_fibre_le (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (w : List (Attempt d.rules)) (hf : ∀ a ∈ w, a.2.isSome = true)
    (j : J) (mark : (d.rules j).Mark) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (U : Set (Config X n)) (hU : MeasurableSet U) (hU' : Prod.fst '' d.running ⊆ U)
    (S : Set (State X Y n)) (hS : MeasurableSet S) (D : Finset X)
    (hdata : ∀ r ∈ S, r ∈ d.inputSupport ∧ SupportedWord r w ∧
      (runState r w, mark) ∈ (d.rules j).support ∧
      pathOmissions d (j :: w.map Sigma.fst) ((d.rules j).path mark s (runState r w)) = D) :
    ((d.input.restrict S).map (fun r => ((d.rules j).path mark s (runState r w)).1)) ≤
      ENNReal.ofReal (C ^ (w.length + 1) * (Real.exp (C ^ 2 / (2 * cPath)) *
        Real.exp (-c₀ * d.b * w.length - cPath / 2 * d.b * s ^ 2))) •
        d.omittedInputOn U D := by
  let T : State X Y n → State X Y n := fun r => d.pathEquiv j mark s (runState r w)
  let K := Real.exp (C ^ 2 / (2 * cPath)) *
    Real.exp (-c₀ * d.b * w.length - cPath / 2 * d.b * s ^ 2)
  have hC : 0 ≤ C := zero_le_one.trans hr.positive.1
  have hmT : Measurable T :=
    (pathEquiv_measurable hr hp j mark hs hs₁).comp (runState_measurable hr w)
  have hchart (r : State X Y n) (hrS : r ∈ S) : runState r w ∈ d.chart :=
    hr.domains.2.2.2.2.1 (by
      simpa using (hr.runCount r (hdata r hrS).1 w (hdata r hrS).2.1).1 w.length le_rfl)
  have he r (hrS : r ∈ S) : T r = (d.rules j).path mark s (runState r w) :=
    ((hr.path hp j mark _ (hdata r hrS).2.2.1 (hchart r hrS)).2.2 s hs hs₁).1
  have hmap :
      ((d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)).restrict S).map T ≤
      ENNReal.ofReal (C ^ (w.length + 1) * K) •
        (d.area.withDensity fun r => ENNReal.ofReal (omissionWeight d D r)) := by
    rw [ENNReal.ofReal_mul (pow_nonneg hC _), mul_comm]
    refine map_restrict_withDensity_le hmT hS (omissionWeight_measurable hr D).ennreal_ofReal
      (map_fraction_le hr hp w j mark hs hs₁) ((ae_restrict_iff' hS).2 ?_)
    filter_upwards [] with r hrS
    obtain ⟨hi, hw, hsupp, hD⟩ := hdata r hrS
    rw [he r hrS, ← ENNReal.ofReal_mul (by dsimp [K]; positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [hD] using path_weight_le hr hp hi hw hf hsupp hs hs₁)
  let f : State X Y n → Config X n := fun r => ((d.rules j).path mark s (runState r w)).1
  have hm : Measurable f := measurable_fst.comp
    ((hr.normalized j).2.2.2.2.2.2.1.comp
      (measurable_const.prodMk (measurable_const.prodMk (runState_measurable hr w))))
  have hmem : ∀ᵐ r ∂d.input.restrict S, r ∈ S :=
    (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun _ h => h)
  have hpush : (d.input.restrict S).map f =
      ((d.input.restrict S).map T).map Prod.fst := by
    rw [Measure.map_map measurable_fst hmT]
    exact Measure.map_congr (hmem.mono fun r hrS => congrArg Prod.fst (he r hrS).symm)
  change (d.input.restrict S).map f ≤ _
  rw [hpush, StepData.omittedInputOn]
  have hfull : ((d.input.restrict S).map T).map Prod.fst ≤
      ENNReal.ofReal (C ^ (w.length + 1) * K) • d.omittedInput D := by
    rw [input_density hr, Measure.restrict_smul, Measure.map_smul _ hmT.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, omission_density hr]
    rw [smul_comm (ENNReal.ofReal (C ^ (w.length + 1) * K))]
    have h' := Measure.map_mono hmap measurable_fst
    rw [Measure.map_smul _ measurable_fst.aemeasurable] at h'
    refine Measure.le_iff'.2 fun V => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.le_iff'.1 h' V
  rw [← Measure.restrict_smul]
  refine le_of_eq ?_ |>.trans (Measure.restrict_mono Set.Subset.rfl hfull)
  apply (Measure.restrict_eq_self_of_ae_mem ?_).symm
  rw [← hpush]
  change ∀ᵐ x ∂(d.input.restrict S).map f, U x
  rw [ae_map_iff hm.aemeasurable hU]
  filter_upwards [hmem] with r hrS
  exact hU' ⟨_, hr.pathRunning hp r (hdata r hrS).1 w (hdata r hrS).2.1 j mark
    (hdata r hrS).2.2.1 s hs hs₁, rfl⟩

end
end SigmaModel.HistoryPrefixPaths


