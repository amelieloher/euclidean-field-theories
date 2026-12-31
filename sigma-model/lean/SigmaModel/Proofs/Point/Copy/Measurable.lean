module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Point.Copy.ActionMoments
public import SigmaModel.Proofs.Cost.LabelTwo.Averages
public import SigmaModel.Proofs.Loc.Reflection.Density

/-! `PointCopyMeasurable.Stmt`, L7582–L7587.
Finite copy coefficients preserve square moments and forward integration contracts them. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open FormCalc

private theorem copyHistorySteps {n L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {K : StepRules} {A : ℝ} {σ : ℕ → ℕ → ℝ}
    (hrules : LocRegularRules K φ L Ag A σ)
    {H P D M₀ β Pper : ℝ} {s : StepScales n} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {T : ℕ → ℕ} [∀ k, NeZero (T k)] {J j : ℕ}
    (hhist : LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y T T J j) :
    ∀ k < J, (K.grid k).IsRegular Ag ∧ 0 < b k := by
  intro k hk
  refine ⟨by rw [hrules.2.1]; exact hrules.1, ?_⟩
  obtain ⟨F, W, _, _, _, hguard, _⟩ := hhist.available k hk.le 0
    (fun z _ _ => Real.sqrt_nonneg _)
  exact hguard.strength

/-- Forward integration preserves the copy field's measurability and square moments. -/
theorem PointCopyMeasurable.proof : PointCopyMeasurable.Stmt := by
  classical
  intro n hn φ Ag hφ L _ hL hdy K A σ hrules P D H M₀ Pper β s b B Y
    J j i T _ hij hhist X q hq F hF hm U
  have hr := copyHistorySteps hrules hhist
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hcompat : X.IsCompatible K.grid J := hhist.2.1.compatible
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hcompat hr).1
  let f (I : Idx (Site (T 0) (T 0)) n 1) (h : X.LocHistory J n) :=
    costOneAction (X.liftCopy K.grid 0 i) (F h) (h 0) I
  have hf := PointCopy.action_moments (μ := μ) (X.liftCopy K.grid 0 i) F
    (fun h => h 0) hF.1 (measurable_pi_apply 0) hm
  refine ⟨Measurable.of_eval fun I => ?_, MemLp.of_eval fun I => ?_⟩
  · exact CostLabelTwo.liftHat_measurable Ag (by omega) β hr (hf I).1
  · have hh := (Tools.liftHat_memLp X K.grid b Ag (by omega) β hr q
      (by linarith) (f I) (hf I).2).1
    rw [LocReflectionProof.rectangular_marginal_zero T T K.grid b β (by omega)] at hh
    let : IsProbabilityMeasure (torusLaw β (T 0) (T 0) n) :=
      isProbabilityMeasure_torusLaw (by omega) β (T 0) (T 0)
    exact hh.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq)

end SigmaModel
