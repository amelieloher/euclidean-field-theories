module

public import SigmaModel.Proofs.Pin.Inputs.Fibre
public import SigmaModel.Proofs.Pin.Inputs.VerticalTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The cutoff gap is supported on the exceptional receiving patch of L4621. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}

@[expose] noncomputable def cutoffGap (R : PinRun n L) (i : Fin J) (x : X.Grp i)
    (q : X.LocHistory J n) :=
  let D := R.lift i
  let s := Real.log D.strength
  1 - D.pinCutoff X i x x (s^26) (s/3) (s/2) (q i.castSucc) (q i.succ)

@[expose] def cutoffBad (R : PinRun n L) (i : Fin J) (x : X.Grp i) :
    Set (X.LocHistory J n) :=
  let D := R.lift i
  let s := Real.log D.strength
  {q | ¬∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
    (X.liftBlocks D.grid i x (s^26)) (q i.castSucc) (q i.succ) e < s/3}

omit [NeZero L] in
theorem cutoffGap_smooth (i : Fin J) (x : X.Grp i) :
    PinSmooth (fun q => cutoffGap R i x (X.pinHistory q)) := by
  apply PinSmooth.sub (PinSmooth.const 1)
  exact PinSmooth.pullback_pair (G := X.PinSite J)
    (cutoff_smooth (R.lift i) X i x x _ _ _)
    (fun y => ⟨i.castSucc,y⟩) (fun y => ⟨i.succ,y⟩)

omit [NeZero L] in
theorem cutoffGap_range (i : Fin J) (x : X.Grp i) (q : X.LocHistory J n) :
    0 ≤ cutoffGap R i x q ∧ cutoffGap R i x q ≤ 1 := by
  classical
  unfold cutoffGap LiftStepData.pinCutoff
  dsimp only
  have hr (a b v : ℝ) : 0 ≤ Bg.descendingCutoff a b v ∧ Bg.descendingCutoff a b v ≤ 1 := by
    unfold Bg.descendingCutoff
    constructor <;> linarith [Real.smoothTransition.nonneg ((v-a)/(b-a)),
      Real.smoothTransition.le_one ((v-a)/(b-a))]
  constructor
  · apply sub_nonneg.mpr
    exact Finset.prod_le_one₀ (fun _ _ => (hr _ _ _).1) (fun _ _ => (hr _ _ _).2)
  · exact sub_le_self _ (Finset.prod_nonneg fun _ _ => (hr _ _ _).1)

omit [NeZero L] in
theorem cutoffGap_good (i : Fin J) (x : X.Grp i) (q : X.LocHistory J n)
    (hs : 0 < Real.log (R.lift i).strength) (hq : q ∉ cutoffBad R i x) :
    cutoffGap R i x q = 0 := by
  classical
  let D := R.lift i
  let s := Real.log D.strength
  let S := X.liftBlocks D.grid i x (s^26)
  let d := X.liftPatchChords D.grid D.strength D.nextStrength i S (q i.castSucc) (q i.succ)
  have hd : ∀ e, d e < s/3 := by simpa [cutoffBad,d,S,s,D] using hq
  have hd0 : ∀ e, 0 ≤ d e := by
    intro e
    rcases e with e | e | y <;>
      simp only [d,TorusChain.liftPatchChords] <;> split <;>
      first | exact le_rfl | (unfold TorusChain.liftFineChord; positivity) |
        (unfold TorusChain.liftParentChord; positivity)
  have hf (e : EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i.val+1)) ⊕ X.Grp i) :
      Bg.descendingCutoff ((s/3)^2) ((s/2)^2) (d e^2) = 1 := by
    unfold Bg.descendingCutoff
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · have h₁ : d e^2 ≤ (s/3)^2 := pow_le_pow_left₀ (hd0 e) (hd e).le _
      have h₂ : (s/3)^2 ≤ (s/2)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (sub_nonneg.mpr h₂)
  unfold cutoffGap LiftStepData.pinCutoff
  dsimp only
  rw [Finset.union_idempotent]
  change 1 - ∏ e, Bg.descendingCutoff ((s/3)^2) ((s/2)^2) (d e^2) = 0
  simp [hf]

private theorem bad_measurable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (d : I → Ω → ℝ) (hd : ∀ e, Measurable (d e)) (s : ℝ) :
    MeasurableSet {q | ¬∀ e, d e q < s} := by
  rw [show {q | ¬∀ e, d e q < s} = (⋂ e, {q | d e q < s})ᶜ by ext; simp]
  exact (MeasurableSet.iInter fun e => measurableSet_lt (hd e) measurable_const).compl

omit [NeZero L] in
theorem cutoffBad_measurable (i : Fin J) (x : X.Grp i) :
    MeasurableSet (cutoffBad R i x) := by
  unfold cutoffBad
  dsimp only
  apply bad_measurable
  intro e
  have hpair : Continuous (fun q : X.LocHistory J n => (q i.castSucc,q i.succ)) :=
    (continuous_apply i.castSucc).prodMk (continuous_apply i.succ)
  let D := R.lift i
  let S := X.liftBlocks D.grid i x (Real.log D.strength^26)
  have hc := LiftChordProof.patchChord_continuous (n := n) X D.grid D.strength
    D.nextStrength i S e
  exact (hc.comp hpair).measurable

omit [NeZero L] in
theorem cutoffGap_moment (i : Fin J) (x : X.Grp i)
    (p Q : ℝ) (hp : 0 < p) (hQ : 0 ≤ Q)
    (hs : 0 < Real.log (R.lift i).strength) [IsFiniteMeasure (R.law X J)]
    (hμ : R.law X J (cutoffBad R i x) ≤ ENNReal.ofReal Q) :
    eLpNorm (cutoffGap R i x) (ENNReal.ofReal p) (R.law X J) ≤
      ENNReal.ofReal (Q^(1/p)) := by
  have hm := (cutoffGap_smooth (R := R) i x).history_memLp (R.law X J) (ENNReal.ofReal p)
  refine (eLpNorm_mono hm.aestronglyMeasurable
    (g := (cutoffBad R i x).indicator (fun _ => (1:ℝ))) (fun q => ?_)).trans ?_
  · by_cases hq : q ∈ cutoffBad R i x
    · rw [Set.indicator_of_mem hq, Real.norm_of_nonneg (cutoffGap_range i x q).1, norm_one]
      exact (cutoffGap_range i x q).2
    · rw [Set.indicator_of_notMem hq, cutoffGap_good i x q hs hq]
  · rw [eLpNorm_indicator_const (cutoffBad_measurable (R := R) i x).nullMeasurableSet
      (by simp [hp]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      enorm_one, one_mul, ← ENNReal.ofReal_rpow_of_nonneg hQ (by positivity)]
    exact ENNReal.rpow_le_rpow hμ (by positivity)

end SigmaModel.PinInputs


