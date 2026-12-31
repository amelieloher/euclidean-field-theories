module

public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Proofs.Cal.Support.Expectation
public import SigmaModel.Proofs.Cal.Support.Level
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts

/-!
# CalReverseCutoffSupport, P2:L4654, L4573–4582

The initial and appended reverse kernels are the literal reverse measures of one step, with no
observation. Their endpoints on the closed supports are output endpoints of the step, where the
reverse measure is a probability and its expectations are continuous.
-/

public section

namespace SigmaModel

open MeasureTheory
open Compact Stiff Cal Hist CalReverseSupport

private theorem continuous_spinState {R n : ℕ} :
    Continuous (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
  continuous_id.prodMk continuous_const

theorem CalReverseCutoffSupport.proof : CalReverseCutoffSupport.Stmt := by
  intro r hr
  refine ⟨1, le_rfl, fun s hs D _ hCI ref A hA => ⟨?_, fun i => ?_⟩⟩
  all_goals have hG := hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref
  · let := s.levelNeZero hs ref (0 : Fin (s.J+1))
    let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    let := (D.initial ref).order
    intro K
    obtain ⟨-, ⟨hp, hsm, hstep, -, -⟩, -⟩ := hCI.2.2.2.2.2.2.1 ref
    have hd : Admitted (D.initial ref).data :=
      ⟨hs.1, hs.2.2.2.2.2.2.2.2.1 ref 0 (Nat.zero_le _), _, _, _, _, hp, hsm⟩
    have hout : ∀ V ∈ levelSupport D r.t ref 0, spinState V ∈ (D.initial ref).data.output := by
      intro V hV
      have hg := (hG (0 : Fin (s.J+1))).1
      have hT : 0 < r.t.T := by
        have ht := hg.1
        unfold Tests.Valid at ht
        exact ht.2.2.2.2.2.2.2.1
      have hE := ecut_le_of_mem_levelSupport (0 : Fin (s.J+1)) hg hV
      rw [hstep.2.2.2.2.1]
      exact lt_of_le_of_lt hE (by linarith)
    refine ⟨fun V hV => isProbabilityMeasure_reverse hd
      (hp.domains.2.2.2.2.2 (hout V hV)), fun f hf _ => ?_⟩
    refine ContinuousOn.congr ?_ fun V _ => integral_reverse hd f hf (spinState V)
    exact (continuousOn_expectation hd f hf).comp continuous_spinState.continuousOn hout
  · let := s.levelNeZero hs ref i
    let := (A i).order
    intro K
    obtain ⟨hp, hsm, -, hstep, -, -⟩ := hA.2 i
    have hd : Admitted (A i).data :=
      ⟨hs.1, hs.2.2.2.2.2.2.2.2.1 ref i (Nat.lt_succ_iff.mp i.isLt), _, _, _, _, hp, hsm⟩
    have hout : ∀ V ∈ outputSupport s ref i r.a₂ r.cut, spinState V ∈ (A i).data.output := by
      intro V hV
      have ha₂ : 8 < r.a₂ := hr.2.2.2.2.2.2.2.2.2.2.2.1
      have hg := (hG i).1
      have hT : 0 < r.t.T := by
        have ht := hg.1
        unfold Tests.Valid at ht
        exact ht.2.2.2.2.2.2.2.1
      have hE := ((hG i).2.2 V
        (CalReverseMGF.chord_le_of_mem_outputSupport ha₂ hs.2.2.2.1 r.cut hV)).1
      rw [hstep.2.2.2.2.1]
      exact lt_trans hE (by linarith)
    refine ⟨fun V hV => ⟨isProbabilityMeasure_reverse hd
      (hp.domains.2.2.2.2.2 (hout V hV)), ?_⟩, fun f hf _ => ?_⟩
    · refine reverse_compl_eq_zero hd (hout V hV) isClosed_closure fun z hz => subset_closure ?_
      obtain ⟨hzc, hcut⟩ := of_inWeight_pos _ hz
      rw [hstep.2.2.1] at hzc
      refine compactWeight_pos r.t (D.b i.val) ((D.laws ref).U i) hzc fun x => ?_
      rw [← hstep.2.2.2.2.2.2.1 x z (by rw [hstep.2.2.1]; exact hzc)]
      exact hcut (Sum.inl x)
    · refine ContinuousOn.congr ?_ fun V _ => integral_reverse hd f hf (spinState V)
      exact (continuousOn_expectation hd f hf).comp continuous_spinState.continuousOn hout

end SigmaModel
