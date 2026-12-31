module

public import SigmaModel.Statements.Cal.Failures
import SigmaModel.Proofs.Cal.OmissionMass.Level
import SigmaModel.Proofs.Compact.Laws.WeightSupport
import SigmaModel.Proofs.Gap.ChainReverse
import SigmaModel.Proofs.Grad.InitialRemoval.Proof
import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel

/-!
# `CalOmissionMass` (P2:L1887–1901, L4628–4630)

Every stage of the chain satisfies the omission hypothesis of the failure estimates. At the first
stage there are no spin cutoffs, so the omitted input laws are dominated by the torus law. At an
observation step, the terminal step and the appended steps, the enlarged domain is
`E_cut < 8T`, which contains the running domain `E_cut ≤ 6T`, and the omitted input law is the
omitted law of the level, whose mass is at most one by `CalOmissionMass.levelLaw_mass_le_one`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace CalOmissionMass

/-- The first stage: no spin cutoffs, P2:L4630. -/
private theorem initial_omission {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (hn : 3 ≤ n) (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    (d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P) (hstep : InitialStep d t) :
    Cal.OmissionMass d := by
  refine ⟨Set.univ, MeasurableSet.univ, Set.subset_univ _, fun A => ?_⟩
  have h0 := (HistoryInitialKernel.proof n hn t C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 R hR hg d hd hsm hstep).2.1
  obtain ⟨-, -, -, -, -, -, hcut, -⟩ := hstep
  refine (GradInitialRemoval.omittedInputOn_le d hcut A Set.univ).trans ?_
  rw [h0]
  unfold torusLaw normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- An observation step, on the enlarged domain `E_cut < 8T`. -/
private theorem observation_omission {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    {t : Tests} {g : Grid} (hg : g.Legal) [LinearOrder g.TestLabel]
    (hf : CutoffGuards (R := g.fine) (n := n) t) (hc : CutoffGuards (R := g.coarse) (n := n) t)
    (d : StepData g.X g.Y g.Y g.TestLabel n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {θ : ℝ} {a : Allocation g}
    (hθ : 1 / 2 ≤ θ) (hθ' : θ ≤ 2) (hstep : ObservationStep g d φ t U S θ a) {j : ℕ}
    (hS : g.LocalCentres t.τ j S)
    (hmass : ∀ E : Finset g.X, omittedLaw t d.b U E Set.univ ≤ 1) :
    Cal.OmissionMass d := by
  have hτ : 0 < t.τ := hc.1.2.2.2.2.1
  have hT : 0 < t.T := hc.1.2.2.2.2.2.2.2.1
  have hker := (HistoryObservationKernel.proof n hn φ hφ t C P c₀ cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g hg hf hc d hd hsm U S θ a hθ hθ' hstep
    (GapChainReverse.centres_smooth hτ hS)).2.1
  obtain ⟨-, -, -, -, hrun, -⟩ := hstep
  refine ⟨{q | Ecut t.rate q < 8 * t.T}, (CompactLaws.isOpen_ecut_lt _ _).measurableSet,
    ?_, fun A => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hrun] at hz
    exact lt_of_le_of_lt hz.1 (by linarith)
  · rw [hker A]
    exact hmass A

/-- The terminal step and the appended steps, on the enlarged domain `E_cut < 8T`. -/
private theorem terminal_omission {R n : ℕ} [NeZero R] [LinearOrder (Bond R)]
    (hn : 3 ≤ n) (hR : 3 ≤ R) {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    (d : StepData (Site R R) Empty (Site R R) (Bond R) n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {f : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ f)
    (hmass : ∀ E : Finset (Site R R), omittedLaw t d.b U E Set.univ ≤ 1) :
    Cal.OmissionMass d := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have hker := (HistoryTerminalKernel.proof n hn t C P c₀ cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 R hR hg d hd hsm U a₂ f hstep).2.1
  obtain ⟨-, -, -, hrun, -⟩ := hstep
  refine ⟨{q | Ecut t.rate q < 8 * t.T}, (CompactLaws.isOpen_ecut_lt _ _).measurableSet,
    ?_, fun A => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hrun] at hz
    have h6 : Ecut t.rate z.1 ≤ 6 * t.T := hz
    exact lt_of_le_of_lt h6 (by linarith)
  · rw [hker A]
    exact hmass A

end CalOmissionMass

open CalOmissionMass in
/-- P2:L1887–1901, L4628–4630. -/
theorem CalOmissionMass.proof : CalOmissionMass.Stmt := by
  intro r hr
  obtain ⟨H₀, hH₀, hmass⟩ := levelLaw_mass_le_one r hr
  obtain ⟨hn, -, -, hφ, -⟩ := hr
  refine ⟨H₀, hH₀, ?_⟩
  intro s hs D hH hD ref
  have hm := hmass s hs D hH hD ref
  obtain ⟨hsn, -, -, -, -, -, hhist, -, hobsB, hclock, -, hlevel, -⟩ := hD
  rw [← hsn] at hn
  obtain ⟨hlaw, h0, h1, h2⟩ := hhist ref
  obtain ⟨⟨-, -, -, hbratio⟩, -⟩ := hclock
  have hside := hs.2.2.2.2.2.2.2.2.1 ref
  refine ⟨?_, fun i => ?_, fun A hA i => ?_⟩
  · let := s.levelNeZero hs ref 0
    let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    let : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
    obtain ⟨rp, rs, hstep, -⟩ := h0
    exact initial_omission hn (hside 0 (Nat.zero_le _)) (hlevel ref 0).1 (D.initial ref).data
      rp rs hstep
  · let := s.levelNeZero hs ref i.castSucc
    let := s.levelNeZero hs ref i.succ
    let := (D.steps ref i).order
    obtain ⟨rp, rs, hstep, -, hpb, -⟩ := h1 i
    obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcen⟩, -⟩ := hobsB ref i
    have hθ := hbratio i.val i.isLt
    refine observation_omission hn hφ hleg (hlevel ref i.castSucc).1 (hlevel ref i.succ).1
      (D.steps ref i).data rp rs hθ.1 hθ.2 hstep hcen.2.1 fun E => ?_
    rw [hpb]
    exact hm i.castSucc E
  · let := s.levelNeZero hs ref i
    let := (A i).order
    obtain ⟨rp, rs, -, hstep, hpb, -⟩ := hA.2 i
    refine terminal_omission hn (hside i.val (Nat.le_of_lt_succ i.isLt)) (hlevel ref i).1
      (A i).data rp rs hstep fun E => ?_
    rw [hpb]
    exact hm i E

end SigmaModel
