module

public import SigmaModel.Proofs.Stiff.ClockConditional.HistoryControl
public import SigmaModel.Proofs.Stiff.ClockConditional.Reference
public import SigmaModel.Proofs.Stiff.ClockConditional.Trial
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Proof

/-!
# ClockConditional (P2:L2440–2463, L2481, L2993, L3009–3014)

Conditional data, continuity in the trial ratio, and symmetries of the reference output.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix

namespace SigmaModel

open ClockConditional in
/-- Assemble the two trials at the absolute history input rate one. -/
theorem ClockConditional.proof : ClockConditional.Stmt := by
  intro d hd φ hφ
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨v₀, hv₀, hChain⟩ := ChainConditional.proof d hd φ hφ 1 zero_lt_one
  refine ⟨v₀, hv₀, ?_⟩
  intro r hr hsize ht hPred hC hc hp P K hP hK
  subst φ
  have hτ : 0 < r.t.τ := ht.valid.2.2.2.2.1
  obtain ⟨C₀, c₀, bChain, hC₀, hc₀, hbChain, hChain⟩ :=
    hChain r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc hp
  obtain ⟨bPred, _, hPred⟩ := hPred
  obtain ⟨N, hSymm⟩ := reference_symmetry hn hsize ht hC hc hp hP hK
  refine ⟨C₀, c₀, max bChain (max bPred (r.t.τ^2)⁻¹), (N : ℝ),
    hC₀, hc₀, hbChain.trans (le_max_left _ _), ?_⟩
  intro Ch ch vh hCh _ hch _ hvh g g' hPair hN b hb k I I' κ hLevel S S' hCentres T T' hSys
  have hbPred := ((le_max_left bPred (r.t.τ^2)⁻¹).trans (le_max_right bChain _)).trans hb
  have hbτ := ((le_max_right bPred (r.t.τ^2)⁻¹).trans (le_max_right bChain _)).trans hb
  have hbChain' := (le_max_left bChain _).trans hb
  have hb1 := hbChain.trans hbChain'
  have hTrial (G : Grid) (hG : G.Legal) (hL : G.L = r.L) (I₀ : Incoming G (d+1))
      (hReg : StepRegular r.t.τ r.csp b r.M r.M' r.p I₀.U I₀.K)
      (hStrip : StripBound r.L r.α r.A r.E r.cK I₀.K (planeFold G.fine (convKer κ)))
      (S₀ : Config G.Y (d+1) → Config G.X (d+1))
      (hCentre : ∃ Sstar, CompactCentreEstimates G r.φ I₀ b r.t.τ r.t.kpen r.t.δ r.t.σ
        r.Cc r.ac r.Ader r.j Sstar S₀)
      (T₀ : TrialSystem (r.input P G I₀ S₀)) (hT : r.System P.cm b (r.input P G I₀ S₀) T₀) :
      ∃ W, r.Trial b I₀ Ch ch vh (T₀.stage r.φ r.t P.cm b) W := by
    have hLocal := hCentre.elim fun _ h => h.2.1
    obtain ⟨hSym, hSum⟩ :=
      ScalarHessianMatrix.proof (d+1) hn G.fine r.t.τ r.csp b r.M r.M' r.p I₀.U I₀.K hτ hReg
    obtain ⟨hQuad, -, -, hAsym, hCoercive, hMom, hEq, hBound, hRow, -⟩ :=
      hPred b hbPred G hG hL k κ I₀.K hLevel.bound hSym hSum hStrip
    apply trial_of_pointwise hn hsize hG ht.valid hC hc hp hReg hLocal hT
    intro θ hθ
    let : LinearOrder (r.input P G I₀ S₀).g.TestLabel := T₀.order
    let : LinearOrder G.TestLabel := T₀.order
    let stage := T₀.stage r.φ r.t P.cm b θ
    have hStage := hT.stage θ hθ
    obtain ⟨W, hφW, htW, hbW, hIW, hSW, hZW, hInput⟩ :=
      hChain r.t ht.valid G hG stage.data I₀ S₀ stage.allocation θ hbChain' hbτ
        hStage.rules.1 hStage.rules.2 (hT.incoming θ hθ) hStage.inputs.rotation hStage.step
        (ht.guards G.coarse hG.1) r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac r.M r.Ader r.j
        hsize.precision.1 hReg hQuad hAsym hCoercive hMom hEq hBound hRow hCentre
    have hbW' : W.b = b := hbW
    exact ⟨W, hφW, htW, hbW', hIW, hSW, hZW,
      hInput.mono_history (hC₀.le.trans hCh) hCh hch hvh (hbW'.symm ▸ zero_le_one.trans hb1)⟩
  have hStrip' : StripBound r.L r.α r.A r.E r.cK I'.K (planeFold g'.fine (convKer κ)) := by
    rw [hLevel.kernel]
    intro x y
    rw [sub_self, abs_zero]
    have hA := hsize.strip.1
    have hE := hsize.strip.2.1
    unfold stripWeight
    positivity
  obtain ⟨W, hW⟩ := hTrial g hPair.legal.1 hPair.block.1 I hLevel.actual.1 hLevel.strip
    S hCentres.actual T hSys.actual
  obtain ⟨W', hW'⟩ := hTrial g' hPair.legal.2 hPair.block.2 I' hLevel.reference.1 hStrip'
    S' hCentres.reference T' hSys.reference
  refine ⟨W, W', hW, hW', ?_⟩
  have hN' : N ≤ g'.coarse := by
    have hNg : N ≤ g.coarse := by exact_mod_cast hN
    have := hPair.room.2
    omega
  obtain ⟨D, hRules⟩ := hSys.rules
  have hLocal := hCentres.reference.elim fun _ h => h.2.1
  intro θ hθ
  obtain ⟨hφW, htW, hbW, hIW, hSW, hZW⟩ := hW'.data θ hθ
  change (W' θ).centres = S' at hSW
  rw [ConditionalData.output, hφW, htW, hbW, hIW, hSW, hZW]
  exact hSymm hPair.legal.2 hPair.block.2 hPair.reference hN' hb1 hLocal hCentres.symmetric
      hLevel.symmetry T' D hRules.reference hSys.reference θ hθ

end SigmaModel
