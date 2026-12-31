module

public import SigmaModel.Statements.Gap.Last
public import SigmaModel.Proofs.Gap.GradProjected
public import SigmaModel.Proofs.Gap.FinalVariance.Terminal
public import SigmaModel.Proofs.Hist.Assembled.Closed.HistoryInverseResult

/-!
# `GapFinalVariance`: the conditional variance bound on the last grid
P2:L6181–6185. The constants of the history inverse depend only on the fixed rules, so the
threshold on `H` is chosen first; the strength of the last level is at least `H`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

open Gap Compact Hist Grad Stiff Del

/-- Conditional variance bound for history recovery, P2:L6181–6185. -/
theorem GapFinalVariance.proof : GapFinalVariance.Stmt := by
  intro n L r hr
  obtain ⟨hn, hL, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hC, hc₀, hcp, rest⟩ := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs₀, -⟩ := rest
  obtain ⟨B, c, b₀, -, -, hb₀, hinverse⟩ :=
    HistoryInverseResult.proof n hn r.α hα r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc₀ hcp
  refine ⟨b₀, hb₀, ?_⟩
  intro H hH β R hs D hD K hK f hf hfb s i g ν R₀ loss
  obtain ⟨hist, -, -, hclk, hguard, -, -, -, hterm⟩ := hD
  let := (r.schedule H β R).levelNeZero hs false 0
  let := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
  let := (D.terminal false).order
  obtain ⟨hp, hsm, hstep, hpb, hZ⟩ := (hist false).2.2.2
  have hinc := hterm.2
  have hH' : b₀ ≤ (D.terminal false).data.b := by
    rw [hpb]
    exact hH.trans (hclk.2.2.1 _ le_rfl)
  have hR : 3 ≤ (r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J) := by
    have h1 := (hguard false (Fin.last (r.schedule H β R).J)).2
    have h2 : 100 ≤ L ^ 2 := by nlinarith
    omega
  obtain ⟨M, -, hM⟩ := hfb
  obtain ⟨hFm, hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hf hM (Fin.last (r.schedule H β R).J)
  have key := GapFinalVariance.terminal_step_variance (p := (D.terminal false).data) hn hR
    (hguard false (Fin.last (r.schedule H β R).J)).1 hC hc₀ hcp hp hsm hstep
    (fun q hq F hF hFb => by
      obtain ⟨hex, hest, -⟩ := hinverse _ hR (Site _ _) Empty (Bond _)
        (D.terminal false).data hH' hp hsm hinc ∅ MeasurableSet.empty q hq F hF hFb
      obtain ⟨G, hG, -⟩ := hex
      exact (hest G hG).2) hFm hFb
  have hlaw : finalLaw D r.t r.a₂ r.cut ∅ =
      terminalLaw r.t (D.terminal false).data.b
        ((D.laws false).U (Fin.last (r.schedule H β R).J))
        (fun q => (D.terminal false).data.Z ∅ (spinState q))
        (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e) ∅ := by
    unfold finalLaw
    rw [hZ, hpb]
  have hvar : levelVar D r.t K f (Fin.last (r.schedule H β R).J) =
      varL2 (compactLaw r.t (D.terminal false).data.b
        ((D.laws false).U (Fin.last (r.schedule H β R).J)))
        (projected K f (Fin.last (r.schedule H β R).J)) := by
    rw [hpb]
    rfl
  change 0 ≤ levelVar D r.t K f (Fin.last (r.schedule H β R).J) -
      varL2 (finalLaw D r.t r.a₂ r.cut ∅) g ∧
    levelVar D r.t K f (Fin.last (r.schedule H β R).J) -
      varL2 (finalLaw D r.t r.a₂ r.cut ∅) g ≤ 2 * ∫ q, R₀ q ∂finalLaw D r.t r.a₂ r.cut ∅
  rw [hlaw, hvar]
  exact key

end SigmaModel
