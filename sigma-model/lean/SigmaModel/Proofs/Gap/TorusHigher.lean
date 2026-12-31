module

public import SigmaModel.Statements.Gap.Lower
public import SigmaModel.Statements.Gap.Last
public import SigmaModel.Statements.Gap.Actual
public import SigmaModel.Statements.Gap.ChainAssembly
public import SigmaModel.Proofs.Gap.TorusReadings

/-!
# `GapTorusHigher.Stmt` from the statements of the parts
P2:L6246–6264, the torus bound for at least four components.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- P2:L6246–6264: the torus bound for n ≥ 4 from statements of the parts. -/
theorem GapTorusHigher.proof_of (readout : GapChainReadout.Stmt) (res : GapActualResample.Stmt)
    (last : GapLastHigher.Stmt) (incr : CalSamplingIncrements.Stmt)
    (remove : DelRegularRemoval.Stmt) (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (normalize : GapNormalizeHigher.Stmt) (iterate : GapHigherRecurrence.Stmt)
    (read : GradLocalFunReading.Stmt) : GapTorusHigher.Stmt := by
  intro n hn a ha
  have hl : ∀ a₂ : ℝ, ∃ (a₃ : ℝ) (K₀ : ℕ), 8 < a₂ → _ := fun a₂ => by
    by_cases h : 8 < a₂
    · obtain ⟨a₃,K₀,h'⟩ := last n hn a₂ h
      exact ⟨a₃,K₀,fun _ => h'⟩
    · exact ⟨0,0,fun h' => absurd h' h⟩
  choose a₃ K₀ hl using hl
  obtain ⟨L,r,hr,hP,hcv,hmesh,cK,S,hcK,hS,uMax,cMax,hu,hc,hua,hread⟩ :=
    readout n (by omega) a ha _ res K₀ a₃ (fun a₂ h => (hl a₂ h).1)
  obtain ⟨E',B,H₁,hE',hB,hH₁,hread⟩ := hread uMax cMax hu le_rfl hc le_rfl
  obtain ⟨H₂,hH₂,hsum⟩ := assembleHigherChain sums terminal normalize iterate remove
      n L hn r hr a ha
    (max (10*r.t.mesh+1) r.moveRadius) (by omega) (le_max_right _ _) uMax cMax B E' hu hua hc hB
  have h8 : 8 < r.a₂ := hcv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨H₃,hH₃,hlast⟩ := (hl r.a₂ h8).2.2 L r hr rfl hmesh uMax hu hua cK hcK S hS a ha
  obtain ⟨H₄,hH₄,hres⟩ := hP
  obtain ⟨H₅,hH₅,hincr⟩ := incr (calRules r a) hcv
  let H := max H₁ (max H₂ (max H₃ (max H₄ H₅)))
  have hH : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H := by
    have := le_refl H
    simpa only [H,max_le_iff] using this
  obtain ⟨C₀,β₄,hC₀,hβ₄,hres⟩ := hres H hH.2.2.2.1
  obtain ⟨Ct,β₃,hCt,hβ₃,hlast⟩ := hlast H hH.2.2.1 C₀ hC₀
  obtain ⟨C,β₂,hC,hβ₂,hsum⟩ := hsum H hH.2.1 Ct hCt
  obtain ⟨β₁,hβ₁,hread⟩ := hread H hH.1
  refine ⟨C,max β₁ (max β₂ (max β₃ β₄)),hC,
    (lt_of_lt_of_le (by linarith [hH.1]) hβ₁).trans_le (le_max_left _ _),?_⟩
  intro β hβ R hR3 _ hR F p hF hD
  have hb : β₁ ≤ β ∧ β₂ ≤ β ∧ β₃ ≤ β ∧ β₄ ≤ β := by simpa only [ge_iff_le,max_le_iff] using hβ
  obtain ⟨hs,D,hDv,-,hmar,hmat,hsc,K,hK,A,A',hA,hA',hAS,hAS',hf⟩ := hread β hb.1 R hR3 hR
  have hside : (r.schedule H β R).sideAt false 0 = R := by
    simp [Schedule.sideAt,side,Rules.schedule]
  let : NeZero ((r.schedule H β R).sideAt false 0) := ⟨by rw [hside]; omega⟩
  refine Gap.localFun_bound read β (C*tBeta n β) (Gap.transport hside β _ ?_) F p hF hD
  intro f _ hfm hfs
  obtain ⟨hE,hP0,hinit,hPn,hstep⟩ := hf f hfm hfs
  let := Gap.meshNeZero r hs hmar
  obtain ⟨hm,hresT⟩ := Gap.terminalResamples r a H C₀ β₄ (hincr H hH.2.2.2.2 0) hres
      hb.2.2.2 D S A A'
    hA hA' hAS hAS' hmat
  have hter := hlast β hb.2.2.1 R hR hs D hDv hmar hm hresT K hK f hfm hfs
  exact hsum β hb.2.1 R hR hs D hDv K hK f hfm hfs _ hsc hE hP0 hinit hPn hstep hter

end SigmaModel
