module

public import SigmaModel.Proofs.Del.ReverseDensity.Setting
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
import SigmaModel.Proofs.Hist.InverseSupport.Main

/-!
# From the hypotheses of u.del.reverseDensity to its setting on one grid (P2:L3776–3778)
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

variable {g : Grid} [LinearOrder g.TestLabel]
  {D : ConditionalData g 2} {p : StepData g.X g.Y g.Y g.TestLabel 3}
  {c B a csp M' power Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}

theorem setting_of_input (hL : 10 ≤ g.L) {C : ℝ} {Q : ℕ} {c₀ cPath θ Ct ct atail : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) {alloc : Allocation g}
    (hin : D.Input c B a csp M' power Cc ac Ch ch vh M Ader j) (hb : D.b = p.b)
    (hcf : CutoffGuards (R := g.fine) (n := 3) D.tests)
    (hcc : CutoffGuards (R := g.coarse) (n := 3) D.tests) (hZ : p.Z ∅ = D.Z)
    (hR : RuleProperties p C Q c₀ cPath) (hS : RuleSmooth p C Q)
    (hstep : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2) {S : Config g.Y 3 → Config g.X 3}
    (hcen : CompactCentreEstimates g D.φ D.incoming D.b D.tests.τ D.tests.kpen D.tests.δ
      D.tests.σ Cc ac Ader j S D.centres)
    (htail : DelResidualControl D S Ct ct atail) :
    Setting D p S C Q c₀ cPath θ alloc j Ct ct atail := by
  have hτ : 0 < D.tests.τ := hcf.1.2.2.2.2.1
  have hcoarse : 3 ≤ g.coarse := hin.1.1
  have hsm := DelPairedReverse.centres_smooth hτ hcen.2.1
  have F₀ : DelPairedReverse.StepFacts D p :=
    DelPairedReverse.stepFacts (alloc := alloc) HistoryNormalisation.proof
      HistoryObservationKernel.proof D p hC hc₀ hcP hin.2.1 hin.1 hb hZ hcoarse hcf hcc
      hR hS hstep hθ hθ' hsm
  obtain ⟨hfin, -, hwt, -, -, hpi⟩ := HistoryNormalisation.proof 3 le_rfl C Q c₀ cPath
    hC hc₀ hcP g.coarse hcoarse g.X g.Y g.TestLabel p hR hS ∅ MeasurableSet.empty
  obtain ⟨-, -, hker, -⟩ := HistoryObservationKernel.proof 3 le_rfl D.φ hin.2.1 D.tests C
    Q c₀ cPath hC hc₀ hcP g hin.1 hcf hcc p hR hS D.incoming.U D.centres θ alloc hθ
    hθ' hstep hsm
  have hinv := (HistoryInverseSupport.proof 3 le_rfl C Q c₀ cPath hC hc₀ hcP
    g.coarse hcoarse g.X g.Y g.TestLabel p hR hS).2.2
  exact
    { legal := hin.1
      L10 := hL
      valid := hcf.1
      rules := hR
      step := hstep
      b := hb
      Z := hZ
      guards := hcc
      loc_centres := hcen.2.1
      centres_close := fun V hV x => ⟨(hcen.2.2.2.2 V hV x).1, (hcen.2.2.2.2 V hV x).2.1⟩
      tail := htail
      facts := F₀
      finite := hfin
      weight := hwt
      Z_pos := fun r hr => lt_of_lt_of_le one_pos (hpi r hr).2.1
      prob := fun r hr => (hpi r hr).2.2.1
      support := fun r hr γ h => hR.domains.2.2.2.2.1 (hR.domains.2.2.2.1 (hinv r hr γ h))
      factor := fun U hU => by
        rw [hb, ← hZ]
        exact (hker U hU).1
      incoming := continuousOn_incoming hin.2.2.2.2.2.1.1
      Zm := hin.2.2.2.2.2.2.2.2.1 }

omit [LinearOrder g.TestLabel] in
theorem incrementData_of_input (hL : 10 ≤ g.L) {agr E : ℝ} {s₀ : ℕ} {θ : ℝ}
    {alloc : Allocation g} (hB : 0 ≤ B) (hcsp : 0 < csp)
    (hE : ∀ x : g.X, ∑ y : g.X, Real.exp (-(2 * csp) * siteDist x y) ≤ E)
    (hτ : D.tests.τ < 1) (hin : D.Input c B a csp M' power Cc ac Ch ch vh M Ader j)
    (hinc : IncrementMatch true D.tests.τ 1 agr s₀ D.incoming.U D.incoming.U)
    (hstep : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc) :
    ∃ I : IncrementData g, I.φ = D.φ ∧ I.U = D.incoming.U ∧ I.τ = D.tests.τ ∧
      I.s₀ = s₀ ∧ I.agr = agr ∧ I.S = B*E ∧ I.M = |M 4| := by
  have hq := hin.2.2.2.2.1
  have hreg := hin.2.2.2.2.2.1
  refine ⟨{ φ := D.φ, U := D.incoming.U, K := D.incoming.K, τ := D.tests.τ, agr := agr,
            S := B*E, M := |M 4|, s₀ := s₀, legal := hin.1, L := hL, bump := hin.2.1,
            τ_lt := hτ, smooth := hreg.1, sym := hq.1, rows := fun x => ?_,
            M_nonneg := abs_nonneg _, jets := fun q hq' x u hu => ?_, inc := hinc,
            mean := hstep.2.2.2.2.2.2.2.1 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine (Finset.sum_le_sum fun y _ => hq.2.2.2 x y).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hE x)
    ring_nf
  · have h := (hreg.2.2.2 1 le_rfl (by norm_num) ![x] ![u]
      (fun i => by fin_cases i; simpa using hu) q hq').1
    refine h.trans ?_
    rw [show max 4 1 = 4 from rfl]
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg hcsp.le (Nat.cast_nonneg _)

end SigmaModel.DelReverseDensity
