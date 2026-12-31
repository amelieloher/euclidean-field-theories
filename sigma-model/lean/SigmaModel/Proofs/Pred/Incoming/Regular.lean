module

public import SigmaModel.Statements.Pred.Incoming
public import SigmaModel.Proofs.Pred.Incoming.QuadraticRegular

/-!
# CutIncomingRegular (P2:L949–953, L2316–2323, L2440–2450)
Add the normalized quadratic jets to the incoming remainder jets.
-/

public section

namespace SigmaModel

open Compact CompactQuartic SigmaModel.Pred PredIncoming

private theorem incoming_jet_sub {R n : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (K : Matrix (Site R R) (Site R R) ℝ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (remainder K U) q I v = jet U q I v - jet (spinQuadratic K) q I v := by
  unfold jet
  rw [remainder_extension, iteratedFDeriv_sub_apply
    ((smooth_at_config hU hq).of_le (by simp))
    ((smooth_at_config (quadratic_smooth K) hq).of_le (by simp))]
  rfl

theorem CutIncomingRegular.proof : CutIncomingRegular.Stmt := by
  intro n hn csp B hcsp hB M₄ M' hM₄ hM'
  obtain ⟨D, hD, hquad⟩ := quadratic_jet_estimates n hcsp hB
  refine ⟨M₄ + M' + D, csp, by positivity, hcsp, ?_⟩
  intro R _ hR b τ p M hb hτ hM U K hreg hK
  obtain ⟨hsmooth, hinv, _, hrem⟩ := hreg
  obtain ⟨hbound, hlocal⟩ := hquad R K hK
  refine ⟨hsmooth, hinv, ?_, ?_⟩
  · intro q hq m hm hm' I v hv
    have hr := (hrem m hm (by omega) I v hv q hq).1
    rw [show max 4 m = 4 by omega, hM] at hr
    have hq' := hbound q m hm hm' I v hv
    have he := incoming_jet_sub hsmooth K hq I v
    rw [show jet U q I v = jet (remainder K U) q I v +
      jet (spinQuadratic K) q I v by linarith only [he]]
    refine (abs_add_le _ _).trans ((add_le_add hr hq').trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · intro q hq q' hq' m hm hm' I v hv j s hagree
    have hr := (hrem m hm (by omega) I v hv q hq).2 q' hq' j s hagree
    rw [ite_eq_left (show m < 8 by omega)] at hr
    have hq'' := hlocal q q' m hm' I v hv j s hagree
    have he₁ := incoming_jet_sub hsmooth K hq I v
    have he₂ := incoming_jet_sub hsmooth K hq' I v
    rw [show jet U q I v - jet U q' I v =
      (jet (remainder K U) q I v - jet (remainder K U) q' I v) +
      (jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v) by
        linarith only [he₁, he₂]]
    refine (abs_add_le _ _).trans ((add_le_add hr hq'').trans ?_)
    rw [mul_comm (Real.exp _) M', ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end SigmaModel
