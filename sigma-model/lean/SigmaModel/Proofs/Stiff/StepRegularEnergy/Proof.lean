module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Pred.Incoming.QuadraticRegular
import SigmaModel.Proofs.Moves.EndCounts.EnergySum

/-!
# StepRegularEnergy

The step bounds P2:L2313–2327 imply regularity in the sense of P2:L945–955.
P2:L2355–2362 describes the kernel lift. For regularity on the finite grid,
the quadratic estimate uses the pair support and the summability of the kernel,
as in the locality argument at P2:L2440–2444.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Pred

namespace StepRegularEnergy

private theorem regular_remainder {R n : ℕ} [NeZero R] {τ rate b M' p : ℝ}
    {M : ℕ → ℝ} {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : StepRegular τ rate b M M' p U K) :
    IsRegularEnergy τ (max (M 4) M') rate (remainder K U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CompactQuartic.remainder_extension]
    exact h.1.sub (CompactQuartic.quadratic_smooth K)
  · intro a q hq
    simp only [remainder, h.2.1 a q hq, CompactQuartic.quadratic_invariant]
  · intro q hq m hm hm4 I v hv
    have hsize := (h.2.2.2 m hm (hm4.trans (by decide)) I v hv q hq).1
    rw [max_eq_left hm4] at hsize
    exact hsize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro q hq q' hq' m hm hm3 I v hv j s hs
    have hagree := (h.2.2.2 m hm (hm3.trans (by decide)) I v hv q hq).2 q' hq' j s hs
    rw [ite_eq_left (hm3.trans_lt (by decide : 3 < 8)), mul_comm] at hagree
    exact hagree.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end StepRegularEnergy

theorem StepRegularEnergy.proof : StepRegularEnergy.Stmt := by
  intro n _ M M' B csp _ hM' hB hcsp
  obtain ⟨D, hD, hquad⟩ := PredIncoming.quadratic_jet_estimates n hcsp hB
  refine ⟨max (max (M 4) M' + D) 1, le_max_right _ _, ?_⟩
  intro R _ τ b p U K _ _ hstep _ _ hK
  obtain ⟨hsize, hagree⟩ := hquad R K hK
  have hQ : IsRegularEnergy τ D csp (spinQuadratic (n := n) K) :=
    ⟨CompactQuartic.quadratic_smooth K, fun a q _ => CompactQuartic.quadratic_invariant K a q,
      fun q _ m hm hm4 => hsize q m hm hm4,
      fun q _ q' _ m _ hm3 => hagree q q' m hm3⟩
  have hsum := (StepRegularEnergy.regular_remainder hstep).fun_add hQ
  have hU : (fun q => remainder K U q + spinQuadratic K q) = U := by
    funext q
    exact sub_add_cancel _ _
  rw [hU] at hsum
  exact hsum.weaken (by positivity) (le_max_left _ _) le_rfl

end SigmaModel
