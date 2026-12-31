module

public import SigmaModel.Proofs.Step.NominalFold.Ball
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds

/-! Tested budget of one constant on a ball key (L2090). -/

public section

namespace SigmaModel.TermFamily

open scoped Classical

/-- A constant placed on the ball graph costs at most its norm times exp(2s). -/
theorem ball_constant_tested {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
    (T : Periods G) (hM : 0 < M) (u s : ℝ) (hs : 0 ≤ s) (c : 𝕜) :
    let A : TermFamily 𝕜 n G := fun o Q E _ =>
      if Q = T.ball M o ∧ E = T.bondsIn (T.ball M o) then c else 0
    A.IsLocal T r u ∧ A.NormLe T r M u s (Real.exp (2 * s) * ‖c‖) := by
  refine constant_key_tested (T.ball M) (fun o => T.bondsIn (T.ball M o))
    (Tools.ball_key_support T hM) c ?_
  intro o
  have hl : (T.load M (T.ball M o) : ℝ) ≤ 2 := by
    exact_mod_cast Tools.ball_load_le_two T M o
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg c)
  apply Real.exp_le_exp.mpr
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl hs

end SigmaModel.TermFamily
