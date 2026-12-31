module

public import SigmaModel.Proofs.Step.WindowRetained.Cutoffs
public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! The local calm margins make all retained attachment and graph masks equal to one,
LowWindowRetainedBound, L2026–L2028. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

/-- Interior margin information from the local prediction statement. -/
structure CalmReadMargins (Q : Finset G') : Prop where
  chord : ∀ o, wide X.g X.T' X.M 1 {o} ⊆ Q →
    ∀ e, endWeight X.g X.T X.T' e o ≠ 0 → ‖X.T.diff s.q e‖ < X.u / 8
  angle : ∀ o, wide X.g X.T' X.M 1 {o} ⊆ Q →
    ∀ x ∈ X.sites {o}, X.turnSq s.V s.q x < (X.Kc * X.u / 2) ^ 2

/-- Every block of the attachment set has its one-M window inside the support. -/
theorem attachment_margin (hg : X.g.IsLawful) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {P Q : Finset G'} (hs : wide X.g X.T' X.M 20 P ⊆ Q)
    {y : G'} (hy : y ∈ wide X.g X.T' X.M 10 P) :
    wide X.g X.T' X.M 1 {y} ⊆ Q := by
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hchain : (10 : ℝ) * X.M / X.g.side + 3 + (1 * X.M / X.g.side + 3) ≤
      20 * X.M / X.g.side + 3 := by
    field_simp
    linarith
  exact (IntegralBase.wide_chain X.g X.T' X.M hchain hy).trans hs

/-- The strict local angle margins remove every attachment cutoff in a retained label. -/
theorem calm_att_one (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hKu : 0 < X.Kc * X.u)
    {P Q : Finset G'} (hs : wide X.g X.T' X.M 20 P ⊆ Q)
    (h : CalmReadMargins X s Q) : X.att s P = 1 := by
  apply att_one_of_small X s P hKu
  intro x _ hx
  let y := X.T.blockOf X.g X.T' x
  have hy : x ∈ X.sites {y} := (Tools.step_mem_sites_iff X hg hc _ _).mpr (by simp [y])
  have hm := h.angle y (attachment_margin X hg hM hs hx) x hy
  refine hm.le.trans ?_
  nlinarith [sq_nonneg (X.Kc * X.u)]

end SigmaModel.WindowRetained
