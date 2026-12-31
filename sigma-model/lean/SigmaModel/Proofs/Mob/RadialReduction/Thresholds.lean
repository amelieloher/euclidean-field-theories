module

public import SigmaModel.Proofs.Mob.RadialReduction.Scales

/-! L5186 and L5237. A single strength threshold dominates the finite analytic budgets. -/

public section

namespace SigmaModel.MobRadialReduction

theorem threshold_budgets (Br Bm Bd Bc Ba bout bcard btail blog Cs M₀ Cm Cr A G : ℝ)
    (hBr : 0 ≤ Br) (hBm : 0 ≤ Bm) (hBd : 0 ≤ Bd) (hBc : 0 ≤ Bc) (hBa : 0 ≤ Ba)
    (hbout : 0 ≤ bout) (hbcard : 0 ≤ bcard) (hbtail : 0 ≤ btail) (hblog : 0 ≤ blog)
    (hM₀ : 0 ≤ M₀) (hCm : 0 ≤ Cm) (hCr : 0 ≤ Cr) (hA : 0 ≤ A) :
    let bmin := 2*(Br+Bm+Bd+Bc+Ba+bout+bcard+btail+blog+|Cs|+2*M₀+2*Cm+4*Cr+A+
      Real.exp 1+16+|G|)
    1 < bmin ∧ Real.exp 1 ≤ bmin ∧ blog ≤ bmin ∧ Br ≤ bmin ∧ A ≤ bmin ∧
      Ba ≤ bmin ∧ Bm ≤ bmin ∧ Bd ≤ bmin ∧ Bc ≤ bmin ∧
      bout ≤ bmin/2 ∧ bcard ≤ bmin/2 ∧ btail ≤ bmin/2 ∧ Cs ≤ bmin/2 ∧
      2*M₀+4 ≤ bmin ∧ 16 ≤ bmin ∧ 2*Cm ≤ bmin ∧ 4*Cr ≤ bmin ∧ G ≤ bmin := by
  intro bmin
  dsimp only [bmin]
  have h₁ := abs_nonneg Cs
  have h₂ := abs_nonneg G
  have h₃ := Real.exp_pos 1
  have h₄ := le_abs_self Cs
  have h₅ := le_abs_self G
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄,h₅,hBr,hBm,hBd,hBc,hBa,hbout,hbcard,hbtail,hblog,
      hM₀,hCm,hCr,hA]

end SigmaModel.MobRadialReduction
