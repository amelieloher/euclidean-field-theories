module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds

/-! Large-step inequalities used in SelectionIntegralBase, L1302–L1337 and L1675. -/

public section

namespace SigmaModel.IntegralBase

theorem large_geometry (X : StepData) (L : ℕ) (R K : ℝ)
    (hside : X.g.side = L ∨ X.g.side = 5*L)
    (hS : X.S.rStar = R) (_hR : 0 < R)
    (hK : 4 * (5 * (L : ℝ) + 1) ≤ K)
    (hKR : 2 * R ≤ K)
    (hlarge : X.IsLarge 1 K) :
    2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M ∧
    X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M ∧
    X.u ≤ 1 ∧ X.u' ≤ 2 := by
  have hm := hlarge.range.1
  have hM : (4 : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hside' : (X.g.side : ℝ) ≤ 5*L := by
    rcases hside with h|h <;> rw [h] <;> push_cast <;> linarith
  have hcut : 4 * (cutRange X.M : ℝ) ≤ X.M := by
    exact_mod_cast (show 4 * cutRange X.M ≤ X.M from by
      unfold cutRange
      omega)
  have hu := hlarge.ratioU.1
  have hp := hlarge.one_le_p
  have hbig : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α:=ℝ) X.M]
  have hK' : 2 ≤ K := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hsmall : X.u ≤ 1 := by
    have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
    have h₁ := mul_le_mul_of_nonneg_right hbig hε
    have h₂ := hlarge.window.2
    have h₃ := hlarge.small
    simp only [pow_one] at h₃
    have hb : 0 ≤ X.big * X.eps := mul_nonneg (by linarith) hε
    nlinarith [mul_le_mul_of_nonneg_right hK' hb]
  have hlog : 0 ≤ Real.log (2 / X.u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by linarith))
  have hmask := hlarge.mask
  have hh := mul_le_mul_of_nonneg_right hKR hlog
  refine ⟨?_,?_,hsmall,hlarge.ratioU.2.2.trans (by linarith)⟩
  · linarith
  · rw [hS]
    linarith

end SigmaModel.IntegralBase

