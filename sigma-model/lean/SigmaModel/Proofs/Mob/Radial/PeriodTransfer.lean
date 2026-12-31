module

public import SigmaModel.Proofs.Mob.Radial.FullTransfer
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales

/-! Absorption of the score constant for the shared local action, L5222–L5235. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal

theorem score_weaken {n : ℕ} {K : StepRules} {X : TorusChain} {β : ℝ}
    {b : ℕ → ℝ} {i : ℕ} {f : Lattice → Config Lattice n → ℝ}
    {p : ℝ≥0} {C M : ℝ} (hb : 1 < b i) (hC : C ≤ b i)
    (h : SpinScoreLe K X β b i f p (C*(b i)^(-(M+3)-5))) :
    SpinScoreLe K X β b i f p ((b i)^(-M-4)) := by
  intro w hw hwu
  obtain ⟨hm,hbnd⟩ := h w hw hwu
  refine ⟨hm,hbnd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (score_absorb (zero_lt_one.trans hb) hC).trans
    (Real.rpow_le_rpow_of_exponent_le hb.le (by linarith))

end SigmaModel.MobRadialBounds
