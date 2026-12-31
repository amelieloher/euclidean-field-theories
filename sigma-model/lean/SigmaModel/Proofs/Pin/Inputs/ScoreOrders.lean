module

public import SigmaModel.Proofs.Pin.Inputs.MomentTools
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Monotonicity in the common score order of L4578 and L4683.
-/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped ENNReal NNReal

theorem score_order_mono {n : ℕ} (K : StepRules) (X : TorusChain) (β : ℝ)
    (b : ℕ → ℝ) (i : ℕ) (A : Lattice → Config Lattice n → ℝ)
    {p q : ℝ≥0} {C a a' : ℝ} (hb : 1 ≤ b i) (hC : 0 ≤ C)
    [IsProbabilityMeasure (X.locMarginal (n := n) K.grid b β i)]
    (hpq : p ≤ q) (haa : a ≤ a')
    (h : SpinScoreLe K X β b i A q (C*(b i)^(-a'))) :
    SpinScoreLe K X β b i A p (C*(b i)^(-a)) := by
  intro w hw hu
  obtain ⟨hm,hn⟩ := h w hw hu
  refine ⟨hm, (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq)).trans
    (hn.trans ?_)⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) hC)

end SigmaModel.PinInputs
