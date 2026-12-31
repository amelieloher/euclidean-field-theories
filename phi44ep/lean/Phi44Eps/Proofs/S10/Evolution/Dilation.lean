module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Evolution.DilateOne
import Phi44Eps.Proofs.S10.Evolution.DilateTwo
import Phi44Eps.Proofs.S10.Calculus.Weights

/-!
# The contraction by a dilation (paper, e.fix.dilation, line 3622)

`‖μ^u‖ ≤ C u^s ‖μ‖` with `s = 0`, with `s = 1` for total mass zero, and with `s = 2` for two points if the first moment vanishes as well.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelEvolution KernelNorm

private theorem const_mono {D E x : ℝ≥0∞} (hE : E ≠ ⊤) (h : D ≤ E) (v : ℝ) : D * ENNReal.ofReal v * x ≤ ENNReal.ofReal (E.toReal * v) * x := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE]
  exact mul_le_mul_left (mul_le_mul_left h _) _

/-- **The contraction by a dilation** (e.fix.dilation, line 3622). -/
public theorem kernelDilation : KernelDilation.Stmt := by
  intro m hm
  obtain ⟨D₀, hD₀, h0⟩ := dilate_zero hm
  obtain ⟨D₁, hD₁, h1⟩ := dilate_one hm
  obtain ⟨D₂, hD₂, h2⟩ := dilate_two
  have hE : D₀ + D₁ + D₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hD₀, hD₁⟩, hD₂⟩
  refine ⟨(D₀ + D₁ + D₂).toReal, fun μ u hu hu1 => ⟨?_, fun hμ => ⟨?_, fun hm2 hμ1 hk => ?_⟩⟩⟩
  · rw [ofReal_toReal_mul hE]
    refine (h0 μ u hu hu1).trans (mul_le_mul_left ?_ _)
    rw [add_assoc]
    exact le_self_add
  · refine (h1 μ u hu hu1 hμ).trans (const_mono hE ?_ u)
    exact le_add_self.trans le_self_add
  · subst hm2
    exact (h2 μ u hu hu1 hμ hμ1 hk).trans (const_mono hE le_add_self (u ^ 2))

end Phi44Eps.Proofs
