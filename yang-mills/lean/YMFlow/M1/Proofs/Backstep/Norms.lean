module

public import YMFlow.M1.Proofs.Backstep.Poly
import YMFlow.Lib.OneStep.OneStep01

/-!
# Backstep, helper: monotonicity of the weighted norms of polynomials

`‖P‖°_0 ≤ ‖P‖°_ν` and `‖P - P(0)‖°_0 ≤ ‖P - P(0)‖°_ν` for `ν ≥ 0`, and
`‖P‖°_0 = ‖P^{(0)}‖ + ‖P - P(0)‖°_0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open YMFlow
open scoped ENNReal NNReal

variable {N d : ℕ}

theorem wnorm_zero_eq (P : Poly N d) :
    P.wnorm 0 = (‖P.coef 0 (fun i => i.elim0)‖₊ : ℝ≥0∞) + P.wnormNC 0 := by
  unfold Poly.wnorm Poly.wnormNC
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
  congr 1
  rw [tsum_eq_single (fun i => i.elim0)]
  · simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · intro es hes
    exact absurd (funext fun i => i.elim0) hes

theorem wnorm_zero_ne_top {P : Poly N d} {ν' : ℝ} (hν' : 0 ≤ ν') (h : P.wnormNC ν' ≠ ⊤) :
    P.wnorm 0 ≠ ⊤ := by
  rw [wnorm_zero_eq]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ne_top_of_le_ne_top h (Lib.OneStep.wnormNC_mono P hν')⟩

end YMFlow.M1.Backstep
