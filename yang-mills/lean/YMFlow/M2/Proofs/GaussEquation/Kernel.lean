module

public import YMFlow.Defs.Admissible
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Resolvent.Resolvent10

/-!
# x.gaussequation, helper: the kernel `K = D²W_0(1)` of a local action is in the class (e.class)

09:20 ("with part (i), given by the type, `K` is of the class (e.class)"): `W.kernel` is symmetric (symmetry of
second derivatives), translation invariant (shift of the index set of the Hessian sum), and its weighted norm
with rate `c/2` is at most `C Σ_X e^{c d(X)} ‖a_X‖_{C²}` (`|X| ≤ 4(2d(X)+1)⁴`); the quadratic bounds are those
of `SecondDerivBounds`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussEquation

open YMFlow

variable {N : ℕ} {c ν : ℝ} {Cj : ℕ → ℝ}

/-! ### Symmetry -/

/-! ### Translation invariance -/

/-! ### The weighted norm -/

/-- **The kernel of a local action with the bounds of part (ii) of d.admissible is in the class**
(09:20). -/
theorem kernel_inClass (W : LocalTerms N c Cj) {C : ℝ} (h : SecondDerivBounds W C) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν W.kernel := by
  have hc := W.c_pos
  set Cw : ℝ := Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2 with hCw
  set M : ℝ := max (max 1 (1 / c)) (max C Cw) with hM
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hηc : M⁻¹ ≤ c := by
    have h1 : 1 / c ≤ M := (le_max_right 1 (1 / c)).trans (le_max_left _ (max C Cw))
    have := inv_anti₀ (by positivity) h1
    rwa [one_div, inv_inv] at this
  refine ⟨M⁻¹, c / 2, inv_pos.2 hMpos, inv_le_one_of_one_le₀ hM1, by positivity,
    Lib.Resolvent.kernel_symm W, Lib.Resolvent.kernel_transInv W, ?_, fun A => ?_⟩
  · rw [inv_inv]
    exact (Lib.Resolvent.kernel_wnorm_le W).trans
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
  · have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
    refine ⟨(mul_le_mul_of_nonneg_right hηc hcs).trans (h.1 A).1,
      (h.1 A).2.trans (mul_le_mul_of_nonneg_right ?_ hcs)⟩
    rw [inv_inv]
    exact (le_max_left _ _).trans (le_max_right _ _)

end YMFlow.M2.Proofs.GaussEquation
