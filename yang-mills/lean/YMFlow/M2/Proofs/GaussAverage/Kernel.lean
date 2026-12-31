module

public import YMFlow.Defs.Admissible
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Resolvent.Resolvent09
import YMFlow.Lib.Resolvent.Resolvent10

/-!
# l.gaussaverage, helper: the kernel `K = D²W_0(1)` of a local action is in the class (e.class)

Copied (not imported) from M2 `Proofs/GaussEquation/Kernel.lean`, the constants of the class made explicit
(`Mk`), so that they depend only on `c`, `C_j` and the constant of `SecondDerivBounds`.

09:20 ("with part (i), given by the type, `K` is of the class (e.class)"): `W.kernel` is symmetric (symmetry of
second derivatives), translation invariant (shift of the index set of the Hessian sum), and its weighted norm
with rate `c/2` is at most `C Σ_X e^{c d(X)} ‖a_X‖_{C²}` (`|X| ≤ 4(2d(X)+1)⁴`); the quadratic bounds are those
of `SecondDerivBounds`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow

variable {N : ℕ} {c ν : ℝ} {Cj : ℕ → ℝ}

/-! ### Symmetry -/

/-! ### Translation invariance -/

/-! ### The weighted norm -/

/-- The constant of the class: `η = Mk⁻¹`. -/
def Mk (N : ℕ) (c C : ℝ) (Cj : ℕ → ℝ) : ℝ :=
  max (max 1 (1 / c)) (max C (Module.finrank ℝ (Lie N) * (16 * (1 + 32 / c) ^ 8) * Cj 2))

theorem one_le_Mk (N : ℕ) (c C : ℝ) (Cj : ℕ → ℝ) : 1 ≤ Mk N c C Cj :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- **The kernel of a local action with the bounds of part (ii) of d.admissible is in the class**
(09:20), with `η = Mk⁻¹` and `ν = c/2`. -/
theorem kernel_inClass (W : LocalTerms N c Cj) {C : ℝ} (h : SecondDerivBounds W C) :
    InClass (Mk N c C Cj)⁻¹ (c / 2) W.kernel := by
  have hc := W.c_pos
  set M : ℝ := Mk N c C Cj with hM
  have hM1 : 1 ≤ M := one_le_Mk N c C Cj
  have hηc : M⁻¹ ≤ c := by
    have h1 : 1 / c ≤ M := (le_max_right 1 (1 / c)).trans (le_max_left _ _)
    have := inv_anti₀ (by positivity) h1
    rwa [one_div, inv_inv] at this
  refine ⟨Lib.Resolvent.kernel_symm W, Lib.Resolvent.kernel_transInv W, ?_, fun A => ?_⟩
  · rw [inv_inv]
    exact (Lib.Resolvent.kernel_wnorm_le W).trans
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
  · have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
    refine ⟨(mul_le_mul_of_nonneg_right hηc hcs).trans (h.1 A).1,
      (h.1 A).2.trans (mul_le_mul_of_nonneg_right ?_ hcs)⟩
    rw [inv_inv]
    exact (le_max_left _ _).trans (le_max_right _ _)

end YMFlow.M2.Proofs.GaussAverage
