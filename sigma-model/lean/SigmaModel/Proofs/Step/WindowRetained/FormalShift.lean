module

public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Convert the multiplied exponent Taylor polynomial to the retained orders of
the exponent itself, LowWindowRetainedBound, L2036–L2038. -/

public section

namespace SigmaModel.WindowRetained

open Finset

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (I : FormalInput G G') (Y : G') (φ : Leg G G' → Amb n)

/-- Removing the leading two numerator terms is exactly a shift of the Taylor index. -/
theorem formal_shift (g : ℝ) (_hg : g ≠ 0) (N : ℕ) :
    (∑ j ∈ range (N + 2), g ^ ((j : ℤ) - 2) *
      (PowerSeries.coeff j (I.exponentAt Y)).eval φ) =
      (g ^ (-2 : ℤ) * (PowerSeries.coeff 0 (I.exponentAt Y)).eval φ +
        g ^ (-1 : ℤ) * (PowerSeries.coeff 1 (I.exponentAt Y)).eval φ) +
      ∑ j ∈ range N, g ^ j * (I.term j Y).eval φ := by
  rw [Nat.add_comm N 2, Finset.sum_range_add]
  congr 1
  · simp [Finset.sum_range_succ]
  · apply sum_congr rfl
    intro j hj
    unfold FormalInput.term
    have h : ((2 + j : ℕ) : ℤ) - 2 = (j : ℤ) := by omega
    rw [h, zpow_natCast, Nat.add_comm]

end SigmaModel.WindowRetained
