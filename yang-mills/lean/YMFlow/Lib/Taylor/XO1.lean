module

public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Torus.Torus06

/-!
# The magnetic field along a line: `U^{(t)} = exp((t - t₀)A) U^{(t₀)}`

Taken from `YMFlow.M2.Proofs.FixedField.S4.magField_shift` (`M2/Proofs/FixedField/S4/WSum.lean`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow

variable {N : ℕ}

theorem magField_shift (X : Lie N) (t t₀ : ℝ) :
    magField X t = expMul ((t - t₀) • magA1 X) (magField X t₀) := by
  funext e
  simp only [magField_eq_expMul, expMul, Pi.smul_apply]
  rw [← YMFlow.Lib.Torus.expSU_add_smul, add_sub_cancel]

end YMFlow.Lib.Taylor
