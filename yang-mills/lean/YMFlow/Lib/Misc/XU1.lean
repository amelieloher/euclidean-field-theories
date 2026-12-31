module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Series.Series02

/-!
# YMFlow.Lib.Misc.XU1

Library subject `Misc`: small lemmas with the same type in two M2 proofs, copied here unchanged except for their
namespace. Sources:

- `hasStrictFDerivAt_expM`: `YMFlow.M2.Proofs.Output` (`LogF.lean`, this proof) and `YMFlow.M2.Proofs.FieldDensity` (`Log.lean`:
  `logMat_strict`); stated, as FieldDensity uses it, for the Frobenius norm on the matrices (the proof holds for any)
- `coarseZ_smul`: `YMFlow.M2.Proofs.GraphsTorus` (`Shift.lean`, this text) and `YMFlow.M2.Proofs.OnEvent` (`KerT.lean`: `coarseZ_side`)
- `Sρ_nonneg`: `YMFlow.M2.Proofs.Localisation` (`Gauss.lean`, this text) and `YMFlow.M2.Proofs.Comparison` (`GaussLip.lean`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem hasStrictFDerivAt_expM :
    HasStrictFDerivAt (exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) 0 := by
  rw [ContinuousLinearEquiv.coe_refl, ← ContinuousLinearMap.one_def]
  exact hasStrictFDerivAt_exp_zero

theorem coarseZ_smul (b : ℕ) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) :
    coarseZ b ((Lc : ℤ) • v) = (Lf : ℤ) • v := by
  funext i
  simp only [coarseZ, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  exact_mod_cast hL.symm

theorem Sρ_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ Lib.Series.Sρ ρ := by
  unfold Lib.Series.Sρ
  have : Real.exp (-(ρ / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 ≤ (1 - Real.exp (-(ρ / 4)))⁻¹ := inv_nonneg.2 (by linarith)
  positivity

end YMFlow.Lib.Misc
