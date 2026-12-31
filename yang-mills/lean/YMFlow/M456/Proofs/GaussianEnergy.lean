module

public import YMFlow.M456.Proofs.GaussianEnergy.Assembly
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Torus.PA1
import YMFlow.Lib.Gaussian.PK1

/-!
# x.gaussianenergy (13:303-312)

The statement from `KmAll.Stmt` through `Assembly.stmt_of_facts`, with the facts of M1 from the library:
Wick's formula (`momentStmt`), the `ℓ¹` Fourier facts (`l1stmt`), `dim Lie(N) = N² - 1`, the two formulas for
`curl*1_p`, and the realisation of the Gaussian field (`exists_lieField`) with covariance `C_m`, which is
symmetric and positive semidefinite (`covKernel_symm`, `covKernel_psd`) since `Ĉ_m = ΠĜ_mΠ` with
`c|h|⁻² ≤ Ĝ_m ≤ C|h|⁻²` (l.km (i)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    _root_.YMFlow.M456.GaussianEnergy.Stmt N ε K := by
  intro N ε K hK
  obtain ⟨c, ν, C, hc, -, -, hC, hb, -⟩ := hK.2.2
  refine stmt_of_facts K Lib.Misc.momentStmt Lib.Misc.l1stmt Lib.SUChart.finrank_lie
    Lib.Torus.curlTest_support Lib.Torus.tsum_curlTest_mul (fun m => ?_) hK
  obtain ⟨X, hX⟩ := Lib.SUChart.exists_lieField (N := N) (Lib.Gaussian.kernPsd_cov (Lib.Gaussian.goodSym_transInv hc hC (hb m 0).1))
  exact ⟨ℕ → ℝ, inferInstance, _, X, inferInstance, hX⟩

end YMFlow.M456.Proofs.GaussianEnergy
