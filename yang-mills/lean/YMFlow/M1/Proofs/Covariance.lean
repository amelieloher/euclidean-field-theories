module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.Covariance.Final

/-!
# Statement 4.15 (Covariance): proof

The realization comes from `Real` (independent Gaussian fields from independent standard normal
sequences, with a Cholesky factor of each `Γ_i`). Clauses 1–3 of the body are `Clauses`
(`Series`, `Law`, `GSeries`, `Var`, `Moment`, `Iter`); the field `Z̃` is the `L²(P)` limit of the finite
fields `⟨Y S_n 1_e, Z_{m,j}⟩` (`Tilde`...`Tilde5`; the approximants are test fields with
`C_m`-energy at most that of `1_e`, `Cauchy`), it is Gaussian by the `L²` limit fact (`Tilde2`), its
difference with `Z_{m,j}` is closed (`Close`, `Close2`) hence a gradient (`Poincare`, `Close3`), and it
lies in the mean-square span of the `Z_i` (`Span`...`Span4`).
-/

public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

theorem proof (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε)
    (hFacts : _root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt)
    (hGauss : _root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
      _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
      _root_.YMFlow.Facts.Gauss.RealizeStmt)
    (hLeg : _root_.YMFlow.Legendre.Stmt) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K)
    (hKm : _root_.YMFlow.Km.Stmt N ε K) (hU : _root_.YMFlow.Uniform.Stmt N ε K) :
    _root_.YMFlow.Covariance.Stmt N ε K := by
  obtain ⟨-, hL, hLap⟩ := hFacts
  obtain ⟨κ, hκ, hG⟩ := good_of_km hKm
  refine ⟨varConst κ, varConst_pos hκ.le, fun m j => ⟨?_, fun Ω₀ _ P Z hreal =>
    body_of hL hLap hGauss.2.2.2.1 hFl hLeg hU hKm hκ hG m j hreal⟩⟩
  obtain ⟨Ω₀, i, P, Z, hP, hZ⟩ := realization_exists (fun i : Fin j => kernPsd_gseq hFl hKm (m + i))
  exact ⟨Ω₀, i, P, Z, hP, hZ⟩

end YMFlow.M1.Covariance
