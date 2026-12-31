module

public import YMFlow.M3.Proofs.Reduction.Lns

/-!
# l.reduction, helper: `(𝒢_R, 𝒩_R)` is a pair

`𝒟` is odd under the inversion (`Dker0_inv`: the exponents of the transports satisfy
`kU(m_{ιe}, x_{ιe}) = kU(m_e, x_e) + κ_e`), hence `𝒩_R = 𝒮_R𝒟*` commutes with the inversion; with l.kernels the
pair `(𝒢_R, 𝒩_R)` satisfies `IsPair` (`isPair_fund`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}

section Fund

variable {c₁ : ℝ} {Cj₁ : ℕ → ℝ} {W0 : LocalTerms N c₀ Cj₀} {X : Lie N}
  {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S)
include hF

theorem gg_g {R : ℝ} (hR : 2 ≤ R) : Lib.Ward.GG (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (G R).labFF) :=
  Lib.Ward.gg_of_poly (hF.1 R hR).2.2.2.2.1

end Fund

end YMFlow.M3.Proofs.Reduction
