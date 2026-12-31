module

public import Phi44.Proofs.P1.Couple.LinkCovarianceBound
public import Phi44.Defs.S8a.StepObjects

/-! Block covariance bounds on the native site type of the fine level. -/

namespace Phi44.Proofs

open Matrix

/-- Transport the block precision estimate along the equality of sides. -/
public theorem coupling_native_block_covariance_bound {b N L : ℕ} [NeZero b] [NeZero N] [NeZero L]
    (hL : L = b * N) (ho : Odd b) (P R : Matrix (TorusSite L) (TorusSite L) ℝ) (hP : P.PosDef)
    {c t E : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hR : FormLE (c • (-laplacian L + t • (1 : Matrix _ _ ℝ))) R)
    (hPR : FormLE (R - E • (1 : Matrix (TorusSite L) _ ℝ)) P)
    (hE : E ≤ (min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹) / 2) :
    let T := (blockAvg b N).submatrix id (siteCast hL)
    let d := min c (1 / 2) * ((b : ℝ) ^ 2)⁻¹
    FormLE (P + Tᵀ * T)⁻¹ ((d / 2)⁻¹ • (1 : Matrix (TorusSite L) _ ℝ)) := by
  subst L
  exact coupling_block_covariance_bound ho P R hP hc ht hR hPR hE

end Phi44.Proofs
