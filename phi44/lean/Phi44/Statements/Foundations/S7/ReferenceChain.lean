module

public import Phi44.Defs.S7.Reference

/-!
# Background: identities of the Gaussian chain (paper lines 608–611, 1665)
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Background** (paper lines 608–611 and 1665): in the Gaussian chain, with `ν, t > 0`, `t` the mass at level `m` (side
`b N`) and `b²t` that at level `m + 1` (side `N`):
* `C_{m+1}(ν, b²t) = T C_m(ν, t) T* + I` (line 1665: "`C_{m+1} = TC_mT* + I`"; `φ_{m+1} = Tφ_m + ξ`). This is the recursion
  of `refCov` used by `e.reverse` (line 610) and at lines 1665, 1894, 2130, 3712, 3732. No cast
  is needed: `refCov b m (b * N)` is a matrix on the torus of side `b N`.
* `e.reverse` (lines 610–611), the law of total covariance: `C_m(ν, t) = Γ_m + J_m C_{m+1}(ν, b²t) J_m*`;
* `J_m = C_m T* C_{m+1}⁻¹` (paper line 1665). With the masses at levels `m` and `m + 1` related by `b²`, the right hand side is
  the one-link specialisation of `condMean`; that identification, with the cast of the sides, is the third conjunct of
  `ReferenceChain.compose.Stmt` (`Background/ReferenceCompose`).
Not numbered statements; they are displayed or used without proof. `b` odd is needed for the nesting of the blocks. -/
def ReferenceChain.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N] (m : ℕ) (ν t : ℝ), 0 < ν → 0 < t →
    refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) =
        blockAvg b N * refCov b m (b * N) ν t * (blockAvg b N)ᵀ + 1 ∧
    refCov b m (b * N) ν t =
        refGamma b m N ν t + refJ b m N ν t * refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) * (refJ b m N ν t)ᵀ ∧
    refJ b m N ν t = refCov b m (b * N) ν t * (blockAvg b N)ᵀ * (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t))⁻¹

end Phi44
