module

public import Phi44Eps.Defs.S19.Block

/-!
# Section 19: transport over a block (paper, lines 8113–8171)

* `CovarianceTransport.Stmt`: Lemma 19.3 (`l.upper.link`).
* `TransportMartingale.Stmt`: the two unnumbered facts e.upper.mart and e.upper.convex on the vectors `u`, `v'`, `u'`.

Both hold for every torus, every coupling `0 < g ≤ ∞`, every mass and all lengths `0 < r < R` with `(1-ρ) y_r < 1`; the conditions of Section 19 are not needed.
-/

@[expose] public section

open MeasureTheory

namespace Phi44Eps

/-- The hypotheses of Lemma 19.3: `0 ≤ ε ≤ 1/5`, `0 < g ≤ ∞` (with `b = -λ > 0` for `g = ∞`), `0 < r < R`, and `(1-ρ) y_r < 1` (line 8115). -/
structure UpperBlock.IsContractive (B : UpperBlock) : Prop where
  nonneg : 0 ≤ B.ε
  le : B.ε ≤ 1 / 5
  ferroParam : IsFerroParam B.g (-B.lam)
  pos : 0 < B.r
  lt : B.r < B.R
  mass_lt : (1 - B.ρ) * B.y < 1

/-- **Lemma 19.3, Transport of a covariance** (`l.upper.link`, line 8113). Paper: "Let `(1-ρ) y_r < 1`. For every source `h` and every `v : 𝕋_n → ℝ` there is a function `𝒥v` of `k ∈ ℝ^{𝕋_n}` with values in `ℝ^{𝕋_n}`, with
`|𝒥v| ≤ 𝒮⁻¹|v|` at every site, such that `cov_{R,h}(X_v,F) = E[cov_{r,h_r}(X_{𝒥v(h_r)},F) | h_R = h]`, for every smooth function `F` of the field with `|F|+|∂F|` of at most polynomial growth. It satisfies the equation
`(1-𝓛_h) 𝒥v(k) = v + D_{r,R} G_r(k) 𝒥v(k)`."  Line 8111: "`𝒮` is invertible, and `𝒮⁻¹ = ∑_j (D_{r,R}G_r)^j` has nonnegative entries."

Form.
* `𝒥` is a function of `(h,k)` whose values are matrices, so `𝒥v` is linear in `v`, as in the proof (line 8136); its properties are those of `UpperBlock.IsTransport`. The entries lie between zero and those of `𝒮⁻¹`, which gives `|𝒥v| ≤ 𝒮⁻¹|v|`
  (`UpperBlock.IsTransport.abs_le`).
* `𝒥` does not depend on `F`. The functions `F` are of class `C¹` (the paper: smooth).
* `𝒥` is continuous in `(h,k)`. The paper does not say this. It is used without a word where the vectors `v_j` are functions of several observations (e.upper.chain), whose moments are taken. The proof gives it: `𝒥` is an integral of
  `E[𝒦(t)]`, which is continuous in the starting point and in `h`, with the bound `𝒦(t) ≤ e^{-t𝒮}`.
* The equation is in `L²` of the law of `h_r`, with the resolvent of the closed form; see `UpperBlock.IsTransport`. Since `𝒥` is bounded, its right side is in `L²`. -/
def CovarianceTransport.Stmt : Prop :=
  ∀ B : UpperBlock, B.IsContractive →
    IsUnit B.S.det ∧ (∀ x y, 0 ≤ B.S⁻¹ x y) ∧
    ∃ J : B.Fld → B.Fld → B.Mat, Continuous (fun p : B.Fld × B.Fld => J p.1 p.2) ∧ ∀ h, B.IsTransport h (J h)

/-- **The martingale and the size of `v'`** (e.upper.mart and e.upper.convex, unnumbered facts, lines 8158 and 8167). Paper: "Since `d_R = ρ d_r`, (e.upper.transport) with `F = φ(x)` gives `E[u' | h_R = h] = u`." and "By the convexity of the square,
`E[|v'|² | h_R = h] ≤ ρ|v|² + (1-ρ) E[|u'|² | h_R = h]`."

Form. For every transport `J`. The integrals are asserted to converge. Both facts are used in the proofs of Proposition 19.4 and Lemma 19.8. -/
def TransportMartingale.Stmt : Prop :=
  ∀ B : UpperBlock, B.IsContractive → ∀ (h : B.Fld) (J : B.Fld → B.Mat), B.IsTransport h J → ∀ v : B.Fld,
    (∀ x, Integrable (fun k => B.u' J v k x) (B.obs h) ∧ ∫ k, B.u' J v k x ∂B.obs h = B.u h v x) ∧
    Integrable (fun k => sqNorm (B.v' J v k)) (B.obs h) ∧ Integrable (fun k => sqNorm (B.u' J v k)) (B.obs h) ∧
    ∫ k, sqNorm (B.v' J v k) ∂B.obs h ≤ B.ρ * sqNorm v + (1 - B.ρ) * ∫ k, sqNorm (B.u' J v k) ∂B.obs h

end Phi44Eps
