module

public import Phi44Eps.Statements.S20.GainStatements

/-!
# Section 20.7: derivatives in the coarse field, Lemma 20.14 and the bounds e.lower.MR (paper, lines 9219–9279)

`∂_y` is the gradient in the field at fixed noise; for a function of `h_0` it is `B.grad 0`. The functions `ψ̄(x)` and `w̄(x)` of `h_0` are twice continuously differentiable (asserted), so all derivatives are ordinary ones.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

namespace LowerBlock

variable (B : LowerBlock)

/-- `l_0(x) = r_0⁻³ (1 + |x|/r_0)^{-3-α}` (line 9220). -/
noncomputable def lZero (x : TorusSite B.N) : ℝ := B.r₀ ^ (-3 : ℝ) * (1 + torusNorm x / B.r₀) ^ (-3 - B.α)

/-- `∂_y ∂_{y'} Φ` at `h_0 = k` for a function `Φ = G(h_0)`. -/
noncomputable def gradTwo (G : B.Fld → ℝ) (k : B.Fld) (y y' : TorusSite B.N) : ℝ := B.grad 0 (fun k' => B.grad 0 G k' y') k y

end LowerBlock

/-- **Lemma 20.14, Derivatives in the coarse field** (`l.lower.derivs`, line 9219), the cubic function: e.lower.dpsi, e.lower.ddpsi. Paper: "Let `l_0(x) := r_0⁻³(1+|x|/r_0)^{-3-α}`. For all sites
`|∂_y ψ̄(x)| ≤ Ξ^C ε K ρ_0(x)² l_0(x-y)`, `|∂_y ∂_{y'} ψ̄(x)| ≤ Ξ^C ε K r_0^{(3-α)/2} ρ_0(x)² l_0(x-y) l_0(x-y')`."

Form. For every value `k` of `h_0`. -/
def LowerDerivatives.partCubic.Stmt : Prop :=
  ForLowerConstants fun S G => ForLowerBlocks S G fun C B => ∀ x : TorusSite B.N,
    ContDiff ℝ 2 (fun k => B.psiBar k x) ∧ ∀ (k : B.Fld) (y y' : TorusSite B.N),
      |B.grad 0 (fun k' => B.psiBar k' x) k y| ≤ B.Ξ ^ C * B.ε * B.K * B.ρ 0 k x ^ 2 * B.lZero (x - y) ∧
      |B.gradTwo (fun k' => B.psiBar k' x) k y y'| ≤ B.Ξ ^ C * B.ε * B.K * B.r₀ ^ ((3 - B.α) / 2) * B.ρ 0 k x ^ 2 * B.lZero (x - y) * B.lZero (x - y')

/-- **Lemma 20.14, Derivatives in the coarse field** (`l.lower.derivs`, line 9219), the coefficient `w̄`: e.lower.dw, e.lower.graddw, e.lower.ddw. Paper: "For … every `m ≥ 0`, with exponents `C` that depend on `m`,
`E[∑_{x,y} ρ_0(x)^m (1+|x-y|/r_0)(∂_y w̄(x))²] ≤ Ξ^C d_0 𝒩`, `E[∑_{x,y} ρ_0(x)^m |∇_y ∂_y w̄(x)|²] ≤ Ξ^C d_0 r_0⁻² 𝒩`, `E[∑_{x,y,y'} ρ_0(x)^m (1+|y-y'|/r_0)(∂_y ∂_{y'} w̄(x))²] ≤ Ξ^C d_0² 𝒩`."

Form. `F` is admissible with `𝒩` and `Ξ^{C₂}ε² ≤ 1`, and `C` does not depend on `C₂`. `m` is a natural number (`ρ ≥ 1`). `∇_y` is the lattice gradient in the site `y`. Integrability is asserted. -/
def LowerDerivatives.partCoefficient.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ (C₁ : ℝ) (m : ℕ), ForLowerBlocks S G fun C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
    let first : B.Fld → ℝ := fun k => ∑ x, ∑ y, B.ρ 0 k x ^ m * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2
    let mixed : B.Fld → ℝ := fun k => ∑ x, B.ρ 0 k x ^ m * B.sqGrad (B.grad 0 (fun k' => B.wbar F k' x) k)
    let second : B.Fld → ℝ := fun k => ∑ x, ∑ y, ∑ y', B.ρ 0 k x ^ m * (1 + torusNorm (y - y') / B.r₀) * B.gradTwo (fun k' => B.wbar F k' x) k y y' ^ 2
    (∀ x, ContDiff ℝ 2 fun k => B.wbar F k x) ∧
    (Integrable first (B.obsLaw 0) ∧ ∫ k, first k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 * 𝒩) ∧
    (Integrable mixed (B.obsLaw 0) ∧ ∫ k, mixed k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 * B.r₀ ^ (-2 : ℝ) * 𝒩) ∧
    Integrable second (B.obsLaw 0) ∧ ∫ k, second k ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.d 0 ^ 2 * 𝒩

/-- **The norms of `ℳ`, `ℛ`, `𝒴`** (e.lower.MR, line 9276, Step 1 of the proof of Proposition 20.4; intermediate statement). Paper: "`‖ℳ‖ + ‖ℛ‖ ≤ Ξ^C ε 𝒩^{1/2}` and `‖𝒴‖ ≤ Ξ^C ε K^{1/2} 𝒩^{1/2}`."

Form. The squares of the norms. `C` does not depend on `C₂`. The side of the torus is large depending on `ε`, `g`, `R`, because the bound for `𝒴` uses Lemma 20.12. Integrability is asserted. -/
def LowerTermNorms.Stmt : Prop :=
  ForLowerConstants fun S G => ∀ C₁ : ℝ, ForLargeLowerBlocks S G fun C B => ∀ (F : B.Fld → ℝ) (𝒩 : ℝ), B.HasInput C₁ F 𝒩 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChain φ H P →
      (Integrable (fun k => sqNorm (B.termM F k)) (B.obsLaw 0) ∧ ∫ k, sqNorm (B.termM F k) ∂B.obsLaw 0 ≤ B.Ξ ^ C * B.ε ^ 2 * 𝒩) ∧
      (Integrable (fun ω => sqNorm (B.termR F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termR F (B.path H ω)) ∂P ≤ B.Ξ ^ C * B.ε ^ 2 * 𝒩) ∧
      Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤ B.Ξ ^ C * B.ε ^ 2 * B.K * 𝒩

end Phi44Eps
