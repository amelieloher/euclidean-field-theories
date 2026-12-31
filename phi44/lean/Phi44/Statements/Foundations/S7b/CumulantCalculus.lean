module

public import Phi44.Defs.S7b.ConditionalLaw

/-!
# Background: derivatives of conditional expectations and cumulants (paper, lines 1281–1284, 1421–1425, 1946)

The exponent of the conditional law contains `⟨Tφ, φ'⟩`, so a derivative in the coarse field adds the factor `(Tφ)(y)` to a
cumulant, and a derivative in a parameter of the potential adds minus the derivative of the potential. The paper uses these rules
in the proofs of Propositions 7.9, 7.13, 7.14, of Lemmas 8.6, 8.8 and 11.1, and displays the gradient formula as (e.gradient).
The hypotheses here are those of a general potential `V` with `V'' + T*T ≥ c > 0`; `MixtureCoercivity.Stmt` gives them for mixtures.
Every statement asserts the finiteness of the normalisers of the laws it reads (`HasGibbsDensity`, `StepDomain`) and the existence of
the moments of the cumulants it reads (`HasJointMoments`). `GibbsLaw.TiltGradient.Stmt` is the gradient formula for a
general linear tilt in the class `HasPolyHigherDerivs`; it covers the spin link (line 3863).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ContDiff

namespace Phi44

/-- A continuous function of at most exponential growth. -/
def HasExpGrowth {X : Type*} [Fintype X] (F : (X → ℝ) → ℝ) : Prop :=
  Continuous F ∧ ∃ K a : ℝ, ∀ φ, |F φ| ≤ K * Real.exp (a * ‖φ‖)

/-- **Background, `e.gradient`** (paper, line 1283): `∂_{φ'} E_V[F | φ'] = E_V[𝒥_V* ∂F | φ']`, entry by entry, for `F` of class `C¹` with
a gradient of at most exponential growth. The conditional expectation is a `C¹` function of `φ'`, so the left side is a true
derivative, and both integrands are integrable. -/
def ConditionalExpectation.Gradient.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b] (N' : ℕ) [NeZero N'] (V : TorusField (b * N') → ℝ) (c : ℝ), 0 < c →
    HasBoundedHigherDerivs V → (∀ φ', HessianGE c (conditionalPotential b V φ')) →
    ∀ J : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ,
      (∀ φ', IsTransfer b V φ' (J φ')) → ∀ F : TorusField (b * N') → ℝ, HasExpGradient F →
        (∀ φ', HasGibbsDensity (conditionalPotential b V φ')) ∧
        (∀ φ', Integrable F (conditionalLaw b V φ')) ∧
        ContDiff ℝ 1 (fun φ' => ∫ φ, F φ ∂conditionalLaw b V φ') ∧
        ∀ φ' y, Integrable (fun φ => ∑ x, J φ' φ x y * sitePartial x F φ) (conditionalLaw b V φ') ∧
          sitePartial y (fun ψ' => ∫ φ, F φ ∂conditionalLaw b V ψ') φ' =
            ∫ φ, ∑ x, J φ' φ x y * sitePartial x F φ ∂conditionalLaw b V φ'

/-- **Background** (paper, lines 1421–1425 and 1946): the joint cumulant of `l ≥ 1` functions in the conditional law is a smooth function of `φ'`,
and its derivative of order `n` at the sites `y_1, …, y_n` is the cumulant with the `n` further entries `(Tφ)(y_i)`. The laws are
probability laws and all the moments exist. -/
def JointCumulant.DerivCoarse.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b] (N' : ℕ) [NeZero N'] (V : TorusField (b * N') → ℝ) (c : ℝ), 0 < c →
    HasBoundedHigherDerivs V → (∀ φ', HessianGE c (conditionalPotential b V φ')) →
    ∀ (l : ℕ), 1 ≤ l → ∀ F : Fin l → TorusField (b * N') → ℝ, (∀ j, HasExpGrowth (F j)) →
      (∀ φ', HasGibbsDensity (conditionalPotential b V φ')) ∧
      ContDiff ℝ ∞ (fun φ' => jointCumulant (conditionalLaw b V φ') F) ∧
      ∀ (n : ℕ) (φ' : TorusField N') (ys : Fin n → TorusSite N'),
        HasJointMoments (conditionalLaw b V φ') (Fin.append F fun i φ => (blockAvg b N' *ᵥ φ) (ys i)) ∧
        derivEntry n (fun ψ' => jointCumulant (conditionalLaw b V ψ') F) φ' ys =
          jointCumulant (conditionalLaw b V φ') (Fin.append F fun i φ => (blockAvg b N' *ᵥ φ) (ys i))

/-- **Background** (paper, lines 1421–1425, 1453, 1890): along `W_s = W + s G` a cumulant of functions that do not depend on `s`
satisfies `∂_s cum_s(F) = -cum_s(G, F)`. The hypotheses hold on a neighbourhood of `s`. Near `s₀` the laws are probability laws and
the moments of `F` exist, and at `s₀` those of `(G, F)`. -/
def JointCumulant.DerivParameter.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W G : (X → ℝ) → ℝ) (c s₀ : ℝ), 0 < c →
    ContDiff ℝ 2 W → ContDiff ℝ 2 G → HasExpGrowth G →
    (∀ᶠ s in nhds s₀, HessianGE c fun φ => W φ + s * G φ) →
    ∀ (l : ℕ), 1 ≤ l → ∀ F : Fin l → (X → ℝ) → ℝ, (∀ j, HasExpGrowth (F j)) →
      (∀ᶠ s in nhds s₀, HasGibbsDensity (fun φ => W φ + s * G φ) ∧
        HasJointMoments (gibbsLaw fun φ => W φ + s * G φ) F) ∧
      HasJointMoments (gibbsLaw fun φ => W φ + s₀ * G φ) (Fin.cons G F : Fin (l + 1) → (X → ℝ) → ℝ) ∧
      HasDerivAt (fun s => jointCumulant (gibbsLaw fun φ => W φ + s * G φ) F)
        (-jointCumulant (gibbsLaw fun φ => W φ + s₀ * G φ) (Fin.cons G F : Fin (l + 1) → (X → ℝ) → ℝ)) s₀

/-- **Background** (paper, lines 1421–1424): derivatives of the image `H'` of a potential under one step (e.Rmap). The image is smooth,
`∂_y H'(φ') = φ'(y) - E[(Tφ)(y) | φ']`, and for `n ≥ 2` the derivative of order `n` is `δ_{n2} I` minus the joint cumulant of
`(Tφ)(y_1), …, (Tφ)(y_n)`. The step is in its domain (`StepDomain`, so that `rgStep` is the paper's `H'`) and the moments
exist. -/
def StepImage.Derivatives.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b] (N' : ℕ) [NeZero N'] (V : TorusField (b * N') → ℝ) (c : ℝ), 0 < c →
    HasBoundedHigherDerivs V → (∀ φ', HessianGE c (conditionalPotential b V φ')) →
      StepDomain b N' V ∧ ContDiff ℝ ∞ (rgStep b N' V) ∧
      (∀ φ' y, sitePartial y (rgStep b N' V) φ' =
        φ' y - ∫ φ, (blockAvg b N' *ᵥ φ) y ∂conditionalLaw b V φ') ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (φ' : TorusField N') (ys : Fin n → TorusSite N'),
        HasJointMoments (conditionalLaw b V φ') (fun i φ => (blockAvg b N' *ᵥ φ) (ys i)) ∧
        derivEntry n (rgStep b N' V) φ' ys =
          (if n = 2 ∧ ∀ i j, ys i = ys j then 1 else 0) -
            jointCumulant (conditionalLaw b V φ') fun i φ => (blockAvg b N' *ᵥ φ) (ys i)

/-- The tilted potential `W_ψ(φ) = W(φ) - ⟨φ, Aψ⟩`. -/
noncomputable def tiltedPotential {X Y : Type*} [Fintype X] [Fintype Y] (W : (X → ℝ) → ℝ) (A : X → Y → ℝ) (ψ : Y → ℝ)
    (φ : X → ℝ) : ℝ :=
  W φ - ∑ x, ∑ y, φ x * A x y * ψ y

/-- **Background, the gradient formula for a linear tilt** (Helffer–Sjöstrand at one site, paper line 3863; and line 1283). For a
potential `W` in the class `HasPolyHigherDerivs` with `W'' ≥ c > 0`, a matrix `A` (rows in `X`, columns in `Y`) and the tilted
potentials `W_ψ = tiltedPotential W A ψ`, `ψ : Y → ℝ`, let `J ψ = ℋ_{W_ψ}⁻¹A` (`IsTransferMatrix`, which exists and is unique by
`TransferMatrix.ExistsUnique.Stmt`). Then `ψ ↦ E_ψ[F]` is `C¹` and `∂_{ψ(y)} E_ψ[F] = E_ψ[∑_x J ψ (x, y) ∂_xF]`. With
`W = ∑_x ((32 + λ/2)φ(x)² + gφ(x)⁴/4)`, `A = 64 I` and `ψ = φ₀` this is the formula `∂_0 E[F | φ_0] = E[𝒥_{-1}^* ∂F | φ_0]` of line
3863, whose potential has an unbounded Hessian and is outside `ConditionalExpectation.Gradient.Stmt`. -/
def GibbsLaw.TiltGradient.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (W : (X → ℝ) → ℝ) (A : X → Y → ℝ) (c : ℝ),
    0 < c → HasPolyHigherDerivs W → HessianGE c W →
    ∀ J : (Y → ℝ) → (X → ℝ) → X → Y → ℝ, (∀ ψ, IsTransferMatrix (tiltedPotential W A ψ) A (J ψ)) →
      ∀ F : (X → ℝ) → ℝ, HasExpGradient F →
        (∀ ψ, HasGibbsDensity (tiltedPotential W A ψ)) ∧
        (∀ ψ, Integrable F (gibbsLaw (tiltedPotential W A ψ))) ∧
        ContDiff ℝ 1 (fun ψ => ∫ φ, F φ ∂gibbsLaw (tiltedPotential W A ψ)) ∧
        ∀ (ψ : Y → ℝ) (y : Y), Integrable (fun φ => ∑ x, J ψ φ x y * sitePartial x F φ) (gibbsLaw (tiltedPotential W A ψ)) ∧
          sitePartial y (fun ψ' => ∫ φ, F φ ∂gibbsLaw (tiltedPotential W A ψ')) ψ =
            ∫ φ, ∑ x, J ψ φ x y * sitePartial x F φ ∂gibbsLaw (tiltedPotential W A ψ)

end Phi44
