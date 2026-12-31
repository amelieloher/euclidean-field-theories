module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Defs.S7.FirstEnergy

/-!
# One link: the matrices `𝒥_j`, `E_j`, `𝒥_{-1}` and the one-step transfers (paper, Section 12.1, lines 3858–3884)

One step goes from a level of side `b N'` (the level `j`) to the next level, of side `N'` (the level `j + 1`), as in
`Phi44.Defs.S7b.ConditionalLaw`.

* `IsLink b H J`: line 3858, "let `𝒥_j` be the matrix `𝒥_V` of (e.gradient) for `V = H_j` and `φ' = φ_{j+1}`. It is a
  function of `φ_j` and `φ_{j+1}`." `J φ' φ` is `𝒥_j` at `φ_j = φ`, `φ_{j+1} = φ'`; for every `φ'` it is the smooth
  transfer matrix of the conditional law (`IsTransfer`), which is unique (`TransferMatrix.ExistsUnique.Stmt`). The statements
  take the family `J` with this hypothesis as a parameter.
* `linkError J Jref = E_j = 𝒥_j - J_j` (line 3874), with `Jref = J_j = refJ b j N' ν_j t_j` the Gaussian link.
* `spinPotential L λ g φ₀`: line 3863, "Given `φ_0` the spins are independent, and `φ(x)` has the energy
  `(32 + λ/2)φ(x)² + gφ(x)⁴/4 - 64φ(x)φ_0(x)`"; `spinConditionalLaw` is the law of the spins given `φ_0 = φ₀`.
* `IsSpinLink L λ g J`: `𝒥_{-1}`. Line 3791: "`∂_0 E[F | φ_0] = E[𝒥_{-1}^* ∂F | φ_0]` with a diagonal matrix `𝒥_{-1}`, where
  `𝒥_{-1}(x,x)` is `64` times the inverse of the operator `∂_x^*∂_x + 64 + λ + 3gφ(x)²` applied to the constant `1`." With the
  potential `W = spinPotential`, `W'' = diag(64 + λ + 3gφ(x)²)` and `∂_0 E[F|φ_0] = 64 cov(F, φ | φ_0)`, so `𝒥_{-1} = ℋ_W⁻¹(64 I)`,
  i.e. `IsTransferMatrix W (64 • 1) J`; it is diagonal because `W` is a sum of one-site terms. Existence and uniqueness of
  `𝒥_{-1}` for `64 + λ > 0` (`SpinLink.ExistsUnique.Stmt`) follow from `TransferMatrix.ExistsUnique.Stmt`, which is
  stated for the class `HasPolyHigherDerivs` (it contains the quartic potential) and a Hessian at least a positive constant
  (here `64 + λ`; this, not the growth of the derivatives, is what fails for very negative `λ`).
* `condExpStep b H F φ' = E[F(φ_j) | φ_{j+1} = φ']` and `linkStep b H J M φ' = E[𝒥_j^* M(φ_j) | φ_{j+1} = φ']` for an array
  `M(x, u)` with rows `x` in a finite set and columns `u` at level `j` (line 4012: "`𝒥_{i,m}^*` acts on the index `u`"), and the
  same for the spins given `φ_0` (`spinCondExp`, `spinLinkStep`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

section OneStep

variable (b : ℕ) [NeZero b] {N' : ℕ} [NeZero N']

/-- `J` is the link `𝒥_j` of the energy `H = H_j` at the level of side `b N'` (paper, line 3858): for every coarse field `φ'`,
`J φ'` is the smooth transfer matrix `ℋ_V⁻¹T*` of the law of `φ_j` given `φ_{j+1} = φ'` (`IsTransfer`, e.gradient, line 1283). -/
def IsLink (H : TorusField (b * N') → ℝ)
    (J : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ) : Prop :=
  ∀ φ' : TorusField N', IsTransfer b H φ' (J φ')

/-- `E_j = 𝒥_j - J_j` (paper, line 3874): the difference of the link and the Gaussian link `Jref = J_j`. -/
def linkError (J : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (Jref : Matrix (TorusSite (b * N')) (TorusSite N') ℝ) (φ' : TorusField N') (φ : TorusField (b * N')) :
    Matrix (TorusSite (b * N')) (TorusSite N') ℝ :=
  J φ' φ - Jref

/-- The conditional expectation `E[F(φ_j) | φ_{j+1} = φ']` of a complex function of the field at the level of side `b N'`, in
the law given `φ'` of the energy `H = H_j` (paper, line 1235; a Bochner integral, applied to functions that are integrable). -/
noncomputable def condExpStep (H : TorusField (b * N') → ℝ) (F : TorusField (b * N') → ℂ) (φ' : TorusField N') : ℂ :=
  ∫ φ, F φ ∂conditionalLaw b H φ'

/-- One link applied to an array (paper, lines 4012, 3996): `E[𝒥_j^* M(φ_j) | φ_{j+1} = φ'](x, y) = E[∑_u 𝒥_j(u, y) M(x, u)]`
in the law given `φ'`, for an array `M` with rows `x ∈ κ` and columns `u` at the level of side `b N'`. -/
noncomputable def linkStep {κ : Type*} (H : TorusField (b * N') → ℝ)
    (J : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
    (M : TorusField (b * N') → κ → TorusSite (b * N') → ℂ) (φ' : TorusField N') (x : κ) (y : TorusSite N') : ℂ :=
  ∫ φ, ∑ u, (J φ' φ u y : ℂ) * M φ x u ∂conditionalLaw b H φ'

end OneStep

section Spins

variable (L : ℕ) [NeZero L]

/-- The potential of the law of the spins given `φ_0 = φ₀` (paper, line 3863):
`∑_x ((32 + λ/2)φ(x)² + gφ(x)⁴/4 - 64 φ(x) φ₀(x))`. Check against the joint law: with `φ_0 = Bφ + ξ`, `ξ` of covariance
`B/64`, the joint density is `exp(-gibbsEnergy(φ) - 32⟨φ₀ - Bφ, B⁻¹(φ₀ - Bφ)⟩)`, and since `32⟨φ, Bφ⟩ = ∑_x 32 φ(x)² - ½|∇φ|²`
its exponent is `-spinPotential φ₀ φ` up to a function of `φ₀` alone. -/
noncomputable def spinPotential (mass g : ℝ) (φ₀ φ : TorusField L) : ℝ :=
  ∑ x, ((32 + mass / 2) * φ x ^ 2 + g / 4 * φ x ^ 4 - 64 * φ x * φ₀ x)

/-- The law of the spins given the first observation `φ_0 = φ₀` (paper, lines 2488 and 3863). -/
noncomputable def spinConditionalLaw (mass g : ℝ) (φ₀ : TorusField L) : Measure (TorusField L) :=
  gibbsLaw (spinPotential L mass g φ₀)

/-- `J` is the link `𝒥_{-1}` from the spins to `φ_0` (paper, line 3863): for every `φ₀`, `J φ₀` is the smooth matrix
`ℋ_W⁻¹(64 I)` of the law of the spins given `φ_0 = φ₀` (`W = spinPotential`), so that `∂_0 E[F | φ_0] = E[𝒥_{-1}^* ∂F | φ_0]`. -/
def IsSpinLink (mass g : ℝ) (J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ) : Prop :=
  ∀ φ₀ : TorusField L, IsTransferMatrix (spinPotential L mass g φ₀) ((64 : ℝ) • (1 : Matrix (TorusSite L) (TorusSite L) ℝ))
    (J φ₀)

/-- The conditional expectation `E[F(φ) | φ_0 = φ₀]` of a function of the spins. -/
noncomputable def spinCondExp (mass g : ℝ) (F : TorusField L → ℂ) (φ₀ : TorusField L) : ℂ :=
  ∫ φ, F φ ∂spinConditionalLaw L mass g φ₀

/-- The link `𝒥_{-1}` applied to an array of the spins: `E[𝒥_{-1}^* M(φ) | φ_0 = φ₀](x, u) = E[∑_v 𝒥_{-1}(v, u) M(x, v)]`. -/
noncomputable def spinLinkStep {κ : Type*} (mass g : ℝ)
    (J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ)
    (M : TorusField L → κ → TorusSite L → ℂ) (φ₀ : TorusField L) (x : κ) (u : TorusSite L) : ℂ :=
  ∫ φ, ∑ v, (J φ₀ φ v u : ℂ) * M φ x v ∂spinConditionalLaw L mass g φ₀

end Spins

end Phi44
