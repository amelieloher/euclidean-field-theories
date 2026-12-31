module

public import Phi44.Defs.S8b.Flow
public import Phi44.Defs.S8a.Growth

/-!
# Chains of observations, the norm `‖·‖_⋆` and Wick products (paper, Section 11.1, lines 3430–3454)

Levels of the torus of depth `M` and side `L = Q b^M` (`Stop.lean`): the level `i ≤ M` has side
`levelSide Q b M i = Q b^{M-i}`. A step from `i` to `i + 1` (`i < M`) acts on the fields of side
`b * levelSide Q b M (i + 1)` (the type of `rgStep` and `conditionalLaw`), which equals `levelSide Q b M i`; `toStep`
moves functions of the fields along this equality (`transportEnergy`, the identity on residues).

* `IsChain b Q M k n H` (line 3437): the energies `H_i`, `k ≤ i ≤ n ≤ M`, of a *chain* on the levels `k ≤ i ≤ n`: the law
  of `φ_k` has the density `e^{-H_k}` (normalisable), and `φ_{i+1} = Tφ_i + ξ_{i+1}` with an independent standard Gaussian
  noise, so that `H_{i+1}` is given by `e.Rmap` up to an additive constant. The marginal law of `φ_i` is `gibbsLaw (H i)`
  (density `∝ e^{-H_i}`), the law of `φ_i` given `φ_{i+1} = φ'` is `conditionalLaw b (toStep … (H i)) φ'`; these are the
  only parts of a chain that Lemma 11.1 uses (marginal means `𝖣_iF` and conditional means `𝒫_V F`).
* `condExp b V F φ' = 𝒫_V F(φ') = E_V[F | φ']` (line 3475), a Bochner integral against `conditionalLaw b V φ'`: the
  paper's only where `HasGibbsDensity (conditionalPotential b V φ')` (equivalently, for all `φ'`, `StepDomain b N' V`) and `F`
  is integrable under the law; the statements that read it assert both.
* `IsStarBound F 𝖿` (line 3453): `F` is `C¹`, `𝖿 ≥ 0` and `|∂_xF(φ)| ≤ ∑_z 𝖿(x,z) e^{4|φ(z)|}` for all `x`, `φ`. The paper's
  `‖F‖_⋆` is the least `∑_{x,z} 𝖿(x,z)` over such `𝖿`; every bound `X ≤ C‖F‖_⋆` is stated as `X ≤ C ∑ 𝖿` for every such
  `𝖿`, which is equivalent, and `‖F‖_⋆ < ∞` means that some `𝖿` exists.
* `wickProduct Cv xs φ = (φ(x_1)⋯φ(x_d))^⋄` (line 3435), with respect to the covariance `Cv`, by the recursion
  `:φ(x_1)⋯φ(x_d): = φ(x_1) :φ(x_2)⋯φ(x_d): - ∑_{j≥2} Cv(x_1,x_j) :∏_{k≠1,j} φ(x_k):` (for a symmetric `Cv`, equivalent
  to the generating function `exp(⟨f, φ⟩ - ⟨f, Cv f⟩/2)` of line 3712; for a non-symmetric `Cv` the recursion uses
  `Cv(x_1, x_j)`, not the symmetrisation). Checks: `wickProduct_two`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

/-! ### Levels -/

/-- A function of the fields at level `i`, as a function of the fields of side `b * levelSide Q b M (i + 1)` (the type of
one step), for `i < M`: `transportEnergy` along `levelSide_succ`, as in `stepEnergy`. -/
def toStep {Q b M i : ℕ} (h : i < M) (F : TorusField (levelSide Q b M i) → ℝ) :
    TorusField (b * levelSide Q b M (i + 1)) → ℝ :=
  transportEnergy (levelSide_succ Q b M i h) F

/-! ### Chains -/

/-- The energies `H_i` (`k ≤ i ≤ n`) of a chain on the levels `k ≤ i ≤ n` of the torus of depth `M` and side `Q b^M`
(paper, line 3437): `e^{-H_i}` has a finite positive normaliser (`HasGibbsDensity`: it is the density of `φ_i`), and for
`k ≤ i < n` the energy `H_{i+1}` is the step `e.Rmap` of `H_i`, up to an additive constant, with `H_i` in the domain of the
step (`StepDomain`: every slice of `e.Rmap` is integrable, so that `rgStep` and the conditional laws `conditionalLaw b H_i φ'`
are the paper's objects. The domain condition is automatic: each slice is at most `e^{-H_i}`. -/
structure IsChain (b : ℕ) [NeZero b] (Q M k n : ℕ) [NeZero Q]
    (H : (i : ℕ) → TorusField (levelSide Q b M i) → ℝ) : Prop where
  le : k ≤ n
  le_depth : n ≤ M
  hasGibbsDensity : ∀ i, k ≤ i → i ≤ n → HasGibbsDensity (H i)
  stepDomain : ∀ i (_ : k ≤ i) (hi : i < n),
    StepDomain b (levelSide Q b M (i + 1)) (toStep (hi.trans_le le_depth) (H i))
  step : ∀ i (_ : k ≤ i) (hi : i < n), ∃ c : ℝ, ∀ φ',
    H (i + 1) φ' = rgStep b (levelSide Q b M (i + 1)) (toStep (hi.trans_le le_depth) (H i)) φ' + c

/-- `𝒫_V F(φ') = E_V[F | φ']`, the mean of `F` under the conditional law with the energy `V`, given the next level `φ'`
(paper, line 3475). -/
def condExp (b : ℕ) [NeZero b] {N' : ℕ} [NeZero N'] (V F : TorusField (b * N') → ℝ) (φ' : TorusField N') : ℝ :=
  ∫ φ, F φ ∂conditionalLaw b V φ'

/-! ### The norm `‖·‖_⋆` -/

/-- `𝖿` is admissible in the definition of `‖F‖_⋆` (paper, line 3453): `F` is `C¹`, `𝖿 ≥ 0`, and
`|∂_xF(φ)| ≤ ∑_z 𝖿(x,z) e^{4|φ(z)|}` for all sites `x` and fields `φ`. Then `‖F‖_⋆` is the least `∑_{x,z} 𝖿(x,z)`. -/
def IsStarBound {X : Type*} [Fintype X] [DecidableEq X] (F : (X → ℝ) → ℝ) (f : X → X → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ (∀ x z, 0 ≤ f x z) ∧
    ∀ (x : X) (φ : X → ℝ), |sitePartial x F φ| ≤ ∑ z, f x z * Real.exp (4 * |φ z|)

/-- The sum `∑_{x,z} 𝖿(x,z)`. -/
def starSum {X : Type*} [Fintype X] (f : X → X → ℝ) : ℝ := ∑ x, ∑ z, f x z

/-! ### Wick products -/

/-- The Wick product `(φ(x_1)⋯φ(x_d))^⋄` with respect to the covariance `Cv` (paper, line 3435), by the recursion
`:φ(x_1)⋯φ(x_d): = φ(x_1):φ(x_2)⋯φ(x_d): - ∑_{j ≥ 2} Cv(x_1, x_j) :∏_{k ∉ {1, j}} φ(x_k):`. -/
def wickProduct {X : Type*} (Cv : X → X → ℝ) : (d : ℕ) → (Fin d → X) → (X → ℝ) → ℝ
  | 0, _, _ => 1
  | 1, xs, φ => φ (xs 0)
  | d + 2, xs, φ => φ (xs 0) * wickProduct Cv (d + 1) (Fin.tail xs) φ -
      ∑ j : Fin (d + 1), Cv (xs 0) (Fin.tail xs j) * wickProduct Cv d (Fin.removeNth j (Fin.tail xs)) φ

/-- Check: `(φ(x)φ(y))^⋄ = φ(x)φ(y) - Cv(x, y)`. -/
theorem wickProduct_two {X : Type*} (Cv : X → X → ℝ) (xs : Fin 2 → X) (φ : X → ℝ) :
    wickProduct Cv 2 xs φ = φ (xs 0) * φ (xs 1) - Cv (xs 0) (xs 1) := by
  simp [wickProduct, Fin.tail]

/-- The fourth cumulant `cum₄(U) = E[U⁴] - 3E[U²]²` of a centred variable (paper, line 3582). -/
def cum4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → ℝ) : ℝ :=
  (∫ ω, U ω ^ 4 ∂μ) - 3 * (∫ ω, U ω ^ 2 ∂μ) ^ 2

end Phi44
