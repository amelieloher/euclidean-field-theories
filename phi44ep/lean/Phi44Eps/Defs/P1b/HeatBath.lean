module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Probability.CondVar
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The heat-bath dynamics of a finite system of spins (paper, appendix, lines 9338–9352)

"In the heat-bath dynamics every spin is replaced, at rate one, by a sample from its conditional law given the other spins." Generic
in the finite set `X` and in the law `μ` of the spins on `ℝ^X`; the paper uses it for the Ising laws (`g = ∞`) on tori.

* `heatBathForm μ F = 𝓗(F) = ∑ₓ 𝔼[Var(F | φ_{≠x})]` (e.heatbath.form, line 9346), with Mathlib's conditional variance.
* `heatBathResponse μ κ f = min_F (𝔼[(f − F)²] + κ⁻¹ 𝓗(F))` (e.heatbath.form); for `f = X_v` it is `Γ^H_κ[v]`. The functions `F` are
  the measurable functions in `L²(μ)`; under an Ising law every function of the spins agrees almost surely with such a function.
* `heatBathGenerator μ = ∑ₓ (𝔼[· | φ_{≠x}] − 1)` on `L²(μ)`, a bounded operator, and `heatBathSemigroup μ t = P_t = exp(t 𝓛)`
  (line 9344). The response is the minimum attained at the resolvent (line 9383): `Phi44Eps.HeatBathResolvent.Stmt`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Phi44Eps

variable {X : Type*} [Fintype X]

/-- The σ-algebra of the spins `φ_{≠x}` away from `x` (line 9344). -/
@[instance_reducible]
def othersSigma (x : X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun φ (y : {y // y ≠ x}) => φ y) inferInstance

omit [Fintype X] in
theorem othersSigma_le (x : X) : othersSigma x ≤ (MeasurableSpace.pi : MeasurableSpace (X → ℝ)) :=
  Measurable.comap_le (by fun_prop)

/-- The Dirichlet form `𝓗(F) = ∑ₓ 𝔼[Var(F | φ_{≠x})]` of the heat-bath dynamics (e.heatbath.form, line 9346). -/
def heatBathForm (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : ℝ :=
  ∑ x, ∫ φ, condVar (othersSigma x) F μ φ ∂μ

/-- The response `Γ^H_κ` of an observable `f` (e.heatbath.form, line 9346): the infimum of `𝔼[(f − F)²] + κ⁻¹ 𝓗(F)` over the functions `F`
of the spins. -/
def heatBathResponse (μ : Measure (X → ℝ)) (κ : ℝ) (f : (X → ℝ) → ℝ) : ℝ :=
  ⨅ F : {F : (X → ℝ) → ℝ // Measurable F ∧ MemLp F 2 μ},
    ((∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * heatBathForm μ F.1)

/-- The generator `F ↦ ∑ₓ (𝔼[F | φ_{≠x}] − F)` of the heat-bath dynamics on `L²(μ)`: every spin is replaced at rate one by a sample
from its conditional law given the other spins (line 9342). -/
def heatBathGenerator (μ : Measure (X → ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ x, ((lpMeas ℝ ℝ (othersSigma x) 2 μ).subtypeL ∘L condExpL2 ℝ ℝ (othersSigma_le x)
    - ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))

/-- The semigroup `P_t` of the heat-bath dynamics (line 9344). -/
def heatBathSemigroup (μ : Measure (X → ℝ)) (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  NormedSpace.exp (t • heatBathGenerator μ)

end Phi44Eps
