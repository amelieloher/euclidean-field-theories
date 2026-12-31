module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite reversible diffusions: energy, response, resolvent and semigroup (paper, lines 5673, 5811–5841, 6126–6160)

Let `X` be finite, `μ` a finite measure on `ℝ^X` and `B` a matrix. The *mobility* of the diffusion is `Bᵀ B`, and its energy is
`F ↦ ∫ |B ∂F|² dμ`, where `∂` is the gradient in the spins. The operator `𝓛` of this form (closed on the smooth functions with
compact support) is the generator.
* Section 15: `μ` is the law `𝔼` of the spins of a torus, `B = 1`, `𝓛 = −∂*∂` (line 5673), the generator of the Langevin dynamics.
* Section 16: `μ` is the law `𝔼_{R,h}` of the observation `η`, and `B = θ Σ_R^{1/2}` (e.obs.form with `∇ = θ ∂_η`, line 6131).

Definitions, all literal, for every `μ` and `B`:
* `diffusionResponse B μ κ f = inf_F (∫ (f − F)² dμ + κ⁻¹ ∫ |B ∂F|² dμ)` over the smooth functions `F` with compact support. The form
  domain (line 5814) is their closure in the norm of the form, so this is the minimum in (e.vol.min), line 5820, and in (e.obs.var).
* `diffusionResolvent B μ κ = κ (κ − 𝓛)⁻¹` on `L²(μ)`: the map which sends `f` to the first component of the orthogonal projection
  of `(f, 0)` on the closed subspace `formGraph B μ κ`, the closure of the pairs `(F, κ^{-1/2} B ∂F)`. This is the minimiser of the
  quadratic functional above, that is, `F_* = κ (κ − 𝓛)⁻¹ f` of line 5831.
* `diffusionSemigroup B μ t f = e^{t𝓛} f = lim_k (κ (κ − 𝓛)⁻¹)^k f` with `κ = k/t`. That the limit exists and has the properties of
  the semigroup, and that it is the semigroup of the dynamics, are the background statements
  `Phi44Eps.DiffusionSemigroupProperties.Stmt` and `Phi44Eps.FiniteLangevinSemigroup.Stmt`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff Matrix ENNReal Topology

namespace Phi44Eps

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The gradient `∂F(φ)` in the spins: the vector of the partial derivatives (line 355). -/
def spinGradient (F : (X → ℝ) → ℝ) (φ : X → ℝ) : X → ℝ :=
  fun x => fderiv ℝ F φ (Pi.single x 1)

/-- The smooth functions of the spins with compact support (line 5673), the core of all forms below. -/
def SpinTestFunction (X : Type*) [Fintype X] :=
  {F : (X → ℝ) → ℝ // ContDiff ℝ ∞ F ∧ HasCompactSupport F}

instance : Zero (SpinTestFunction X) :=
  ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩⟩

/-- The energy `∫ |B ∂F|² dμ` of a function of the spins, with the mobility `Bᵀ B`. For `B = 1` it is `𝔼[|∂F|²]`. -/
def dirichletEnergy (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : ℝ :=
  ∫ φ, ∑ x, (B *ᵥ spinGradient F φ) x ^ 2 ∂μ

/-- The response `Γ_κ` of an observable `f` for the diffusion with the mobility `Bᵀ B` and the reversible law `μ`, as the minimum of
the energy (e.vol.min), line 5820: the infimum of `∫ (f − F)² dμ + κ⁻¹ ∫ |B ∂F|² dμ` over the smooth functions with compact support. For
`f = X_v`, `B = 1` it is `Γ_κ[v]`. The infimum is over a nonempty set that is bounded below by `0` for `κ > 0`. -/
def diffusionResponse (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (f : (X → ℝ) → ℝ) : ℝ :=
  ⨅ F : SpinTestFunction X, ((∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * dirichletEnergy B μ F.1)

variable (B : Matrix X X ℝ) (μ : Measure (X → ℝ))

/-- The Hilbert space `L²(μ) ⊕ L²(μ; ℝ^X)` that contains the graph of the gradient. -/
abbrev GraphSpace := WithLp 2 (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ X) 2 μ)

/-- The graph of `κ^{-1/2} B ∂` on the smooth functions with compact support. -/
def testGraph (κ : ℝ) : Set (GraphSpace μ) :=
  {p | ∃ F : SpinTestFunction X, (p.fst : (X → ℝ) → ℝ) =ᵐ[μ] F.1 ∧
    (p.snd : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ]
      fun φ => WithLp.toLp 2 ((√κ)⁻¹ • (B *ᵥ spinGradient F.1 φ))}

/-- The closed graph of `κ^{-1/2} B ∂`; its first components are the form domain (line 5814). -/
def formGraph (κ : ℝ) : Submodule ℝ (GraphSpace μ) :=
  (Submodule.span ℝ (testGraph B μ κ)).topologicalClosure

instance (κ : ℝ) : CompleteSpace (formGraph B μ κ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The normalised resolvent `κ (κ − 𝓛)⁻¹` on `L²(μ)` (line 5831): the first component of the orthogonal projection of `(f, 0)` on the
closed graph of `κ^{-1/2} B ∂`, that is, the minimiser of `‖f − F‖² + κ⁻¹ ‖B ∂F‖²` over the form domain. -/
def diffusionResolvent (κ : ℝ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((formGraph B μ κ).starProjection (WithLp.toLp 2 (f, 0))).fst

/-- The semigroup `e^{t𝓛}` on `L²(μ)`: `f` at `t = 0`, and for `t > 0` the limit of `(κ (κ − 𝓛)⁻¹)^k f` with `κ = k/t`. -/
def diffusionSemigroup (t : ℝ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  open Classical in
  if t = 0 then f else limUnder atTop fun k : ℕ => (diffusionResolvent B μ (k / t))^[k] f

/-- `f ∈ L²(μ)` lies in the form domain (line 5814) and `V` is its weak gradient: `(f, V)` is in the closed graph of the gradient. -/
def InFormDomain (f : Lp ℝ 2 μ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : Prop :=
  WithLp.toLp 2 (f, V) ∈ formGraph (1 : Matrix X X ℝ) μ 1

end Phi44Eps
