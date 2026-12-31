module

public import Phi44.Defs.S7.Capacity
public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.Analysis.Convex.Combination

/-!
# Mixtures and conditional laws (paper, Section 7.5, lines 1226–1241)

One step goes from the level `m` (side `b N'`) to the level `m + 1` (side `N'`), so that `m < M` is built into the types.

* `IsStepAdmissible K b m N ε H`: `H` is admissible of size `ε` "with `t ≤ b⁻²θ` in (i)" (line 1228).
* `IsMixture K b m N ε₀ V`: `V` is, up to an additive constant, a mixture of energies of sizes at most `ε₀` (lines 1228–1233).
* `conditionalPotential b V φ'` is `φ ↦ V(φ) + ½|Tφ - φ'|²` and `conditionalLaw b V φ'` the law with density
  proportional to its negative exponential (lines 1233–1237). So `𝔼_V[F | φ'] = ∫ φ, F φ ∂conditionalLaw b V φ'`; `cov_V` is
  Mathlib's `ProbabilityTheory.covariance` and `cum_V` is `jointCumulant` of this law.
* `ℋ_V` is `hsOperator (conditionalPotential b V φ')`, as `V'' + T*T` is the Hessian of that potential; `ℋ_V⁻¹F` is given by
  `IsHSInverse`, and `𝒥_V = ℋ_V⁻¹T*` (line 1283) by `IsTransfer`.
* `contract A F y`: the contraction `∑_x F(x_1, …, x_k) ∏_i A_i(x_i, y_i)` of every index with a matrix (lines 1193, 1324).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- `H` is admissible of size `ε` at level `m` (side `N`) "with `t ≤ b⁻²θ` in (i)" (paper, lines 1228 and 1402): clause (i) holds
for some `ν` and some `t ≤ b⁻²θ`. -/
def IsStepAdmissible (K : AdmConstants) (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ε : ℝ) (H : TorusField N → ℝ) :
    Prop :=
  IsAdmissible K b m N ε H ∧ ∃ ν t, t ≤ K.θ / (b : ℝ) ^ 2 ∧ AdmBase K b m N ε H ν t

/-- The three forms of functions of which a mixture is a convex combination (paper, line 1230):
`φ ↦ H_α(φ + z) - ⟨f, φ⟩`, `φ ↦ ½⟨φ, H_α''(z)φ⟩` and `φ ↦ ½⟨φ, C_m⁻¹(ν, t)φ⟩`, with `H_α` admissible of some size at most
`ε₀` and `t ≤ b⁻²θ` in (i), fields `z`, `f`, `ν ∈ [1/2, 2]` and `t ∈ (0, b⁻²θ]`. -/
inductive IsMixtureComponent (K : AdmConstants) (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ε₀ : ℝ) :
    (TorusField N → ℝ) → Prop
  | shifted (H : TorusField N → ℝ) (ε : ℝ) (z f : TorusField N) : ε ≤ ε₀ → IsStepAdmissible K b m N ε H →
      IsMixtureComponent K b m N ε₀ fun φ => H (φ + z) - f ⬝ᵥ φ
  | quadratic (H : TorusField N → ℝ) (ε : ℝ) (z : TorusField N) : ε ≤ ε₀ → IsStepAdmissible K b m N ε H →
      IsMixtureComponent K b m N ε₀ fun φ => 1 / 2 * (φ ⬝ᵥ (hessian H z *ᵥ φ))
  | reference (ν t : ℝ) : ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc 0 (K.θ / (b : ℝ) ^ 2) →
      IsMixtureComponent K b m N ε₀ fun φ => 1 / 2 * (φ ⬝ᵥ ((refCov b m N ν t)⁻¹ *ᵥ φ))

/-- `V` is a mixture of energies of size at most `ε₀` at level `m` (side `N`), up to an additive constant (paper, lines
1228–1233). The paper calls "size of the mixture" the largest of the sizes of its energies, and the statements only bound it.
The constant is allowed because the paper uses mixtures up to constants (lines 1414, 1886); the law does not see it. -/
def IsMixture (K : AdmConstants) (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ε₀ : ℝ) (V : TorusField N → ℝ) : Prop :=
  ∃ a : ℝ, (fun φ => V φ + a) ∈ convexHull ℝ {G | IsMixtureComponent K b m N ε₀ G}

variable (b : ℕ) [NeZero b] {N' : ℕ} [NeZero N']

/-- The potential `φ ↦ V(φ) + ½|Tφ - φ'|²` of the law given `φ'` (paper, line 1235). -/
noncomputable def conditionalPotential (V : TorusField (b * N') → ℝ) (φ' : TorusField N') (φ : TorusField (b * N')) :
    ℝ :=
  V φ + 1 / 2 * ∑ y, ((blockAvg b N' *ᵥ φ) y - φ' y) ^ 2

/-- The law given `φ'`: the probability measure with density proportional to `exp(-V(φ) - ½|Tφ - φ'|²)` (paper, line 1235). If `V`
is the energy `H_m`, it is the law of `φ_m` given `φ_{m+1} = φ'`. A literal formula (`gibbsLaw`): it is the paper's law only where
`HasGibbsDensity (conditionalPotential b V φ')` holds, which every statement that reads it asserts; for all `φ'` at once this
is `StepDomain b N' V` (`stepDomain_iff_hasGibbsDensity`). For a mixture of size at most `ε₀(b)` it follows from the smallness of
(S1) (line 1236) by `MixtureCoercivity.Stmt` and `GibbsLaw.ExpMoments.Stmt`. -/
noncomputable def conditionalLaw (V : TorusField (b * N') → ℝ) (φ' : TorusField N') : Measure (TorusField (b * N')) :=
  gibbsLaw (conditionalPotential b V φ')

/-- `J = 𝒥_V = ℋ_V⁻¹T*` at the coarse field `φ'` (paper, line 1283), the matrix in the gradient of a conditional expectation. It is a
function of the fine field `φ` (and, through the law, of `φ'`). It exists and is unique for every mixture of small size:
`TransferMatrix.ExistsUnique.Stmt`, whose hypotheses `MixtureCoercivity.Stmt` gives (with `HasBoundedHigherDerivs.hasPolyHigherDerivs`). -/
def IsTransfer (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
    (J : TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ) : Prop :=
  IsTransferMatrix (conditionalPotential b V φ') (blockAvg b N')ᵀ J

/-- The contraction `∑_{x_1, …, x_k} F(x_1, …, x_k) ∏_i A_i(x_i, y_i)` of every index of a tensor with a matrix. With every
`A_i` the matrix with the columns `v_y` it is `F[v_{y_1}, …, v_{y_k}]` (paper, line 1201). -/
def contract {k N N' : ℕ} [NeZero N] (A : Fin k → Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : (Fin k → TorusSite N) → ℝ) (y : Fin k → TorusSite N') : ℝ :=
  ∑ x : Fin k → TorusSite N, F x * ∏ i, A i (x i) (y i)

/-- The step kernel of `S7` is the unnormalised density of the conditional law. -/
theorem stepKernel_eq_exp_neg_conditionalPotential (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
    (φ : TorusField (b * N')) : stepKernel b N' V φ' φ = Real.exp (-conditionalPotential b V φ' φ) := by
  simp only [stepKernel, conditionalPotential, neg_add']

/-- `StepDomain b N' V` (`S7`, the integrability of the step) says exactly that the conditional law is the paper's law at every
coarse field. -/
theorem stepDomain_iff_hasGibbsDensity (V : TorusField (b * N') → ℝ) :
    StepDomain b N' V ↔ ∀ φ' : TorusField N', HasGibbsDensity (conditionalPotential b V φ') := by
  have h (φ' : TorusField N') : stepKernel b N' V φ' = fun φ => Real.exp (-conditionalPotential b V φ' φ) :=
    funext (stepKernel_eq_exp_neg_conditionalPotential b V φ')
  simp only [StepDomain, hasGibbsDensity_iff_integrable, h]

/-- Check: on its domain `StepDomain b N' H`, the integrand of `rgStep` (the step `e.Rmap`) is the unnormalised
density of the conditional law, so that `e^{-H'(φ')}` is its partition function. -/
theorem rgStep_eq (H : TorusField (b * N') → ℝ) (_h : StepDomain b N' H) (φ' : TorusField N') :
    rgStep b N' H φ' = -Real.log (∫ φ, Real.exp (-conditionalPotential b H φ' φ)) := by
  simp only [rgStep, conditionalPotential, neg_add']

end Phi44
