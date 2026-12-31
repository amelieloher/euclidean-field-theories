module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Defs.S9.Chain

/-!
# The energies of the paper: spins, and observations given a coarser observation

Background for the dynamics (paper `paper/phi44eps.tex`, lines 189–210, 5673, 6032–6040, 6126–6144, 6503, 7568–7577, 8100–8107). The statements of `FndB/Diffusion.lean` are for an abstract energy `U` with the
property `IsGibbsEnergy U`. The three diffusions of the paper are of this kind:
* `SpinEnergy.Stmt`: the law of a finite system with `g < ∞`, and the Langevin dynamics is its diffusion with `B = 1`;
* `ObservationEnergy.Stmt`: the law of the observation `h_r` in a chain with the base `(R,h)`, for `0 < g ≤ ∞`.
`TorusPartitionFunction.Stmt` contains the facts on `Z_R` of lines 199–210 for a torus: `∂ log Z_R = m_R`, `∂² log Z_R = G_R` and the heat equation e.heatflow.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix ContDiff

namespace Phi44Eps

section Spins

variable {X : Type*} [Fintype X]

/-- For `g < ∞`: the energy of the finite system `ferroLaw g b J h`, normalised so that `e^{-U}` is the density of the law. (`b` is not read by the laws with `g < ∞`.) -/
def spinEnergy (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h φ : X → ℝ) : ℝ :=
  g.toReal / 4 * ∑ x, φ x ^ 4 - ferroExponent J h φ + Real.log (ferroPartition g b J h).toReal

end Spins

/-- **The energy of the spins** (background; lines 5673, 5867). For `0 < g < ∞` and a symmetric matrix `J` the law of the finite system has the density `e^{-U}` with an energy `U` as in `IsGibbsEnergy`, with
`∂U(φ) = g φ³ - Jφ - h` and `∂²U(φ) = 3g φ² - J`. The Langevin equation with the interaction `A`, the mass `m` and the coupling `g` is the diffusion of this energy with `B = 1`, `J = -(A + m)` and `h = 0`. -/
def SpinEnergy.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g → g < ⊤ → J.IsSymm →
    IsGibbsEnergy (spinEnergy g b J h) ∧ ferroLaw g b J h = gibbsMeasure (spinEnergy g b J h) ∧
    (∀ φ x, spinGradient (spinEnergy g b J h) φ x = g.toReal * φ x ^ 3 - (J *ᵥ φ) x - h x) ∧
    (∀ φ, spinHessian (spinEnergy g b J h) φ = Matrix.diagonal (fun x => 3 * g.toReal * φ x ^ 2) - J) ∧
    ∀ (A : Matrix X X ℝ) (m : ℝ), h = 0 → J = -(A + Matrix.diagonal fun _ => m) → ∀ (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ), (∀ x, w x 0 = 0) →
      (IsLangevinPath A m g.toReal w u ↔ IsDiffusionPath 1 (spinEnergy g b J h) w u)

/-- **The partition function on a torus** (unnumbered facts, lines 199–210). Paper: "In finite volume its partition function (e.ZR) satisfies `∂ log Z_R = m_R` and `∂² log Z_R = G_R`, where `∂` is the gradient in `h`.
… the function `Z_R` solves a heat equation: `R ∂_R Z_R = (α d_R/2) tr(K_R ∂² Z_R)`."

Form. For every `0 < g ≤ ∞` and every mass. The third clause gives the same equation for the unnormalised means `f_R Z_R` of a function `F` of the spins (line 5877: "The functions `Z_ℓ` and `f_ℓ Z_ℓ` of the source solve the
heat equation"), for measurable `F` that grow at most exponentially. -/
def TorusPartitionFunction.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 0 < R →
    ContDiff ℝ ∞ (torusLogZ N ε g lam R) ∧
    (∀ h, 0 < torusZ N ε g lam R h ∧ IsProbabilityMeasure (torusCutLaw N ε g lam R h) ∧ spinGradient (torusLogZ N ε g lam R) h = fieldMean (torusCutLaw N ε g lam R h) ∧
      spinHessian (torusLogZ N ε g lam R) h = Matrix.of (fieldCov (torusCutLaw N ε g lam R h))) ∧
    ∀ F : TorusField N → ℝ, Measurable F → (∃ C : ℝ, ∀ φ, |F φ| ≤ C * Real.exp (C * ‖φ‖)) →
      let W : ℝ → TorusField N → ℝ := fun r k => torusZ N ε g lam r k * ∫ φ, F φ ∂torusCutLaw N ε g lam r k
      (∀ h, Integrable F (torusCutLaw N ε g lam R h)) ∧ ContDiff ℝ ∞ (W R) ∧
      ∀ h, HasDerivAt (fun r => W r h) (R⁻¹ * (alphaExp ε * cutMass ε R / 2) * ∑ x, ∑ y, torusSmoothingKernel N R (x - y) * spinHessian (W R) h x y) R

/-- The normalised energy of the observation `h_r` in the chain with the base `(R,h)` on a torus: minus the logarithm of the density `Z_r(k)/Z_R(h) · N(h, D_{r,R})(k)` of Lemma 9.7(i) (e.obs.law, line 6030; line 7570;
e.upper.density, line 8102). -/
def observationEnergy (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (R : ℝ≥0∞) (h k : TorusField N) : ℝ :=
  -Real.log (torusZ N ε g lam r k / torusZTop N ε g lam R h * gaussianDensity (torusWindowMatrix N ε r R) h k)

/-- **The energy of an observation** (background; lines 6032–6040, 6135–6146, 6503–6505, 7568–7577, 8100–8107). For a base `(R,h)` and `0 < r < R` the law of `h_r` is `e^{-U}` with an energy `U` as in `IsGibbsEnergy`, and
`∂U(k) = D_{r,R}⁻¹ (k - h) - m_r(k)`, `∂²U(k) = D_{r,R}⁻¹ - G_r(k)`.
So the diffusion with this energy and the mobility `Bᵀ B = D_{r,R}` is e.upper.diffusion (and e.exist.diffusion for `h = 0`); with `Bᵀ B = θ D_{s₀,R} = θ² Σ_R` and `r = s₀` it is e.obs.sde. The entries of `D_{r,R} ∂²U` off the
diagonal are at most zero, which is the hypothesis of `DiffusionPreservesOrder.Stmt`. -/
def ObservationEnergy.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) (r : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h → 0 < r → ENNReal.ofReal r < R →
    (torusWindowMatrix N ε r R).PosDef ∧ (∀ x y, 0 ≤ torusWindowMatrix N ε r R x y) ∧
    IsGibbsEnergy (observationEnergy N ε g lam r R h) ∧ ContDiff ℝ ∞ (observationEnergy N ε g lam r R h) ∧
    torusObsLaw N ε g lam r R h = gibbsMeasure (observationEnergy N ε g lam r R h) ∧
    ∀ k, spinGradient (observationEnergy N ε g lam r R h) k = (torusWindowMatrix N ε r R)⁻¹ *ᵥ (k - h) - fieldMean (torusCutLaw N ε g lam r k) ∧
      spinHessian (observationEnergy N ε g lam r R h) k = (torusWindowMatrix N ε r R)⁻¹ - Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) ∧
      ∀ x y, x ≠ y → (torusWindowMatrix N ε r R * spinHessian (observationEnergy N ε g lam r R h) k) x y ≤ 0

/-- **The law of an observation has a density** (background; needed to use "for almost every `h_{-1}`" at line 9257). It follows from `ObservationEnergy.Stmt`. -/
def ObservationLawDensity.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 0 < r → torusObsLaw N ε g lam r ⊤ 0 ≪ (volume : Measure (TorusField N))

end Phi44Eps
