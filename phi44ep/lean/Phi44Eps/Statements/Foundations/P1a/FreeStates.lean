module

public import Phi44Eps.Defs.P1a.Thermodynamics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Background: existence of the laws and of the limits in the definitions

Paper `paper/phi44eps.tex`, lines 201, 324–349, 744–749, 983, 1052–1056, 4633–4640. The correlation inequalities and the convergence along general finite sets and tori are statements of Section 5.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Phi44Eps

/-- `log E[exp ∑ₖ tₖ Fₖ]` as a function of `t`. -/
noncomputable def logLaplace {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (μ : Measure Ω) (F : κ → Ω → ℝ) (t : κ → ℝ) : ℝ :=
  Real.log (∫ w, Real.exp (∑ k, t k * F k w) ∂μ)

/-- The joint cumulants are the derivatives of the logarithm of the Laplace transform (lines 201, 2799): at every `s`, the derivative in the directions `i₁,…,i_l`, `l ≥ 1`, is the joint cumulant
of `F_{i₁},…,F_{i_l}` under the law with the density proportional to `exp ∑ₖ sₖ Fₖ`. -/
def JointCumulantDerivative.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Type) [Fintype κ] [DecidableEq κ] (F : κ → Ω → ℝ),
    (∀ k, AEMeasurable (F k) μ) → (∀ t : κ → ℝ, Integrable (fun w => Real.exp (∑ k, t k * F k w)) μ) →
    ContDiff ℝ ∞ (logLaplace μ F) ∧
    ∀ l : ℕ, 1 ≤ l → ∀ (i : Fin l → κ) (s : κ → ℝ),
      HasJointMoments (μ.tilted fun w => ∑ k, s k * F k w) (fun j => F (i j)) ∧
      iteratedFDeriv ℝ l (logLaplace μ F) s (fun j => Pi.single (i j) 1) =
        jointCumulant (μ.tilted fun w => ∑ k, s k * F k w) fun j => F (i j)

/-- The free state exists (lines 164, 983), for a general interaction kernel `J`, even, summable and nonnegative away from the origin, and in a uniform field `h ≥ 0` (line 4637). The kernels of
the paper with and without cutoff, and with the additional term of (e.flow.law, line 1687), are of this kind. -/
def FreeStateExistence.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), 0 < g → (g = ⊤ → 0 < b) → (∀ x, J (-x) = J x) → (∀ x, x ≠ 0 → 0 ≤ J x) → Summable J →
    ∀ h : ℝ, 0 ≤ h → FreeStateExists g b J fun _ => h

/-- For a source `h` of finite support the free state with the source is the free state with the weight `e^{⟨h,φ⟩}` (line 1058). -/
def FreeStateFiniteSource.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), 0 < g → (g = ⊤ → 0 < b) → (∀ x, J (-x) = J x) → (∀ x, x ≠ 0 → 0 ≤ J x) → Summable J →
    ∀ h : Field, (Function.support h).Finite →
      FreeStateExists g b J 0 ∧ FreeStateExists g b J h ∧ freeState g b J h = (freeState g b J 0).tilted (fieldPairing h)

/-- For `R < ∞`, `χ_R < ∞` and a source that grows at most like a power, the law `E_{R,h}` exists, and it is the limit of the laws in the fields `h 1_B` as the ball `B` increases, with all
moments (line 1060: the paper's definition of `E_{R,h}`). -/
def FreeStateGrowingSource.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → 0 < g → (g = ⊤ → lam < 0) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ∀ h : Field, (∃ (C : ℝ) (k : ℕ), ∀ x, |h x| ≤ C * (1 + siteNorm x) ^ k) →
      LatticeLawExists ε g lam (cutKernel ε R) 0 ∧ LatticeLawExists ε g lam (cutKernel ε R) h ∧
      ConvergesLocally (fun n : ℕ => cutLaw ε g lam R fun x => if siteNorm x ≤ n then h x else 0) atTop (cutLaw ε g lam R h)

/-- The limit that defines the pressure exists (line 4637), with or without cutoff and in a uniform field `h ≥ 0`. -/
def PressureExists.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam h : ℝ) (D : Site → ℝ), 0 ≤ ε → ε ≤ 1 / 5 → 0 < g → (g = ⊤ → lam < 0) → 0 ≤ h → IsCutoff ε D →
    Tendsto (boxPressure ε g lam D h) atTop (𝓝 (pressure ε g lam D h))

/-- Above the critical mass the pressure is twice continuously differentiable (for the Ising model at `λ_c < λ < 0`, that is, `0 < b < b_c`), and for `g < ∞` its second derivative is
`p''(λ) = ¼ ∑ₓ cov(φ²(0), φ²(x))` with an absolutely convergent sum (line 327). -/
def PressureSecondDerivative.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → 0 < g → (g = ⊤ → lam < 0) → criticalMass ε g < lam →
    LatticeLawExists ε g lam 0 0 ∧ (∀ᶠ l in 𝓝 lam, Tendsto (boxPressure ε g l 0 0) atTop (𝓝 (pressure ε g l 0 0))) ∧
    ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) lam ∧
    (g < ⊤ → HasSum (fun x : Site => ProbabilityTheory.covariance (fun φ : Field => φ 0 ^ 2) (fun φ => φ x ^ 2) (latticeLaw ε g lam 0 0))
      (4 * specificHeat ε g lam))

/-- The limit `h ↓ 0` that defines the spontaneous magnetisation exists (line 328): `M(λ,h)` does not decrease in `h`. -/
def SpontaneousMagnetisationExists.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → 0 < g → (g = ⊤ → lam < 0) →
    (∀ h : ℝ, 0 < h → LatticeLawExists ε g lam 0 fun _ => h) ∧ MonotoneOn (magnetisation ε g lam 0) (Set.Ioi 0) ∧
    Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g lam))

end Phi44Eps
