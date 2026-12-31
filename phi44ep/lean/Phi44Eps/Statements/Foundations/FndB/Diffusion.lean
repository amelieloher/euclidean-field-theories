module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reversible diffusions of finite systems with a general energy

Background for the dynamics (paper `paper/phi44eps.tex`, lines 5673–5757, 6126–6160, 6588–6606, 7577, 8100–8143; survey rows B1–B3, B6, B9, B18).

Let `X` be finite, `U` a function of class `C²` on `ℝ^X`, and `B` an invertible matrix. The diffusion with the energy `U` and the mobility `Bᵀ B` is
`du = - Bᵀ B ∂U(u) dt + √2 Bᵀ dW`. It is reversible for the law with the density `e^{-U}`, and its Dirichlet form is `∫ |B ∂F|² e^{-U}`, which is `dirichletEnergy B μ F` of P1b. The cases of the paper:
* the Langevin dynamics of the spins on a torus (line 5673): `B = 1` and `U = H + log ∫ e^{-H}`;
* the observation `η` (e.obs.sde, line 6141): `B = θ Σ_R^{1/2}`, and `U` is minus the logarithm of the density e.obs.law;
* the observation `h_r` given `h_R = h` (e.exist.diffusion, e.upper.diffusion): `B = D_{r,R}^{1/2}`.
For the last two the energy is described by `ObservationEnergy.Stmt` (`FndB/Energies.lean`). Semigroup, resolvent and response are those of `P1b/FiniteDiffusion.lean`; that they are the
semigroup and the resolvent of the closed form is `DiffusionSemigroupProperties.Stmt` there.

`IsGibbsEnergy U` collects what all these energies have in common. The polynomial bound for `∂U` and the moments are only used for functions of polynomial growth; they save Itô's formula: the moments of
the solution follow from those of the path of the noise.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Phi44Eps

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Energies -/

/-- The Hessian `∂²U(φ)` in the spins: the entry `(x,y)` is `∂_x ∂_y U(φ)`. -/
def spinHessian (U : (X → ℝ) → ℝ) (φ : X → ℝ) : Matrix X X ℝ := fun x y => fderiv ℝ (fun ψ => spinGradient U ψ y) φ (Pi.single x 1)

/-- `∂²U ≥ M` as quadratic forms, at every field. -/
def HessianBoundedBelow (M : Matrix X X ℝ) (U : (X → ℝ) → ℝ) : Prop := ∀ φ, (spinHessian U φ - M).PosSemidef

/-- The function `F` grows at most polynomially. -/
def HasPolyGrowth {E : Type*} [Norm E] (F : (X → ℝ) → E) : Prop := ∃ (C : ℝ) (p : ℕ), ∀ φ, ‖F φ‖ ≤ C * (1 + ‖φ‖) ^ p

/-- A function of class `C¹` which grows, with its gradient, at most polynomially (lines 5814, 8130, 8660). -/
structure IsPolyC1 (F : (X → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  growth : HasPolyGrowth F
  growth_gradient : HasPolyGrowth (spinGradient F)

omit [DecidableEq X] in
/-- The law with the density `e^{-U}`. The energies below are normalised: this is a probability measure. -/
def gibbsMeasure (U : (X → ℝ) → ℝ) : Measure (X → ℝ) := volume.withDensity fun φ => ENNReal.ofReal (Real.exp (-U φ))

/-- `U` is a normalised energy of the kind that occurs in the paper: of class `C²`, `∂²U ≥ -K` for some number `K`, `∂U` grows at most polynomially, and `e^{-U}` is the density of a probability measure
with moments of all orders. The normalising constant is a part of `U`; it does not change the dynamics. -/
structure IsGibbsEnergy (U : (X → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 U
  semiconvex : ∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U
  growth_gradient : HasPolyGrowth (spinGradient U)
  isProbabilityMeasure : IsProbabilityMeasure (gibbsMeasure U)
  moments : ∀ p : ℕ, Integrable (fun φ : X → ℝ => ‖φ‖ ^ p) (gibbsMeasure U)

/-! ### The dynamics -/

/-- The drift `- Bᵀ B ∂U` of the diffusion with the energy `U` and the mobility `Bᵀ B`. -/
def diffusionDrift (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (φ : X → ℝ) : X → ℝ := -((Bᵀ * B) *ᵥ spinGradient U φ)

/-- `u` solves `du = - Bᵀ B ∂U(u) dt + √2 Bᵀ dw` for one path `w` of the noise. -/
def IsDiffusionPath (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ) : Prop :=
  IsForcedPath (fun _ => diffusionDrift B U) (fun t => √2 • (Bᵀ *ᵥ fun y => w y t)) u

/-- `φ` is the diffusion with the energy `U` and the mobility `Bᵀ B` which starts from a field with the law `μ`, independent of the noise `W`. -/
structure IsDiffusionFrom {Ω : Type*} [MeasurableSpace Ω] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) :
    Prop where
  data : IsNoiseWithInitialField μ W (φ 0) P
  solution : ∀ᵐ ω ∂P, IsDiffusionPath B U (noisePath W ω) fun t => φ t ω

/-- `Φ ω u₀` is the solution with the initial value `u₀`, for almost every path of the white noise `W` and every `u₀`: the flow of the diffusion. -/
structure IsDiffusionFlow {Ω : Type*} [MeasurableSpace Ω] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (W : X → ℝ≥0 → Ω → ℝ) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ) (P : Measure Ω) : Prop where
  noise : IsSiteNoise W P
  solution : ∀ᵐ ω ∂P, ∀ u₀, Φ ω u₀ 0 = u₀ ∧ IsDiffusionPath B U (noisePath W ω) (Φ ω u₀)

omit [Fintype X] [DecidableEq X] in
/-- The mean `P_t f (u₀) = E[f(u(t)) | u(0) = u₀]` over the flow. -/
def flowAverage {Ω : Type*} [MeasurableSpace Ω] (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ) (P : Measure Ω) (t : ℝ≥0) (f : (X → ℝ) → ℝ) (u₀ : X → ℝ) : ℝ := ∫ ω, f (Φ ω u₀ t) ∂P

/-! ### Statements: existence, reversibility, semigroup -/

/-- **The diffusion of an energy has exactly one solution** (background; lines 5673, 6137, 7577, 8107), for every path of the noise and every initial value. It is the case `Q = (Bᵀ B)⁻¹` of
`ForcedEquation.partExistsUnique.Stmt`: the drift is a gradient for this scalar product. -/
def DiffusionPathExistsUnique.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → (∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U) →
    IsDissipativeDrift (fun _ => diffusionDrift B U) ∧
    ∀ w : X → ℝ≥0 → ℝ, (∀ x, Continuous (w x)) → ∀ u₀ : X → ℝ, ∃! u : ℝ≥0 → X → ℝ, u 0 = u₀ ∧ IsDiffusionPath B U w u

/-- **The diffusion is stationary and reversible** for the law with the density `e^{-U}` (background; lines 5673, 6137, 7574, 8104), and its paths have exactly one law. -/
def DiffusionReversible.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
      IsDiffusionFrom B U (gibbsMeasure U) W φ P → IsStationaryProcess φ P ∧ IsReversibleProcess φ P) ∧
    ∃! Q : Measure C(ℝ≥0, X → ℝ), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
      IsProbabilityMeasure P ∧ IsDiffusionFrom B U (gibbsMeasure U) W φ P ∧ HasPathLaw φ P Q

/-- **The semigroup of the form is that of the dynamics** (background; lines 5673, 6137–6146, 8106, "Let `𝓛` be the generator of this diffusion"). For `f, h ∈ L²` the stationary diffusion has
`E[h(φ(0)) f(φ(t))] = ⟨h, e^{t𝓛} f⟩`, and `e^{t𝓛} f` is, almost everywhere, the mean of `f` over the flow. -/
def DiffusionSemigroupOfDynamics.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ),
      (∀ φ : ℝ≥0 → Ω → X → ℝ, IsDiffusionFrom B U (gibbsMeasure U) W φ P → ∀ (f h : Lp ℝ 2 (gibbsMeasure U)) (t : ℝ≥0),
        Integrable (fun ω => h (φ 0 ω) * f (φ t ω)) P ∧ observableCorr φ P h f t = ⟪h, diffusionSemigroup B (gibbsMeasure U) t f⟫_ℝ) ∧
      ∀ Φ, IsDiffusionFlow B U W Φ P → ∀ (f : (X → ℝ) → ℝ) (hf : MemLp f 2 (gibbsMeasure U)) (t : ℝ≥0),
        ∀ᵐ u₀ ∂gibbsMeasure U, Integrable (fun ω => f (Φ ω u₀ t)) P ∧ diffusionSemigroup B (gibbsMeasure U) t (hf.toLp f) u₀ = flowAverage Φ P t f u₀

/-! ### Statements: gradients -/

/-- **The gradient of `P_t f`** (background; lines 5747, 6512, 6592, 8136; e.vol.form, line 5731). Let `f` be of class `C¹` and grow, with its gradient, at most polynomially. Then the solution has moments of all
orders; `P_t f` is of the same class; and with the derivative `J(t)` of the solution in its initial value, at fixed noise,
`∂_y P_t f(u₀) = E[∑ₓ ∂ₓ f(u(t)) J(t)(x,y)]`. For two such functions `d/dt ⟨g, P_t f⟩ = - ∫ ⟨B ∂g, B ∂P_t f⟩ dμ`. -/
def DiffusionGradient.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ), IsDiffusionFlow B U W Φ P →
      (∀ p : ℕ, ∀ T : ℝ≥0, ∃ (C : ℝ) (q : ℕ), ∀ t ≤ T, ∀ u₀, Integrable (fun ω => ‖Φ ω u₀ t‖ ^ p) P ∧ ∫ ω, ‖Φ ω u₀ t‖ ^ p ∂P ≤ C * (1 + ‖u₀‖) ^ q) ∧
      ∀ f, IsPolyC1 f →
        (∀ t, IsPolyC1 (flowAverage Φ P t f)) ∧
        (∀ (t : ℝ≥0) (u₀ : X → ℝ) (y : X),
          Integrable (fun ω => ∑ x, spinGradient f (Φ ω u₀ t) x * fderiv ℝ (fun v => Φ ω v t) u₀ (Pi.single y 1) x) P ∧
          spinGradient (flowAverage Φ P t f) u₀ y = ∫ ω, ∑ x, spinGradient f (Φ ω u₀ t) x * fderiv ℝ (fun v => Φ ω v t) u₀ (Pi.single y 1) x ∂P) ∧
        ∀ g, IsPolyC1 g → ∀ t : ℝ, 0 < t →
          HasDerivAt (fun s : ℝ => ∫ u, g u * flowAverage Φ P s.toNNReal f u ∂gibbsMeasure U)
            (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (flowAverage Φ P t.toNNReal f) u) ∂gibbsMeasure U) t

/-- **The semigroup regularises** (background; e.obs.gradient and the lines after it, 6592–6603). Let `B ∂²U Bᵀ ≥ -K`. At every point, for `f` of class `C¹` which grows with its gradient at most polynomially,
`|B ∂P_t f| ≤ e^{Kt} P_t |B ∂f|` and `2 ∫₀ᵗ e^{-2Ka} da |B ∂P_t f|² ≤ P_t f²`. For `K t ≤ C` the second bound is `|∇P_t f|²_Σ ≤ C t⁻¹ P_t f²` (line 6602). -/
def DiffusionRegularises.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (K : ℝ), IsUnit B.det → IsGibbsEnergy U → HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ), IsDiffusionFlow B U W Φ P →
      ∀ f, IsPolyC1 f → ∀ (t : ℝ≥0) (u₀ : X → ℝ),
        √((B *ᵥ spinGradient (flowAverage Φ P t f) u₀) ⬝ᵥ (B *ᵥ spinGradient (flowAverage Φ P t f) u₀)) ≤
          Real.exp (K * t) * flowAverage Φ P t (fun u => √((B *ᵥ spinGradient f u) ⬝ᵥ (B *ᵥ spinGradient f u))) u₀ ∧
        2 * (∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a)) * ((B *ᵥ spinGradient (flowAverage Φ P t f) u₀) ⬝ᵥ (B *ᵥ spinGradient (flowAverage Φ P t f) u₀)) ≤
          flowAverage Φ P t (fun u => f u ^ 2) u₀

/-! ### Statements: order -/

/-- **The semigroup preserves order** (background; the paragraph "Order", line 6146, and line 6207). Let the entries of `Bᵀ B ∂²U` off the diagonal be at most zero, and let `f ∈ L²` be increasing. Then
`e^{t𝓛} f` and `κ(κ - 𝓛)⁻¹ f` are, almost everywhere, increasing functions. "`f` is increasing" is `Monotone f`: nondecreasing in every variable; no regularity is assumed. -/
def DiffusionPreservesOrder.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U →
    (∀ φ x y, x ≠ y → ((Bᵀ * B) * spinHessian U φ) x y ≤ 0) → ∀ (f : (X → ℝ) → ℝ) (hf : MemLp f 2 (gibbsMeasure U)), Monotone f →
      (∀ t : ℝ, 0 ≤ t → ∃ g : (X → ℝ) → ℝ, Monotone g ∧ diffusionSemigroup B (gibbsMeasure U) t (hf.toLp f) =ᵐ[gibbsMeasure U] g) ∧
      ∀ κ : ℝ, 0 < κ → ∃ g : (X → ℝ) → ℝ, Monotone g ∧ diffusionResolvent B (gibbsMeasure U) κ (hf.toLp f) =ᵐ[gibbsMeasure U] g

/-! ### Checks -/

omit [DecidableEq X] in
/-- Constants grow at most polynomially. -/
theorem HasPolyGrowth.const {E : Type*} [NormedAddCommGroup E] (c : E) : HasPolyGrowth fun _ : X → ℝ => c :=
  ⟨‖c‖, 0, fun φ => by simp⟩

omit [DecidableEq X] in
/-- The mobility is symmetric, so the drift is `- Bᵀ B ∂U` with a positive semidefinite matrix. -/
theorem mobility_posSemidef (B : Matrix X X ℝ) : (Bᵀ * B).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self B

end Phi44Eps
