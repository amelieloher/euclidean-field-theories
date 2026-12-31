module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain

/-!
# Spectral measures of finite reversible diffusions, and limits of Laplace transforms

Background for the dynamics (paper `paper/phi44eps.tex`, lines 5735–5740, 5774–5783, 5902–5930, 6179–6221, 6249–6252, 7585–7594, 8336–8343, 9407–9411; survey rows B8a, B8b, B8c, B23).

The paper says "Let `σ_v` be the spectral measure of `-𝓛` for the function `X_v`". `IsSpectralMeasure B μ f σ` is the property that determines it: `σ` is a finite measure on `[0,∞)` with
`⟨f, e^{t𝓛} f⟩ = ∫ e^{-ut} σ(du)` for `t ≥ 0`. No spectral theorem for operators is needed in a statement. Everything that the paper reads from `σ` is in `SpectralMeasure.*`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix InnerProductSpace Topology

namespace Phi44Eps

/-- `L(t) = ∫ e^{-ut} σ(du)` for all `t ≥ 0`, with a finite measure `σ` on `[0,∞)`. -/
structure IsLaplaceTransform (σ : Measure ℝ) (L : ℝ → ℝ) : Prop where
  isFiniteMeasure : IsFiniteMeasure σ
  nonneg : σ (Iio 0) = 0
  eq : ∀ t : ℝ, 0 ≤ t → L t = ∫ u, Real.exp (-u * t) ∂σ

/-- `σ` is the spectral measure of `f ∈ L²(μ)` for the operator `-𝓛` of the diffusion with the mobility `Bᵀ B` (lines 5735, 6179, 7586). -/
def IsSpectralMeasure {X : Type*} [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (f : Lp ℝ 2 μ) (σ : Measure ℝ) : Prop :=
  IsLaplaceTransform σ fun t => ⟪f, diffusionSemigroup B μ t f⟫_ℝ

/-- **The spectral measure exists and is unique** (background; lines 5735, 6179, 7586), and the resolvent is given by it: with `F_* = κ(κ - 𝓛)⁻¹ f`,
`⟨f, F_*⟩ = ∫ κ/(u+κ) dσ`, `‖F_*‖² = ∫ (κ/(u+κ))² dσ`, `‖f - F_*‖² = ∫ (u/(u+κ))² dσ`, and the response is `Γ_κ = ∫ u/(u+κ) dσ` (e.vol.quadratic, line 5782; line 6180). -/
def SpectralMeasure.partResolvent.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) → ∀ f : Lp ℝ 2 (gibbsMeasure U),
    (∃! σ : Measure ℝ, IsSpectralMeasure B (gibbsMeasure U) f σ) ∧
    ∀ σ, IsSpectralMeasure B (gibbsMeasure U) f σ → ∀ κ : ℝ, 0 < κ →
      ⟪f, diffusionResolvent B (gibbsMeasure U) κ f⟫_ℝ = ∫ u, κ / (u + κ) ∂σ ∧
      ‖diffusionResolvent B (gibbsMeasure U) κ f‖ ^ 2 = ∫ u, (κ / (u + κ)) ^ 2 ∂σ ∧
      ‖f - diffusionResolvent B (gibbsMeasure U) κ f‖ ^ 2 = ∫ u, (u / (u + κ)) ^ 2 ∂σ ∧
      diffusionResponse B (gibbsMeasure U) κ f = ∫ u, u / (u + κ) ∂σ

/-- **Spectral measure and energy** (background; e.vol.spectral, line 5737, and lines 6144, 6180). `f` lies in the form domain if and only if the first moment of `σ` is finite, and then the first moment is the energy of `f`.
The energy of `κ(κ - 𝓛)⁻¹ f` is `∫ κ²u/(u+κ)² dσ`. The mass of the point `0` is the square of the mean of `f` ("only constants have the energy zero"). -/
def SpectralMeasure.partEnergy.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) → ∀ f : Lp ℝ 2 (gibbsMeasure U),
    ∀ σ, IsSpectralMeasure B (gibbsMeasure U) f σ →
      ((∃ V, InFormDomain (gibbsMeasure U) f V) ↔ Integrable (fun u : ℝ => u) σ) ∧
      (∀ V, InFormDomain (gibbsMeasure U) f V → gradientEnergy B (gibbsMeasure U) V = ∫ u, u ∂σ) ∧
      σ.real {0} = (∫ φ, f φ ∂gibbsMeasure U) ^ 2 ∧
      ∀ κ : ℝ, 0 < κ → ∀ V, InFormDomain (gibbsMeasure U) (diffusionResolvent B (gibbsMeasure U) κ f) V → gradientEnergy B (gibbsMeasure U) V = ∫ u, κ ^ 2 * u / (u + κ) ^ 2 ∂σ

/-- **The cost as an integral over the spectral measure** (background; line 6250: "`T_{R,h}(Σ_R v)` is the integral of `μ⁻¹` over the spectral measure of `X_v - E_{R,h}[X_v]`"). For `S ≥ 0` the bound
`⟨f, F⟩² ≤ S · energy(F)` holds for all `F` in the form domain if and only if `∫ u⁻¹ σ(du) ≤ S`. The integral is in `[0,∞]` with `1/0 = ∞`; so both sides fail if `f` does not have mean zero. -/
def SpectralMeasure.partCost.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) → ∀ f : Lp ℝ 2 (gibbsMeasure U),
    ∀ σ, IsSpectralMeasure B (gibbsMeasure U) f σ → ∀ S : ℝ, 0 ≤ S →
      ((∀ F V, InFormDomain (gibbsMeasure U) F V → ⟪f, F⟫_ℝ ^ 2 ≤ S * gradientEnergy B (gibbsMeasure U) V) ↔ ∫⁻ u, (ENNReal.ofReal u)⁻¹ ∂σ ≤ ENNReal.ofReal S)

/-- **Calculus with Laplace transforms** (background; lines 5751, 5770–5777, 5782, 5904–5926, 6181–6189, 7590). Let `L(t) = ∫ e^{-ut} σ(du)`. Then `L` is continuous on `[0,∞)` and differentiable at every `t > 0`, with
`-L'(t) = ∫ u e^{-ut} dσ ≥ 0`; for `κ > 0`
`∫₀^∞ e^{-κt} (-L'(t)) dt = ∫ u/(u+κ) dσ = L(0) - κ ∫₀^∞ e^{-κt} L(t) dt` (e.vol.parts), with absolutely convergent integrals; the response `Γ(κ) = ∫ u/(u+κ) dσ` has the derivative `-∫ u/(u+κ)² dσ`; it tends to
`σ((0,∞))` as `κ ↓ 0` and to `0` as `κ → ∞`; and `(L(0) - L(t))/t` increases to the first moment of `σ`, which may be infinite, as `t ↓ 0`. -/
def LaplaceTransformCalculus.Stmt : Prop :=
  ∀ (σ : Measure ℝ) (L : ℝ → ℝ), IsLaplaceTransform σ L →
    ContinuousOn L (Ici 0) ∧
    (∀ t : ℝ, 0 < t → Integrable (fun u => u * Real.exp (-u * t)) σ ∧ HasDerivAt L (-∫ u, u * Real.exp (-u * t) ∂σ) t) ∧
    (∀ κ : ℝ, 0 < κ →
      IntegrableOn (fun t => Real.exp (-κ * t) * -deriv L t) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv L t = ∫ u, u / (u + κ) ∂σ ∧
      IntegrableOn (fun t => Real.exp (-κ * t) * L t) (Ioi 0) ∧ L 0 - κ * ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) * L t = ∫ u, u / (u + κ) ∂σ ∧
      HasDerivAt (fun k => ∫ u, u / (u + k) ∂σ) (-∫ u, u / (u + κ) ^ 2 ∂σ) κ) ∧
    Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) (𝓝[>] 0) (𝓝 (σ.real (Ioi 0))) ∧
    Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) atTop (𝓝 0) ∧
    AntitoneOn (fun t : ℝ => (L 0 - L t) / t) (Ioi 0) ∧
    Tendsto (fun t : ℝ => ENNReal.ofReal ((L 0 - L t) / t)) (𝓝[>] 0) (𝓝 (∫⁻ u, ENNReal.ofReal u ∂σ))

/-- **Limits of spectral measures** (background; lines 5774–5776). Finite measures `σ_i` on `[0,∞)` whose masses and first moments are bounded by `M` are tight. If their Laplace transforms converge at every `t ≥ 0`, then the
limit is the Laplace transform of a finite measure whose first moment is at most `M`. `l` is any filter, for instance the critical limit. -/
def LaplaceTransformLimit.Stmt : Prop :=
  ∀ (ι : Type) (l : Filter ι) [l.NeBot] (σ : ι → Measure ℝ) (Ls : ι → ℝ → ℝ) (L : ℝ → ℝ) (M : ℝ),
    (∀ᶠ i in l, IsLaplaceTransform (σ i) (Ls i) ∧ (σ i).real univ ≤ M ∧ Integrable (fun u : ℝ => u) (σ i) ∧ ∫ u, u ∂σ i ≤ M) →
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun i => Ls i t) l (𝓝 (L t))) →
      ∃ σ' : Measure ℝ, IsLaplaceTransform σ' L ∧ Integrable (fun u : ℝ => u) σ' ∧ ∫ u, u ∂σ' ≤ M

/-- **Limits of Stieltjes transforms, by Helly's theorem** (background; line 9411: "By Helly's theorem the limits have this form as well"). Finite measures `ϱ_i` on `[0,∞)` with masses of at most `M`, whose Stieltjes
transforms `∫ (κ+x)⁻¹ ϱ_i(dx)` converge for every `κ > 0`. The limit is the Stieltjes transform of a finite measure on `[0,∞)` with a mass of at most `M`. Mass may escape to infinity, but it does not contribute, since
`1/(κ+x)` tends to zero. -/
def StieltjesTransformLimit.Stmt : Prop :=
  ∀ (ι : Type) (l : Filter ι) [l.NeBot] (ρ : ι → Measure ℝ) (S : ℝ → ℝ) (M : ℝ),
    (∀ᶠ i in l, IsFiniteMeasure (ρ i) ∧ ρ i (Iio 0) = 0 ∧ (ρ i).real univ ≤ M) →
    (∀ κ : ℝ, 0 < κ → Tendsto (fun i => ∫ x, (κ + x)⁻¹ ∂ρ i) l (𝓝 (S κ))) →
      ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧ ρ' (Iio 0) = 0 ∧ ρ'.real univ ≤ M ∧ ∀ κ : ℝ, 0 < κ → S κ = ∫ x, (κ + x)⁻¹ ∂ρ'

/-! ### A resolvent with a matrix -/

section MatrixResolvent

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `((𝒮 - 𝓛)⁻¹ g)(x) = ∫₀^∞ ∑_y e^{-t𝒮}(x,y) e^{t𝓛} g(y) dt` (e.upper.vprime, line 8328), for a vector `(g(y))_y` of functions in `L²`. The generator acts on the functions, the symmetric matrix `𝒮` on the index. -/
def matrixResolvent (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (S : Matrix Y Y ℝ) (g : Y → Lp ℝ 2 μ) (x : Y) : Lp ℝ 2 μ :=
  ∫ t in Ioi (0 : ℝ), ∑ y, (NormedSpace.exp (-t • S)) x y • diffusionSemigroup B μ t (g y)

end MatrixResolvent

/-- **The resolvent with a matrix** (background; lines 8316–8343). Let `S` be a symmetric matrix with `σ₀ ≤ S ≤ 1` as quadratic forms, `σ₀ > 0`. The integral in `(𝒮 - 𝓛)⁻¹` converges absolutely; `w = (𝒮 - 𝓛)⁻¹ g` is the only
solution of `w = (1 - 𝓛)⁻¹ ((1 - S) w + g)`, which is how e.upper.vprime follows from e.upper.resolvent; and the operator `𝒯 = 1 + (1 - S)(S - 𝓛)⁻¹` satisfies `‖𝒯 g‖ ≤ σ₀⁻¹ ‖g‖` (e.upper.T).

The paper refers to the spectral theorem for the commuting operators `S` and `𝓛`. A basis of eigenvectors of `S` reduces the bound to `‖g + (1-s) ∫₀^∞ e^{-ts} e^{t𝓛} g dt‖ ≤ (1 + (1-s)/s) ‖g‖`, the triangle inequality. -/
def MatrixResolvent.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ (S : Matrix Y Y ℝ) (σ₀ : ℝ), 0 < σ₀ → (S - σ₀ • (1 : Matrix Y Y ℝ)).PosSemidef → (1 - S).PosSemidef → ∀ g : Y → Lp ℝ 2 (gibbsMeasure U),
      (∀ x, IntegrableOn (fun t : ℝ => ∑ y, (NormedSpace.exp (-t • S)) x y • diffusionSemigroup B (gibbsMeasure U) t (g y)) (Ioi 0)) ∧
      (∀ w : Y → Lp ℝ 2 (gibbsMeasure U), (∀ x, w x = diffusionResolvent B (gibbsMeasure U) 1 (∑ y, (1 - S) x y • w y + g x)) ↔ w = matrixResolvent B (gibbsMeasure U) S g) ∧
      ∑ x, ‖g x + ∑ y, (1 - S) x y • matrixResolvent B (gibbsMeasure U) S g y‖ ^ 2 ≤ σ₀⁻¹ ^ 2 * ∑ x, ‖g x‖ ^ 2

/-! ### Checks -/

/-- The mass of the spectral measure is `‖f‖²`: the case `t = 0`. -/
theorem IsSpectralMeasure.mass {X : Type*} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {μ : Measure (X → ℝ)} {f : Lp ℝ 2 μ} {σ : Measure ℝ} (h : IsSpectralMeasure B μ f σ) :
    σ.real univ = ‖f‖ ^ 2 := by
  have h0 := h.eq 0 le_rfl
  simp only [diffusionSemigroup, ite_true, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one, real_inner_self_eq_norm_sq] at h0
  exact h0.symm

end Phi44Eps
