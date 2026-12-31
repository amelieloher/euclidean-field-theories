module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

/-!
# The operator `ℋ` of Helffer and Sjöstrand for a Gibbs law in finitely many variables

The paper (lines 1234–1241) puts `ℋ_V = ∂*∂ + ∑_j (V'' + T*T)_j` on tensor fields with `k` indices, where `∂*` is the
adjoint of `∂` in `L²` of the conditional law. With `W(φ) = V(φ) + ½|Tφ - φ'|²`, the potential of that law, this is
`∂*∂ + ∑_j W''_j`, and `∂_x* = -∂_x + ∂_x W` (written out in the paper at line 3906). So the operator depends on `W` only,
and this file treats a general potential `W` on `X → ℝ`, `X` finite. `ConditionalLaw.lean` specialises it.

The law `gibbsLaw W` is the literal normalised measure `volume.tilted (-W)`. It is the paper's probability law only where
`HasGibbsDensity W` holds (`e^{-W}` integrable, with positive integral); elsewhere it is the zero measure. Accordingly,
every statement of this folder that reads `gibbsLaw W` (directly, or through `IsHSInverse`, `IsTransferMatrix`, `conditionalLaw`)
asserts `HasGibbsDensity` at the potentials it reads, in its conclusion when its hypotheses give it.

The inverse `ℋ⁻¹F` is the unique solution `u` in `L²` of `ℋu = F`, for `F` in `L²` (paper, lines 1236–1240, 1294–1297: the inverse
acts on `L²`). We do not choose it: `IsHSInverse W F u` says that `F` and `u` are in `L²` and that `u` solves the equation in the weak
sense against smooth compactly supported test fields, and `HSInverse.ExistsUnique.Stmt` says that it exists and is unique almost
everywhere. For the transfer matrix `𝒥 = ℋ⁻¹T*`, whose columns have constant data, the solution is smooth, and `IsTransferMatrix`
names the smooth version, which is unique at every field (`TransferMatrix.ExistsUnique.Stmt`).

The existence statements are stated for smooth potentials whose derivatives from order two on grow at most polynomially
(`HasPolyHigherDerivs`), a class that contains the energies with bounded higher derivatives (mixtures, Section 7.5) and the
one-site quartic potential of the spins (paper, line 3863), whose Hessian `64 + λ + 3gφ(x)²` is unbounded.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace Phi44

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-! ### Definitions -/

/-- The partial derivative `∂_x f(φ)` in the value of the field at the site `x`. -/
noncomputable def sitePartial (x : X) (f : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  fderiv ℝ f φ (Pi.single x 1)

/-- The probability law with density proportional to `e^{-W}`: the literal normalised measure. It is the paper's law only where
`HasGibbsDensity W` holds; otherwise it is the zero measure (D8: every statement that reads it asserts `HasGibbsDensity`). -/
noncomputable def gibbsLaw (W : (X → ℝ) → ℝ) : Measure (X → ℝ) :=
  volume.tilted fun φ => -W φ

/-- The normaliser of `e^{-W}` is finite and positive: `e^{-W}` is Lebesgue integrable and `0 < ∫ e^{-W}` (the second part follows
from the first, `hasGibbsDensity_iff_integrable`). Where this holds, `gibbsLaw W` is the probability law with density
`e^{-W}/∫ e^{-W}` (`HasGibbsDensity.isProbabilityMeasure`). -/
def HasGibbsDensity (W : (X → ℝ) → ℝ) : Prop :=
  Integrable (fun φ => Real.exp (-W φ)) ∧ 0 < ∫ φ, Real.exp (-W φ)

/-- The operator `ℋ = ∂*∂ + ∑_j W''_j` on tensor fields with `k` indices (paper, line 1238), with `∂_x* = -∂_x + ∂_x W`:
`(ℋu)_I = ∑_x (∂_xW ∂_xu_I - ∂_x∂_xu_I) + ∑_j ∑_x W''(I_j, x) u_{I with x in place of I_j}`. -/
noncomputable def hsOperator {k : ℕ} (W : (X → ℝ) → ℝ) (u : (X → ℝ) → (Fin k → X) → ℝ)
    (φ : X → ℝ) (I : Fin k → X) : ℝ :=
  ∑ x, (sitePartial x W φ * sitePartial x (fun ψ => u ψ I) φ
      - sitePartial x (sitePartial x fun ψ => u ψ I) φ)
    + ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) φ * u φ (Function.update I j x)

/-- `u = ℋ⁻¹F` (paper, lines 1236–1240): the entries of the datum `F` and of `u` are in `L²` of the law of `W` (the inverse acts on
`L²`), and `E⟨u, ℋv⟩ = E⟨F, v⟩` for every smooth compactly supported tensor field `v`. -/
structure IsHSInverse {k : ℕ} (W : (X → ℝ) → ℝ) (F u : (X → ℝ) → (Fin k → X) → ℝ) : Prop where
  rhsMemLp : ∀ I, MemLp (fun φ => F φ I) 2 (gibbsLaw W)
  memLp : ∀ I, MemLp (fun φ => u φ I) 2 (gibbsLaw W)
  weak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    ∫ φ, ∑ I, u φ I * hsOperator W v φ I ∂gibbsLaw W = ∫ φ, ∑ I, F φ I * v φ I ∂gibbsLaw W

/-- `J = ℋ⁻¹T*` (paper, line 1283): `J` is smooth, its entries are in `L²` of the law of `W`, and every column solves
`ℋ(J e_y) = T* e_y` at every field. Here `Tadj` is the matrix of `T*`, rows in `X`, columns in `Y`. -/
structure IsTransferMatrix (W : (X → ℝ) → ℝ) (Tadj : X → Y → ℝ) (J : (X → ℝ) → X → Y → ℝ) :
    Prop where
  contDiff : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y
  memLp : ∀ x y, MemLp (fun φ => J φ x y) 2 (gibbsLaw W)
  equation : ∀ y φ (I : Fin 1 → X), hsOperator W (fun ψ I => J ψ (I 0) y) φ I = Tadj (I 0) y

/-- `W` is smooth and its derivatives of every order at least two are bounded (as required of an admissible energy, paper,
line 839). -/
structure HasBoundedHigherDerivs (W : (X → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ W
  bounded : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ φ, ‖iteratedFDeriv ℝ n W φ‖ ≤ C

/-- `W` is smooth and its derivatives of every order at least two grow at most polynomially. This class contains the potentials
with bounded higher derivatives (`HasBoundedHigherDerivs.hasPolyHigherDerivs`) and the one-site potential of the spins
`∑_x ((32 + λ/2)φ(x)² + gφ(x)⁴/4 - 64φ(x)φ₀(x))` (paper, line 3863). -/
structure HasPolyHigherDerivs (W : (X → ℝ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ W
  growth : ∀ n : ℕ, 2 ≤ n → ∃ (C : ℝ) (p : ℕ), ∀ φ, ‖iteratedFDeriv ℝ n W φ‖ ≤ C * (1 + ‖φ‖) ^ p

/-- The Hessian of `W` is at least `c` at every field. -/
def HessianGE (c : ℝ) (W : (X → ℝ) → ℝ) : Prop :=
  ∀ φ f : X → ℝ, c * ∑ x, f x ^ 2 ≤ ∑ x, ∑ x', f x * sitePartial x (sitePartial x' W) φ * f x'

/-- A function with a gradient of at most exponential growth (paper, line 1247: "smooth `F` with gradients of at most
exponential growth"). Only differentiability is required (the gradient need not be continuous): the proof of Proposition 7.11
applies Proposition 7.9 (i) to entries of factors that are only differentiable, and to `φ(u)∫₀¹∂_uF(τφ)dτ` for a factor `F`
that is only twice differentiable (lines 1320–1323, 1357). -/
structure HasExpGradient (F : (X → ℝ) → ℝ) : Prop where
  differentiable : Differentiable ℝ F
  growth : ∃ K a : ℝ, ∀ φ, ‖fderiv ℝ F φ‖ ≤ K * Real.exp (a * ‖φ‖)

/-! ### Checks of the definitions -/

omit [DecidableEq X] in
/-- Where the normaliser is finite, the Gibbs law is a probability measure. -/
theorem HasGibbsDensity.isProbabilityMeasure {W : (X → ℝ) → ℝ} (h : HasGibbsDensity W) :
    IsProbabilityMeasure (gibbsLaw W) :=
  isProbabilityMeasure_tilted h.1

omit [DecidableEq X] in
/-- The positivity of the normaliser is automatic: `HasGibbsDensity W` is the integrability of `e^{-W}`. -/
theorem hasGibbsDensity_iff_integrable (W : (X → ℝ) → ℝ) :
    HasGibbsDensity W ↔ Integrable (fun φ => Real.exp (-W φ)) :=
  ⟨fun h => h.1, fun h => ⟨h, integral_exp_pos h⟩⟩

omit [DecidableEq X] in
/-- Bounded higher derivatives are polynomially bounded. -/
theorem HasBoundedHigherDerivs.hasPolyHigherDerivs {W : (X → ℝ) → ℝ} (h : HasBoundedHigherDerivs W) :
    HasPolyHigherDerivs W where
  contDiff := h.contDiff
  growth n hn := by
    obtain ⟨C, hC⟩ := h.bounded n hn
    exact ⟨C, 0, fun φ => by simpa using hC φ⟩

/-- On a constant tensor field `ℋ` is the contraction with the Hessian. -/
theorem hsOperator_const {k : ℕ} (W : (X → ℝ) → ℝ) (c : (Fin k → X) → ℝ) (φ : X → ℝ) (I : Fin k → X) :
    hsOperator W (fun _ => c) φ I
      = ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) φ * c (Function.update I j x) := by
  have h (x : X) (a : ℝ) : (sitePartial x fun _ : X → ℝ => a) = fun _ => 0 := by
    ext ψ; simp [sitePartial]
  simp [hsOperator, h]

/-- For a quadratic potential the transfer matrix is the Gaussian one (paper, line 1285: "For the Gaussian reference `𝒥_V` is the
matrix `J_m`"): if `W` is `C²` (so that `sitePartial` reads genuine derivatives, D8: the Gaussian reference has a polynomial
potential), the normaliser of `e^{-W}` is finite and positive (so that `gibbsLaw W` is the paper's law), `W'' = A` at every
field and `A J = T*`, then the constant matrix `J` is `ℋ⁻¹T*`. Without the smoothness premise a potential with a jump, such as
`x²/2 + 1_{x>0}`, has total Fréchet second derivative `1` but is not Gaussian. -/
theorem isTransferMatrix_const (W : (X → ℝ) → ℝ) (A : X → X → ℝ) (Tadj J : X → Y → ℝ)
    (_hSmooth : ContDiff ℝ 2 W) (hDensity : HasGibbsDensity W)
    (hW : ∀ φ x x', sitePartial x (sitePartial x' W) φ = A x x')
    (hJ : ∀ x y, ∑ x', A x x' * J x' y = Tadj x y) :
    IsTransferMatrix W Tadj (fun _ => J) := by
  let := hDensity.isProbabilityMeasure
  refine ⟨fun _ _ => contDiff_const, fun _ _ => memLp_const _, ?_⟩
  intro y φ I
  rw [hsOperator_const W (fun I => J (I 0) y)]
  simp [hW, hJ]

/-! ### Background statements -/

/-- Background. The law of a uniformly convex potential is a probability measure with all exponential moments: the normaliser
is finite and positive. The paper uses this without comment whenever it writes an expectation in a conditional law. -/
def GibbsLaw.ExpMoments.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c → ContDiff ℝ 2 W →
    HessianGE c W →
      HasGibbsDensity W ∧ IsProbabilityMeasure (gibbsLaw W) ∧
        ∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) (gibbsLaw W)

/-- Background. On tensor fields with at least one index `ℋ` is invertible on `L²`: for every datum `F` in `L²` the solution exists
and is unique almost everywhere. (Without an index `ℋ = ∂*∂` has the constants in its kernel, so `1 ≤ k` is needed.) The norm
bound `‖u‖ ≤ (kc)⁻¹‖F‖` comes from `ℋ ≥ kc`. Stated for the class `HasPolyHigherDerivs`, which contains the mixtures and the
one-site potential of the spins (line 3863); the proof (form method for existence; local elliptic regularity and a cut-off
energy estimate for uniqueness) uses only smoothness and `W'' ≥ c`. -/
def HSInverse.ExistsUnique.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c →
    HasPolyHigherDerivs W → HessianGE c W →
      HasGibbsDensity W ∧
      ∀ k : ℕ, 1 ≤ k → ∀ F : (X → ℝ) → (Fin k → X) → ℝ, (∀ I, MemLp (fun φ => F φ I) 2 (gibbsLaw W)) →
        ∃ u, IsHSInverse W F u ∧
          (∀ u', IsHSInverse W F u' → ∀ I, (fun φ => u' φ I) =ᵐ[gibbsLaw W] fun φ => u φ I) ∧
          ∑ I, ∫ φ, u φ I ^ 2 ∂gibbsLaw W
            ≤ (k * c)⁻¹ ^ 2 * ∑ I, ∫ φ, F φ I ^ 2 ∂gibbsLaw W

/-- Background. A `C²` field `u` in `L²` that solves `ℋu = F` at every field, with `F` in `L²`, is the weak solution `ℋ⁻¹F`
(integration by parts against a compactly supported test field). This is how the bound (e.inverse) is applied to derivatives of
`𝒥` (paper, lines 1589–1591, 1598–1600, 3910–3913): there `F` (the derivative of the data, or `-∂³H[·, ·, 𝒥]`) and `u` (the
derivative of `𝒥`) are in `L²` by their exponential growth and the exponential moments of the law. -/
def HSInverse.OfClassical.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c →
    HasPolyHigherDerivs W → HessianGE c W →
      HasGibbsDensity W ∧
      ∀ (k : ℕ) (F u : (X → ℝ) → (Fin k → X) → ℝ),
        (∀ I, ContDiff ℝ 2 fun φ => u φ I) → (∀ I, MemLp (fun φ => u φ I) 2 (gibbsLaw W)) →
        (∀ I, MemLp (fun φ => F φ I) 2 (gibbsLaw W)) →
        (∀ φ I, hsOperator W u φ I = F φ I) → IsHSInverse W F u

/-- Background, cited from Helffer and Sjöstrand [HS] (paper, lines 1267, 3498, and at one site 3791): if `u = ℋ⁻¹∂F₂` on vector
fields, then `cov(F₁, F₂) = E⟨∂F₁, u⟩`. The functions, the datum `∂F₂` and the pairing are integrable, so that no side is a junk
value and the inverse exists (`HSInverse.ExistsUnique.Stmt`). -/
def HelfferSjostrand.Covariance.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c →
    HasPolyHigherDerivs W → HessianGE c W →
      HasGibbsDensity W ∧
      ∀ F₁ F₂ : (X → ℝ) → ℝ, HasExpGradient F₁ → HasExpGradient F₂ →
        MemLp F₁ 2 (gibbsLaw W) ∧ MemLp F₂ 2 (gibbsLaw W) ∧
        (∀ x, MemLp (fun φ => sitePartial x F₂ φ) 2 (gibbsLaw W)) ∧
        ∀ u : (X → ℝ) → (Fin 1 → X) → ℝ, IsHSInverse W (fun φ I => sitePartial (I 0) F₂ φ) u →
          (∀ x, Integrable (fun φ => sitePartial x F₁ φ * u φ fun _ => x) (gibbsLaw W)) ∧
          covariance F₁ F₂ (gibbsLaw W) = ∫ φ, ∑ x, sitePartial x F₁ φ * u φ (fun _ => x) ∂gibbsLaw W

/-- Background, cited from Brascamp and Lieb [BL, Theorem 4.1] (paper, line 1273): `var F ≤ E⟨∂F, (W'')⁻¹∂F⟩`. The inverse of the Hessian
is avoided: `h φ` is any field with `W''(φ) h(φ) = ∂F(φ)`, unique since `W'' ≥ c > 0`. -/
def BrascampLieb.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c → ContDiff ℝ 2 W →
    HessianGE c W →
      HasGibbsDensity W ∧
      ∀ F : (X → ℝ) → ℝ, HasExpGradient F → ∀ h : (X → ℝ) → X → ℝ,
        (∀ φ x, ∑ x', sitePartial x (sitePartial x' W) φ * h φ x' = sitePartial x F φ) →
          MemLp F 2 (gibbsLaw W) ∧ Integrable (fun φ => ∑ x, sitePartial x F φ * h φ x) (gibbsLaw W) ∧
          variance F (gibbsLaw W) ≤ ∫ φ, ∑ x, sitePartial x F φ * h φ x ∂gibbsLaw W

/-- Background. The smooth version of `𝒥 = ℋ⁻¹T*` exists and is unique at every field. Stated for the class `HasPolyHigherDerivs`,
so that it covers the transfer matrices of the mixtures (line 1283) and the spin link `𝒥_{-1} = ℋ_W⁻¹(64 I)` of line 3863, with
`W` the one-site quartic potential, `W'' ≥ 64 + λ > 0`. -/
def TransferMatrix.ExistsUnique.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c : ℝ), 0 < c →
    HasPolyHigherDerivs W → HessianGE c W → ∀ Tadj : X → Y → ℝ,
      HasGibbsDensity W ∧ ∃! J : (X → ℝ) → X → Y → ℝ, IsTransferMatrix W Tadj J

/-- Background (paper, line 3863: "Given `φ_0` the spins are independent", and `𝒥_{-1}(x,x)` is `64` times the inverse of
`∂_x^*∂_x + 64 + λ + 3gφ(x)²`; used at line 3928 for `Q_{-1,m} ≤ (1 + Cg)²Q_{0,m}`, including `m = 0`, which needs
`0 ≤ 𝒥_{-1}(x,x) ≤ 64/(64 + λ)` and `𝒥_{-1}(x,y) = 0` for `x ≠ y`). For a potential that is a sum of one-site terms,
`W(φ) = ∑_x V_x(φ(x))`, with `W'' ≥ c > 0`, and the datum `T* = s I` with `s ≥ 0`, every transfer matrix is diagonal with diagonal
entries in `[0, s/c]`. This is the S7b side of the pointwise bound of the spin link (`spinPotential` of `S12` is of this form
with `c = 64 + λ`, `s = 64`).

Proof. The equation of the column `y` reads `(L + V_x''(φ(x))) J(·)(x, y) = s δ_{xy}`, `L = ∑_x (∂_xW ∂_x - ∂_x²)`. On one site
`TransferMatrix.ExistsUnique.Stmt` gives the smooth solution `u_y` of `-u'' + V_y'u' + V_y''u = s`; the matrix `diag(u_y(φ(y)))`
solves the equations, so by uniqueness it is `J`. Testing the weak equation with `(u_y - s/c)_+` and `(u_y)_-` (a maximum
principle, as `V_y'' ≥ c`) gives `0 ≤ u_y ≤ s/c` almost everywhere, hence everywhere by continuity. -/
def TransferMatrix.OneSitePotential.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (V : X → ℝ → ℝ) (c s : ℝ), 0 < c → 0 ≤ s →
    HasPolyHigherDerivs (fun φ : X → ℝ => ∑ x, V x (φ x)) → HessianGE c (fun φ : X → ℝ => ∑ x, V x (φ x)) →
      HasGibbsDensity (fun φ : X → ℝ => ∑ x, V x (φ x)) ∧
      ∀ J : (X → ℝ) → X → X → ℝ, IsTransferMatrix (fun φ : X → ℝ => ∑ x, V x (φ x)) (s • (1 : Matrix X X ℝ)) J →
        (∀ φ x, 0 ≤ J φ x x ∧ J φ x x ≤ s / c) ∧ ∀ φ x y, x ≠ y → J φ x y = 0

/-- Background. The transfer matrix depends smoothly on parameters. For the potentials
`W_s = W₀ + ∑ i, s_i W_i` with `W_s'' ≥ c` on an open set `U` of parameters, the matrices `𝒥_s(φ)` are jointly smooth in
`(s, φ)`, and their first derivatives grow at most exponentially in `φ`, locally uniformly in `s`. The paper differentiates
`𝒥` in the field (line 1589), in the parameters of a mixture (line 1598) and in the coarse field `φ'` (line 3910), which enters `W`
through the linear term `-⟨T*φ', φ⟩` and an additive constant. -/
def TransferMatrix.SmoothInParameters.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] (d : ℕ) (W₀ : (X → ℝ) → ℝ) (W : Fin d → (X → ℝ) → ℝ)
    (c : ℝ) (U : Set (Fin d → ℝ)), 0 < c → IsOpen U → HasBoundedHigherDerivs W₀ →
    (∀ i, HasBoundedHigherDerivs (W i)) →
    (∀ s ∈ U, HessianGE c fun φ => W₀ φ + ∑ i, s i * W i φ) →
    ∀ (Tadj : X → Y → ℝ) (J : (Fin d → ℝ) → (X → ℝ) → X → Y → ℝ),
      (∀ s ∈ U, IsTransferMatrix (fun φ => W₀ φ + ∑ i, s i * W i φ) Tadj (J s)) →
      (∀ s ∈ U, HasGibbsDensity fun φ => W₀ φ + ∑ i, s i * W i φ) ∧
      ∀ x y, ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × (X → ℝ) => J p.1 p.2 x y) (U ×ˢ Set.univ) ∧
        ∀ s₀ ∈ U, ∃ ε > 0, ∃ K a : ℝ, ∀ s ∈ Metric.ball s₀ ε, ∀ φ : X → ℝ,
          ‖fderiv ℝ (fun p : (Fin d → ℝ) × (X → ℝ) => J p.1 p.2 x y) (s, φ)‖
            ≤ K * Real.exp (a * ‖φ‖)

/-- Intermediate statement for Proposition 7.10 (paper, lines 1308–1313, the part with the diffusion `φ_τ` and the matrices `U_τ`), free of
lattice and scales. If for every site `x'` the Hessian of `W`, conjugated with `e^{d(·,x')}`, is at least `κ` at every field,
then `ℋ⁻¹` is bounded by the kernel `κ⁻¹ ∏_j e^{-d(x_j', x_j)}` in every `L^p`. -/
def HSInverse.WeightedBound.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (W : (X → ℝ) → ℝ) (c κ : ℝ) (d : X → X → ℝ), 0 < c → 0 < κ →
    HasBoundedHigherDerivs W → HessianGE c W → (∀ x, d x x = 0) →
    (∀ (x₀ : X) (φ f : X → ℝ), κ * ∑ x, f x ^ 2 ≤ ∑ x, ∑ x',
      Real.exp (d x x₀) * f x * sitePartial x (sitePartial x' W) φ * (Real.exp (-d x' x₀) * f x')) →
    HasGibbsDensity W ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ F u : (X → ℝ) → (Fin k → X) → ℝ,
      (∀ I, MemLp (fun φ => F φ I) 2 (gibbsLaw W)) → (∀ I, MemLp (fun φ => F φ I) p (gibbsLaw W)) →
      IsHSInverse W F u → ∀ I,
        eLpNorm (fun φ => u φ I) p (gibbsLaw W) ≤ ENNReal.ofReal κ⁻¹ *
          ∑ I' : Fin k → X, ENNReal.ofReal (Real.exp (-∑ j, d (I' j) (I j))) *
            eLpNorm (fun φ => F φ I') p (gibbsLaw W)

end Phi44
