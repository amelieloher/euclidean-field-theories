module

public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The external facts 2.1-2.6 of the working note for M1 and the Haar measure in the exponential chart

For each fact, either the exact Lean statement in the form in which the note uses it
(`def Facts.<Name>.Stmt : Prop`, not proved here: these are external facts which Mathlib does not
contain), or the Mathlib theorem. A Mathlib theorem whose module is compiled in the Mathlib used here
is checked by an `example`.

| Fact | Lean |
|---|---|
| 2.1 Fourier series on `ℤ⁴` | `Facts.Fourier.Stmt` (the whole fact: unitary `ℓ² → L²`, partial sums, inversion, density, `ℓ¹` series, convolution with `ι × ι` matrices); `Facts.Fourier.L1Stmt` (its form for real `ℓ¹` fields, a consequence); `Facts.LaplacianStmt` (`-Δ G_0 = 1`, integrability of `|h|^{-2}`); one circle in Mathlib: `orthonormal_fourier`, `tsum_sq_fourierCoeff` (checked) |
| 2.2(a),(b),(c) holomorphic functions of several variables | `Facts.Holo.CauchyStmt`, `.LimitStmt`, `.ShiftStmt`; one variable in Mathlib (checked below) |
| 2.3 preamble, (a),(b),(c) Gaussian vectors | the realization `m + Ag`: `Facts.Gauss.RealizeStmt`; mean and covariance: `integral_id_multivariateGaussian`, `covariance_eval_multivariateGaussian` (checked); the rest: `Facts.Gauss.MomentStmt` (with integrability), `.IbpStmt`, `.LimitStmt`, `.ModelIntegralStmt` |
| 2.4(a)-(h) measure theory | Mathlib names, checked below |
| 2.5(a),(b) Haar measure | `Facts.Haar.InvStmt`, `.PosStmt` (all finite products); Mathlib: `haarMeasure_unique`, `isOpenPosMeasure_of_mulLeftInvariant_of_compact` (checked) |
| 2.5(c) exponential chart | `Facts.Haar.ChartStmt` (dimension `N² - 1` and the data `HaarChart N`) |
| 2.6(a) unitary diagonalisation | `Facts.Calc.DiagStmt` |
| 2.6(b), (c), (e), (f) | Mathlib names below (checked) |
| 2.6(d) derivative of `exp` | `hasDerivAt_exp_smul_const`, `hasFDerivAt_exp_zero` (checked); `Facts.Calc.ExpDerivStmt` (the integral formula), `Facts.Calc.ExpDerivAllStmt` (the formula of order `j`) and `Facts.Calc.ExpBoundsStmt` (the derivative bounds; proved in the note) |
| Statement 2.8 (facts about `SU(N)`) | `Facts.SU.Stmt` |
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace YMFlow

namespace Facts

/-! ## Fact 2.1: Fourier series on `ℤ⁴`, in the form used for fields of `ℤ⁴` -/

/-- A consequence of Fact 2.1 (`Fourier.Stmt`, with `ι = Dir`) for absolutely summable real fields `A`
on the links of `ℤ⁴` (the components indexed by the directions), with `Â(k) = Σ_x A(x,·) e^{-ik·x}`
(`fourierField`) and the symbol `Ŷ(k) = Σ_z Y((0,i),(z,j)) e^{ik·z}` (`Kern.symbolK`): Plancherel,
inversion, and the convolution rule `(YA)^ = Ŷ Â` for a translation invariant kernel with bounded
absolute row sums. That it follows from `Fourier.Stmt` is expected, not proved. -/
def Fourier.L1Stmt : Prop :=
  ∀ A : Field ℤ ℝ, Summable (fun e => |A e|) →
    (∑' e, A e ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, ∑ i, ‖fourierField A k i‖ ^ 2) ∧
    (∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, fourierField A k e.2 * ewave k e.1).re) ∧
    ∀ Y : Kern, Y.TransInv → (∃ C : ℝ, ∀ e, Summable (fun f => |Y e f|) ∧ ∑' f, |Y e f| ≤ C) →
      ∀ k, fourierField (Y.act A) k = Y.symbolK k *ᵥ fourierField A k

/-- **Fact 2.1** (f:fourier, note:173-177), in full. Vector valued fields
`f ∈ ℓ²(ℤ⁴; ℂ^m)` are taken componentwise (a family `ι → FourierSeq`, `ι` finite); unitarity of the
componentwise map is that of the scalar map. With the normalised measure `(2π)^{-4}dk` on `[-π,π]⁴`
(`fourierMeasure`) and `f̂(k) = Σ_x f(x) e^{-ik·x}`:
* `FT : ℓ²(ℤ⁴) → L²` is unitary and onto, and `FT f` is the `L²` limit of the finite partial sums: the
  transforms of the truncations converge to `FT f`, and the transform of a finitely supported `f` is
  the finite sum;
* the inversion formula `f(x) = ∫ f̂(k) e^{ik·x} dk/(2π)⁴`, with an integrable integrand;
* the trigonometric polynomials are dense in `L²`;
* if `Σ_x |f(x)| < ∞`, the series converges absolutely at every `k` and uniformly in `k`, and its sum
  is `FT f` almost everywhere;
* for `ι × ι` complex matrices `K(x,x')` with `K(x+v,x'+v) = K(x,x')` and `sup_x Σ_{x'}|K(x,x')| < ∞`,
  the series `(Kf)(x) = Σ_{x'} K(x,x') f(x')` converges (absolutely) to a square summable field, and
  `(Kf)^(k) = K̂(k) f̂(k)` with `K̂(k) = Σ_z K(0,z) e^{ik·z}` (the sign of `Kern.symbolK`). -/
def Fourier.Stmt : Prop :=
  ∃ FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2,
    (∀ a : FourierSeq, Filter.Tendsto (fun s : Finset (Pt ℤ) => FT (∑ x ∈ s, lp.single 2 x (a x)))
      Filter.atTop (nhds (FT a))) ∧
    (∀ (a : FourierSeq) (s : Finset (Pt ℤ)), (∀ x ∉ s, a x = 0) →
      (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑ x ∈ s, a x * star (ewave k x)) ∧
    (∀ (a : FourierSeq) (x : Pt ℤ), Integrable (fun k => FT a k * ewave k x) fourierMeasure ∧
      a x = ∫ k, FT a k * ewave k x ∂fourierMeasure) ∧
    Dense {p : FourierL2 | ∃ (s : Finset (Pt ℤ)) (c : Pt ℤ → ℂ),
      (p : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑ x ∈ s, c x * star (ewave k x)} ∧
    (∀ a : FourierSeq, Summable (fun x => ‖a x‖) →
      (∀ k, Summable fun x => ‖a x * star (ewave k x)‖) ∧
      TendstoUniformly (fun s : Finset (Pt ℤ) => fun k => ∑ x ∈ s, a x * star (ewave k x))
        (fun k => ∑' x, a x * star (ewave k x)) Filter.atTop ∧
      (FT a : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => ∑' x, a x * star (ewave k x)) ∧
    ∀ (ι : Type) [Fintype ι] (Kx : Pt ℤ → Pt ℤ → Matrix ι ι ℂ),
      (∀ v x x', Kx (x + v) (x' + v) = Kx x x') →
      (∃ C : ℝ, ∀ x, Summable (fun x' => ∑ i, ∑ j, ‖Kx x x' i j‖) ∧
        ∑' x', ∑ i, ∑ j, ‖Kx x x' i j‖ ≤ C) →
      ∀ a : ι → FourierSeq, ∃ b : ι → FourierSeq,
        (∀ i x, HasSum (fun x' => ∑ j, Kx x x' i j * a j x') (b i x)) ∧
        ∀ i, (FT (b i) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
          fun k => ∑ j, (∑' z, Kx 0 z i j * ewave k z) * FT (a j) k

/-- The lattice Laplacian and its Green function (used in 4.10 for `G_0 = (-Δ)^{-1}`):
`-Δ G_0 = G_0(-Δ) = 1` as kernels, `|h|^{-2}` is integrable on `[-π,π]⁴`, and
`|h(k)|² = Σ_i 4 sin²(k_i/2) > 0` for `k ∈ [-π,π]⁴ \ {0}`. -/
def LaplacianStmt : Prop :=
  laplacianKern.comp G0kern = Kern.idK ∧ G0kern.comp laplacianKern = Kern.idK ∧
    IntegrableOn (fun k => (hsq k)⁻¹) kbox ∧
    ∀ k ∈ kbox, k ≠ 0 → 0 < hsq k ∧ hsq k = ∑ i, 4 * Real.sin (k i / 2) ^ 2

/-! ## Fact 2.2: holomorphic functions of several variables -/

/-- Holomorphic on a set of `ℂ^d` in the sense of Fact 2.2: continuous, and holomorphic in each
variable separately. -/
def IsSepHolo {d : ℕ} (f : (Fin d → ℂ) → ℂ) (U : Set (Fin d → ℂ)) : Prop :=
  ContinuousOn f U ∧ ∀ z ∈ U, ∀ i, DifferentiableAt ℂ (fun w => f (Function.update z i w)) (z i)

/-- The partial derivative `∂_i f`. -/
def pderiv {d : ℕ} (i : Fin d) (f : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ := fun z =>
  deriv (fun w => f (Function.update z i w)) (z i)

/-- `∂^γ f` for a multi-index `γ`. -/
def pderivMulti {d : ℕ} (γ : Fin d → ℕ) (f : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ :=
  (List.finRange d).foldr (fun i g => (pderiv i)^[γ i] g) f

/-- Fact 2.2(a), Cauchy's estimate on a polydisc. -/
def Holo.CauchyStmt : Prop :=
  ∀ (d : ℕ) (ρ : Fin d → ℝ) (w : Fin d → ℂ) (f : (Fin d → ℂ) → ℂ) (M : ℝ) (U : Set (Fin d → ℂ)),
    (∀ i, 0 < ρ i) → IsOpen U → {z | ∀ i, ‖z i - w i‖ ≤ ρ i} ⊆ U → IsSepHolo f U →
    (∀ z, (∀ i, ‖z i - w i‖ ≤ ρ i) → ‖f z‖ ≤ M) →
    ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ (∀ γ, IsSepHolo (pderivMulti γ f) U) ∧
      ∀ γ : Fin d → ℕ, ‖pderivMulti γ f w‖ ≤ (∏ i, ((γ i).factorial : ℝ)) * M * ∏ i, (ρ i)⁻¹ ^ γ i

/-- Fact 2.2(b), locally uniform limits. -/
def Holo.LimitStmt : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (fs : ℕ → (Fin d → ℂ) → ℂ) (g : (Fin d → ℂ) → ℂ),
    IsOpen U → (∀ n, IsSepHolo (fs n) U) → TendstoLocallyUniformlyOn fs g Filter.atTop U →
      IsSepHolo g U

/-- Fact 2.2(c), the shift of the contour in a strip, for functions on the strip which are `2π`-periodic
in each real part. The periodicity is assumed on the strip only (4.12 receives it
on the open strip from 4.11(d)). -/
def Holo.ShiftStmt : Prop :=
  ∀ (c : ℝ) (f : (Fin 4 → ℂ) → ℂ), 0 < c → IsSepHolo f {k | ∀ i, |(k i).im| < c} →
    (∀ k, (∀ i, |(k i).im| < c) → ∀ i, f (k + Pi.single i (2 * Real.pi : ℂ)) = f k) →
    ∀ a : Fin 4 → ℝ, (∀ i, |a i| < c) →
      ∫ k in kbox, f (fun i => (k i : ℂ) + (a i : ℂ) * Complex.I) = ∫ k in kbox, f (fun i => (k i : ℂ))

/-! ## Fact 2.3: Gaussian vectors -/

/-- Fact 2.3, the realization of the preamble: if `A Aᵀ = Γ` and `g` is a standard Gaussian vector (the
law `stdGaussian`, whose coordinates in an orthonormal basis are independent standard normal
variables, `stdGaussian_eq_map_pi_orthonormalBasis`), then `Z = m + A g` has the law `N(m, Γ)`
(`multivariateGaussian m Γ`); in particular this law depends only on `(m, Γ)` (
used for the Gaussian inputs of 4.15 and 4.19). -/
def Gauss.RealizeStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι) (A Γ : Matrix ι ι ℝ),
    A * A.transpose = Γ →
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => m + matCLM A z) = multivariateGaussian m Γ

/-- Fact 2.3(a), the moments not in Mathlib, for the law `N(m, Γ)` (`multivariateGaussian`) with a
positive semidefinite `Γ`: the moment generating function, the absolute moments, the centred
moments of order three and four, and the integrability of the exponential and of the absolute
moments (without it the integrals could be Mathlib's default `0`). (The mean and the covariance are `integral_id_multivariateGaussian`
and `covariance_eval_multivariateGaussian`.) -/
def Gauss.MomentStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ), Γ.PosSemidef →
    (∀ t : EuclideanSpace ℝ ι, ∫ x, Real.exp (inner ℝ t x) ∂(multivariateGaussian m Γ) =
      Real.exp (inner ℝ t m + (∑ i, ∑ j, t i * Γ i j * t j) / 2)) ∧
    (∀ (i : ι) (p : ℝ), 0 < p → ∫ x, |x i - m i| ^ p ∂(multivariateGaussian m Γ) =
      Γ i i ^ (p / 2) * ∫ y, |y| ^ p ∂(gaussianReal 0 1)) ∧
    (∀ i j k, ∫ x, (x i - m i) * (x j - m j) * (x k - m k) ∂(multivariateGaussian m Γ) = 0) ∧
    (∀ i j k l, ∫ x, (x i - m i) * (x j - m j) * (x k - m k) * (x l - m l) ∂(multivariateGaussian m Γ) =
      Γ i j * Γ k l + Γ i k * Γ j l + Γ i l * Γ j k) ∧
    (∀ t : EuclideanSpace ℝ ι, Integrable (fun x => Real.exp (inner ℝ t x)) (multivariateGaussian m Γ)) ∧
    ∀ (i : ι) (p : ℝ), 0 < p → Integrable (fun x => |x i - m i| ^ p) (multivariateGaussian m Γ) ∧
      Integrable (fun y : ℝ => |y| ^ p) (gaussianReal 0 1)

/-- Fact 2.3(b), Gaussian integration by parts, for `C¹` functions which grow at most polynomially
with their gradients. -/
def Gauss.IbpStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ), Γ.PosSemidef →
    ∀ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 f →
    (∃ (C : ℝ) (q : ℕ), ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ q ∧ ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ q) →
    ∀ i, ∫ x, (x i - m i) * f x ∂(multivariateGaussian m Γ) =
      ∑ j, Γ i j * ∫ x, fderiv ℝ f x (EuclideanSpace.single j 1) ∂(multivariateGaussian m Γ)

/-- The two scalar integrals used at note.tex:1002 (Statement 4.18):
`∫ e^{-tx² + iRx} dx = (π/t)^{1/2} e^{-R²/(4t)}` and `∫ x² e^{-tx²} dx = π^{1/2}/(2t^{3/2})`, `t > 0`. -/
def Gauss.ModelIntegralStmt : Prop :=
  (∀ t R : ℝ, 0 < t →
    (∫ x : ℝ, Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2 + Complex.I * (R : ℂ) * x)) =
      (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-(R ^ 2 / (4 * t) : ℝ))) ∧
  ∀ t : ℝ, 0 < t → (∫ x : ℝ, x ^ 2 * Real.exp (-t * x ^ 2)) = Real.sqrt Real.pi / (2 * t ^ (3 / 2 : ℝ))

/-- Fact 2.3(c): an `L²` limit of centred Gaussian vectors is a centred Gaussian vector, and the
covariances converge. -/
def Gauss.LimitStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → Ω → EuclideanSpace ℝ ι) (Z' : Ω → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι ι ℝ),
    (∀ n, (Γ n).PosSemidef ∧ Measurable (Z n) ∧ P.map (Z n) = multivariateGaussian 0 (Γ n)) →
    Measurable Z' → Filter.Tendsto (fun n => eLpNorm (fun ω => Z n ω - Z' ω) 2 P) Filter.atTop (nhds 0) →
    let Γ' : Matrix ι ι ℝ := fun i j => ∫ ω, Z' ω i * Z' ω j ∂P
    (∀ i j, Filter.Tendsto (fun n => Γ n i j) Filter.atTop (nhds (Γ' i j))) ∧
      Γ'.PosSemidef ∧ P.map Z' = multivariateGaussian 0 Γ'

/-! ## Fact 2.5: Haar measure, and the exponential chart -/

variable (N : ℕ)

/-- Fact 2.5(a): Haar measure is invariant under left and right multiplication and under inversion. -/
def Haar.InvStmt : Prop :=
  (∀ g : SU N, (haarSU N).map (g * ·) = haarSU N) ∧ (∀ g : SU N, (haarSU N).map (· * g) = haarSU N) ∧
    (haarSU N).map (·⁻¹) = haarSU N

/-- Fact 2.5(b): the product Haar measure on `SU(N)^I`, for every finite set `I` (the links of a torus,
or the links of a finite cylinder), charges every nonempty open set, and two continuous
nonnegative densities of the same measure are equal. -/
def Haar.PosStmt : Prop :=
  ∀ (I : Type) [Fintype I],
    (Measure.pi fun _ : I => haarSU N).IsOpenPosMeasure ∧
    ∀ ρ₁ ρ₂ : (I → SU N) → ℝ, Continuous ρ₁ → Continuous ρ₂ → (∀ U, 0 ≤ ρ₁ U) → (∀ U, 0 ≤ ρ₂ U) →
      (Measure.pi fun _ : I => haarSU N).withDensity (fun U => ENNReal.ofReal (ρ₁ U)) =
        (Measure.pi fun _ : I => haarSU N).withDensity (fun U => ENNReal.ofReal (ρ₂ U)) → ρ₁ = ρ₂

/-- Fact 2.5(c), the Haar measure in the exponential chart: `su(N)` has the real dimension `N² - 1`, and
the data `HaarChart N` exist (a radius `r₀`, a `C^∞` positive density `J`, a `C^∞` inverse of `exp`
on the open image of the ball, the change of variables and the bounds on `|X| ≤ r₀/2`). -/
def Haar.ChartStmt : Prop :=
  Module.finrank ℝ (Lie N) = N ^ 2 - 1 ∧ Nonempty (HaarChart N)

/-! ## Fact 2.6: matrices and calculus -/

/-- Fact 2.6(a): every unitary matrix is `W diag(e^{iθ_j}) W⁻¹` with `W` unitary. -/
def Calc.DiagStmt : Prop :=
  ∀ V ∈ unitary (Matrix (Fin N) (Fin N) ℂ), ∃ W ∈ unitary (Matrix (Fin N) (Fin N) ℂ), ∃ θ : Fin N → ℝ,
    V = W * Matrix.diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * star W

/-- Fact 2.6(d), the formula `D exp(X)[Y] = ∫_0^1 e^{(1-t)X} Y e^{tX} dt` for complex matrices,
entrywise (proved in the note, %BEGIN expderiv). -/
def Calc.ExpDerivStmt : Prop :=
  ∀ (X Y : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N),
    HasDerivAt (fun t : ℝ => NormedSpace.exp (X + t • Y) i j)
      (∫ s in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X)) i j) 0

open scoped Matrix.Norms.Frobenius in
/-- The consequences of Fact 2.6(d) used in 6.4(e): the first derivative formula, and
for every `j ≥ 1` the bound `(N^{1/2}s)^j` on the `j`-th derivative of `B ↦ exp(sB)` in unit directions
of `su(N)` (Frobenius norm of the matrix, which is at least the operator norm of the note), and a
constant `C(N,j)` with `|D^j_t log(exp(s(A+t)) exp(-sA))|_{t=0} ≤ C s^j` for `0 < s ≤ 1`. -/
def Calc.ExpBoundsStmt : Prop :=
  Calc.ExpDerivStmt N ∧
  ∀ j : ℕ, 1 ≤ j →
    (∀ s : ℝ, 0 < s → ∀ A : Lie N,
      ContDiffAt ℝ j (fun B : Lie N => (expSU (s • B) : Matrix (Fin N) (Fin N) ℂ)) A ∧
      ∀ Xs : Fin j → Lie N, (∀ i, ‖Xs i‖ ≤ 1) →
        ‖iteratedFDeriv ℝ j (fun B : Lie N => (expSU (s • B) : Matrix (Fin N) (Fin N) ℂ)) A Xs‖ ≤
          (Real.sqrt N * s) ^ j) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ j (fun t : Lie N => logSU (expSU (s • (A + t)) * expSU (-(s • A)))) 0 ∧
      ‖iteratedFDeriv ℝ j (fun t : Lie N => logSU (expSU (s • (A + t)) * expSU (-(s • A)))) 0‖ ≤
        C * s ^ j

open scoped Matrix.Norms.Frobenius in
/-- Fact 2.6(d), the formula for the derivative of order `j ≥ 1` of `exp` on complex matrices:
`D^j exp(X)[Y_1, …, Y_j]` is the sum over the permutations `σ` of the integrals over the
simplex `{t_1, …, t_j ≥ 0, Σ t_i ≤ 1}` (Lebesgue measure, total mass `1/j!`; `t_0 = 1 - Σ t_i`) of
`e^{t_0 X} Y_{σ(1)} e^{t_1 X} ⋯ Y_{σ(j)} e^{t_j X}` (proved in the note, %BEGIN expderiv). The
derivative is taken for the Frobenius norm; on the finite-dimensional space of matrices it does not
depend on the norm. -/
def Calc.ExpDerivAllStmt : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (X : Matrix (Fin N) (Fin N) ℂ) (Y : Fin j → Matrix (Fin N) (Fin N) ℂ),
    iteratedFDeriv ℝ j (fun Z : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp Z) X Y =
      ∑ σ : Equiv.Perm (Fin j),
        ∫ t : Fin j → ℝ in {t | (∀ i, 0 ≤ t i) ∧ (∑ i, t i) ≤ 1},
          NormedSpace.exp ((1 - ∑ i, t i) • X) *
            (List.ofFn fun i : Fin j => Y (σ i) * NormedSpace.exp (t i • X)).prod

/-- **Statement 2.8** (s:facts, note:294-302), the facts about `SU(N)`: the three
inequalities of `|·|` (product, conjugation, inverse), `|exp A| ≤ |A|`, a logarithm `A` with
`exp A = V` and `|A| ≤ C|V|` for every `V`, a radius `c₁` with `LogRadius` (the `C^∞` local inverse),
and the small balls: `Haar(exp(B_r(A))) ≥ c r^{N²-1}` for `|A| ≤ c`, `0 < r ≤ c`, and
`Haar{|V| ≤ r} ≥ c r^{N²-1}` for `0 < r ≤ 2`. -/
def SU.Stmt : Prop :=
  2 ≤ N →
  (∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W) ∧
  (∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) ∧
  (∀ V : SU N, absSU V⁻¹ = absSU V) ∧
  (∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ C * absSU V) ∧
  (∃ c₁ : ℝ, LogRadius N c₁) ∧
  ∃ c : ℝ, 0 < c ∧
    (∀ (A : Lie N) (r : ℝ), ‖A‖ ≤ c → 0 < r → r ≤ c →
      ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) ≤ haarSU N (expSU '' Metric.ball A r)) ∧
    ∀ r : ℝ, 0 < r → r ≤ 2 → ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r}

end Facts

/-! ## Mathlib theorems used as stated (checked: their modules are compiled here) -/

-- Fact 2.1 (density of the trigonometric polynomials on `𝕋⁴` via Stone–Weierstrass)
example := @ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
-- Fact 2.2 (one variable): Cauchy–Goursat on a rectangle
example := @Complex.integral_boundary_rect_eq_zero_of_differentiableOn
-- Fact 2.3: the complex Gaussian integral of `Gauss.ModelIntegralStmt`, Gaussian moments
example := @integral_cexp_quadratic
example := @integrable_rpow_mul_exp_neg_mul_sq
-- Fact 2.3: scalar Gaussian, multivariate mean and covariance, characteristic functions
example := @ProbabilityTheory.integral_id_gaussianReal
example := @ProbabilityTheory.mgf_gaussianReal
example := @ProbabilityTheory.integral_id_multivariateGaussian
example := @ProbabilityTheory.covariance_eval_multivariateGaussian
example := @ProbabilityTheory.charFun_multivariateGaussian
example := @MeasureTheory.Measure.ext_of_charFun
example := @MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
-- Fact 2.4(a) Fubini–Tonelli
example := @MeasureTheory.lintegral_prod
example := @MeasureTheory.integral_prod
example := @Measurable.lintegral_prod_right'
-- Fact 2.4(b) differentiation under the integral
example := @hasDerivAt_integral_of_dominated_loc_of_deriv_le
-- Fact 2.4(c) Markov (for the extended expectation, and for an integrable variable), Borel–Cantelli
example := @MeasureTheory.meas_ge_le_lintegral_div
example := @MeasureTheory.mul_meas_ge_le_integral_of_nonneg
example := @MeasureTheory.measure_limsup_atTop_eq_zero
-- Fact 2.4(d) uniqueness of finite measures on a metric space
example := @MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
-- Fact 2.4(g) entropy
example := @Real.log_le_sub_one_of_pos
-- Fact 2.4(h) finite products: uniqueness on boxes, the measure of a box, independence of coordinates
example := @MeasureTheory.Measure.pi_eq
example := @MeasureTheory.Measure.pi_pi
example := @ProbabilityTheory.iIndepFun_pi
-- Fact 2.5(a),(b)
example := @MeasureTheory.Measure.haarMeasure_unique
example := @MeasureTheory.isOpenPosMeasure_of_mulLeftInvariant_of_compact
-- Fact 2.6(b) Neumann series in a complete normed ring (not the division-ring lemma
-- `hasSum_geometric_of_norm_lt_one`)
example := @hasSum_geom_series_inverse
example := @isUnit_one_sub_of_norm_lt_one
example := @tsum_geometric_le_of_norm_lt_one
-- Fact 2.6(d) derivative of `exp`
example := @hasDerivAt_exp_smul_const
example := @hasFDerivAt_exp_zero
-- Fact 2.6(e) inverse function theorem
example := @HasStrictFDerivAt.toOpenPartialHomeomorph
-- Fact 2.6(f) Taylor
example := @taylor_mean_remainder_bound

-- Fact 2.1: one circle, density of continuous functions in `L^p`
example := @orthonormal_fourier
example := @tsum_sq_fourierCoeff
example := @ContinuousMap.toLp_denseRange
-- Fact 2.2 (one variable): Cauchy estimate, locally uniform limits
example := @Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
example := @TendstoLocallyUniformlyOn.differentiableOn
-- Fact 2.4(e) approximation by bounded continuous functions, 2.4(f) Arzelà–Ascoli
example := @MeasureTheory.Integrable.exists_boundedContinuous_integral_sub_le
example := @BoundedContinuousFunction.arzela_ascoli
-- Fact 2.6(a) commuting symmetric operators, 2.6(c) chain rule bound, 2.6(e) smooth local inverse
example := @LinearMap.IsSymmetric.directSum_isInternal_of_commute
example := @norm_iteratedFDeriv_comp_le
example := @ContDiffAt.to_localInverse

end YMFlow
