module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The critical dynamics: Theorems F, G, H and A.1

Armstrong and Loher, *The long-range φ⁴ model just below its critical dimension*, 23 December 2026.

* **Theorem F**, the critical dynamics (`paper/phi44eps.tex`, line 357): `TheoremF`, copied from `Phi44Eps.CriticalDynamics.Stmt`.
* **Theorem G**, the dynamic exponent (`paper/phi44eps.tex`, line 384): `TheoremG`, copied from `Phi44Eps.DynamicExponentExists.Stmt`.
* **Theorem H**, the value of the exponent (`paper/phi44eps.tex`, line 397): `TheoremH`, copied from `Phi44Eps.DynamicExponentValue.Stmt`.
* **Theorem A.1**, the exponents of the heat-bath dynamics (`paper/phi44eps.tex`, line 9355): `TheoremA1`, copied from `Phi44Eps.HeatBathExponents.Stmt`.

This file defines the critical field, the Langevin dynamics on `ℤ³` and on tori, the mobility and the relaxation length, the dynamic exponent, the
number `γ₂`, and the heat-bath dynamics of the critical Ising model.
Every definition and its docstring are copied word for word from the library, except that the lemma `inv_mul_le_one'`, private there, is public here. The module is
named above each part; "the header of this file" in a docstring means the header of that module. Lines are those of `paper/phi44eps.tex`. Names of `Phi44Eps` in the
comments refer to the library. The last theorem states the results; its proof is in `Solution.lean`.

Notes.
* *Rule J*: a limit, integral or sum is a number in Lean even where it does not converge. A statement that reads one asserts the condition that makes it the
  paper's object: `CriticalObjectsWellDefined` and the like.
* `susceptibility` sums `ENNReal.ofReal (E[φ(0)φ(x)])`. The terms are nonnegative by Griffiths' inequality, so nothing is cut off and this is the paper's `χ`.
* Theorem A.1 is about the critical limits of the responses on tori, as in the paper (line 9353). A heat-bath process on `ℤ³` is not asserted.
-/

@[expose] public section

namespace Phi44EpsComparator.Dynamics

/-! ## The lattice

Copied from `Phi44Eps.Defs.Lattice`. -/

section

/-- The lattice `ℤ³`. -/
abbrev Site := Fin 3 → ℤ

/-- A real field (spin configuration or source) on `ℤ³`. -/
abbrev Field := Site → ℝ

/-- For `N > 0`, the sites of the discrete torus of side `N`, `(ℤ/Nℤ)³`. -/
abbrev TorusSite (N : ℕ) := Fin 3 → ZMod N

/-- For `N > 0`, a real field on the discrete torus of side `N`. -/
abbrev TorusField (N : ℕ) := TorusSite N → ℝ

end

/-! ## Joint cumulants and the signed cumulants `V_n`

Copied from `Phi44Eps.Defs.Core.Cumulant`. -/

section

open MeasureTheory Finset

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The joint cumulant of the family `F` under `μ`: `∑_π (-1)^{|π|-1} (|π|-1)! ∏_{Q ∈ π} ∫ ∏_{i ∈ Q} F_i dμ`, over the partitions `π` of the index set. -/
noncomputable def jointCumulant (μ : Measure Ω) (F : ι → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset ι),
    (-1 : ℝ) ^ (#π.parts - 1) * (#π.parts - 1).factorial * ∏ Q ∈ π.parts, ∫ ω, ∏ i ∈ Q, F i ω ∂μ

/-- The signed cumulant `V_n(x₁,…,x_{2n}) = (-1)^{n-1} cum(φ(x₁),…,φ(x_{2n}))` (e.Vn, line 226) of the field with the law `μ`, for a family of sites indexed by any
finite type with `2n` elements, `n ≥ 1`. The index type is arbitrary because the paper also uses `V` of families such as `B ∪ {a}` with `B ⊂ {1,…,2n}` (line 1706). -/
noncomputable def signedCumulant (μ : Measure (X → ℝ)) (x : ι → X) : ℝ :=
  (-1 : ℝ) ^ (Fintype.card ι / 2 - 1) * jointCumulant μ fun i φ => φ (x i)

/-- For `n ≥ 1`: families of `m` sites whose first point is the origin, `(0, x₂, …, x_m)`. A sum `∑_{x₂,…,x_m} F(0,x₂,…,x_m)` of the paper is the sum of `F` over this
type. -/
abbrev PinnedFamily (X : Type*) [Zero X] (m : ℕ) := {x : Fin m → X // ∀ i, i.val = 0 → x i = 0}

end

/-! ## The kernels of the paper

Copied from `Phi44Eps.Defs.Core.Kernels`. -/

noncomputable section

open MeasureTheory

/-! ### Norms, momenta, representatives -/

/-- The Euclidean space `ℝ³`, for momenta, rescaled points and test functions. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The box `[-n, n]³ ∩ ℤ³` (the paper's `𝒬_n`, line 355). -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The projection of `ℤ³` to the torus of side `N`. -/
def torusProj (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

/-- For `N > 0`, the representative of a site of the torus in the cube `[-N/2, N/2)³` (lines 761, 5457). Mathlib's `valMinAbs` is the representative in
`(-N/2, N/2]`, hence the two signs. -/
def torusRep {N : ℕ} (x : TorusSite N) : Site := fun k => -(-(x k)).valMinAbs

/-- `p·x = ∑ₖ pₖ xₖ` for a momentum and a site. -/
def momentumDot (p : Space) (x : Site) : ℝ := ∑ k, p k * (x k : ℝ)

/-- The Brillouin zone `[-π, π]³` (lines 145–149). -/
def brillouinZone : Set Space := {p | ∀ k, p k ∈ Set.Icc (-Real.pi) Real.pi}

/-! ### Functions of the Laplacian -/

/-- The exponent `α = (3 + ε)/2` (line 145). -/
def alphaExp (ε : ℝ) : ℝ := (3 + ε) / 2

/-- The symbol `2 ∑ₖ (1 - cos pₖ)` of `-Δ` (lines 145–149). -/
def lapSymbol (p : Space) : ℝ := 2 * ∑ k, (1 - Real.cos (p k))

/-- The symbol `ω(p) = (2 ∑ₖ (1 - cos pₖ))^{α/2}` of `A` (e.symbol, lines 145–149). -/
def latticeSymbol (ε : ℝ) (p : Space) : ℝ := lapSymbol p ^ (alphaExp ε / 2)

/-- The kernel `F(-Δ)(0,x) = (2π)⁻³ ∫_{[-π,π]³} F(ω₀(p)) cos(p·x) dp` of a function of the Laplacian of `ℤ³`. -/
def laplaceKernel (F : ℝ → ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, F (lapSymbol p) * Real.cos (momentumDot p x)

/-- For `N > 0`, the momentum `2πk/N` of the torus of side `N`. -/
def torusMomentum {N : ℕ} (k : TorusSite N) : Space := WithLp.toLp 2 fun i => 2 * Real.pi * ((k i).val : ℝ) / N

/-- For `N > 0`, the kernel `F(-Δ)(0,x) = N⁻³ ∑ₖ F(ω₀(2πk/N)) cos(2πk·x/N)` of a function of the Laplacian of the torus of side `N`. -/
def torusLaplaceKernel (N : ℕ) [NeZero N] (F : ℝ → ℝ) (x : TorusSite N) : ℝ :=
  (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, F (lapSymbol (torusMomentum k)) * Real.cos (momentumDot (torusMomentum k) (torusRep x))

/-! ### The kernels on `ℤ³` -/

/-- The heat kernel `p_t(x)`, the kernel of `e^{tΔ}` (line 171). -/
def heatKernel (t : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => Real.exp (-t * s)) x

/-- The kernel `A(x) = A(0,x)` of `A = (-Δ)^{α/2}`, the convolution operator with the symbol `ω` (lines 146–154). -/
def kineticKernel (ε : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => s ^ (alphaExp ε / 2)) x

/-- The constant `c_α = (α/2)/Γ(1 - α/2)` (e.subordination, line 173). -/
def subordConst (ε : ℝ) : ℝ := (alphaExp ε / 2) / Real.Gamma (1 - alphaExp ε / 2)

/-- For `R > 0`, the kernel `D_R(x) = c_α ∫_{R²}^∞ p_t(x) t^{-1-α/2} dt` of `D_R` (e.DR, line 179). -/
def cutKernel (ε R : ℝ) (x : Site) : ℝ :=
  subordConst ε * ∫ t in Set.Ioi (R ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2)

/-! ### The kernels on the torus -/

section Torus

variable (N : ℕ) [NeZero N]

/-- The kernel of `A = (-Δ)^{α/2}` on the torus (lines 761, 5453). -/
def torusKineticKernel (ε : ℝ) (x : TorusSite N) : ℝ := torusLaplaceKernel N (fun s => s ^ (alphaExp ε / 2)) x

end Torus

end

/-! ## Finite ferromagnets

Copied from `Phi44Eps.Defs.Core.Ferromagnet`. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

section General

variable {X : Type*} [Fintype X]

/-- The single-spin measure: `exp(-g x⁴/4) dx` if `g < ∞`, and `δ_{√b} + δ_{-√b}` if `g = ∞` (lines 160–162, 744–749). -/
def singleSpin (g : ℝ≥0∞) (b : ℝ) : Measure ℝ :=
  open Classical in
  if g = ⊤ then Measure.dirac (√b) + Measure.dirac (-√b)
  else volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * x ^ 4)))

/-- The exponent `½⟨φ,Jφ⟩ + ⟨h,φ⟩`. -/
def ferroExponent (J : Matrix X X ℝ) (h φ : X → ℝ) : ℝ := (∑ x, ∑ y, J x y * φ x * φ y) / 2 + ∑ x, h x * φ x

/-- The finite ferromagnet before normalisation (e.ferro.law, line 744). -/
def ferroMeasure (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : Measure (X → ℝ) :=
  (Measure.pi fun _ => singleSpin g b).withDensity fun φ => ENNReal.ofReal (Real.exp (ferroExponent J h φ))

/-- The total mass of `ferroMeasure`, the partition function. For `g = ∞` and the matrices of the paper see the end of the header of this file. -/
def ferroPartition (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ℝ≥0∞ := ferroMeasure g b J h Set.univ

/-- The law of the finite ferromagnet with the matrix `J` and the field `h` (e.ferro.law, line 744). -/
def ferroLaw (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : Measure (X → ℝ) :=
  (ferroPartition g b J h)⁻¹ • ferroMeasure g b J h

end General

/-! ### The interaction of the paper, in finite sets and on tori -/

/-- The kernel `-(A + lam + D)(x)` of the interaction matrix (e.ferro.JR, line 751). -/
def interactionKernel (ε lam : ℝ) (D : Site → ℝ) (x : Site) : ℝ := -(kineticKernel ε x + (if x = 0 then lam else 0) + D x)

/-- The restriction to the finite set `Λ` of the matrix with the entries `J(x - y)` (line 759). -/
def kernelMatrix (J : Site → ℝ) (Λ : Finset Site) : Matrix Λ Λ ℝ := fun x y => J (x.1 - y.1)

/-- The free law in the finite set `Λ` with the interaction kernel `J` (line 759) and the source `h`, a law on `Λ → ℝ`. -/
def finiteLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) : Measure (Λ → ℝ) :=
  ferroLaw g b (kernelMatrix J Λ) fun x => h x

/-- The field that is `φ` on `Λ` and zero outside. -/
def extendZero (Λ : Finset Site) (φ : Λ → ℝ) : Field := fun x => if hx : x ∈ Λ then φ ⟨x, hx⟩ else 0

/-- The free law in `Λ` as a law of fields on `ℤ³`, with zero exterior spins (line 164). -/
def boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) : Measure Field :=
  (finiteLaw g b J Λ h).map (extendZero Λ)

section Torus

variable (N : ℕ) [NeZero N]

/-- The matrix `-(A + lam + D)` on the torus of side `N`, for a kernel `D` on the torus (lines 751, 761). -/
def torusMatrix (ε lam : ℝ) (D : TorusSite N → ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ :=
  fun x y => -(torusKineticKernel N ε (x - y) + (if x = y then lam else 0) + D (x - y))

/-- The law on the torus of side `N` with the mass `lam` (`b = -lam` if `g = ∞`), the source `h` and the additional energy `½⟨φ,Dφ⟩` (lines 761, 5455):
`D = torusCutKernel N ε R` is `E_{R,h}`, `D = 0` the law without cutoff. -/
def torusLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : TorusSite N → ℝ) (h : TorusField N) : Measure (TorusField N) :=
  ferroLaw g (-lam) (torusMatrix N ε lam D) h

end Torus

/-! ### Checks -/

theorem inv_mul_le_one' (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  rw [ENNReal.inv_mul_cancel h0 ht]

/-- The normalised measure has total mass at most one, so it is always a finite measure. -/
instance ferroLaw_isFiniteMeasure {X : Type*} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    IsFiniteMeasure (ferroLaw g b J h) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  rw [ferroLaw, Measure.smul_apply, smul_eq_mul]
  exact inv_mul_le_one' _

instance boxLaw_isFiniteMeasure (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) :
    IsFiniteMeasure (boxLaw g b J Λ h) := by
  unfold boxLaw finiteLaw
  infer_instance

end

/-! ## The free state, the laws `E_{R,h}` on `ℤ³`, the susceptibility and the critical point

Copied from `Phi44Eps.Defs.Core.FreeState`. -/

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

/-! ### Means, covariances and pairings of a law of fields -/

section Law

variable {X : Type*}

/-- `x ↦ E[φ(0)φ(x)]`: `G_R(x)` for the law `E_R` (line 210). -/
def twoPoint [Zero X] (μ : Measure (X → ℝ)) (x : X) : ℝ := ∫ φ, φ 0 * φ x ∂μ

/-- `⟨f,φ⟩ = ∑ₓ f(x)φ(x)`. It is a finite sum if `f` has finite support or `X` is finite; otherwise a statement that reads it asserts summability. -/
def fieldPairing (f φ : X → ℝ) : ℝ := ∑' x, f x * φ x

end Law

/-! ### Local convergence -/

/-- The spins of `φ` in the finite set `s`. -/
def restrictTo (s : Finset Site) (φ : Field) : s → ℝ := fun x => φ x

/-- `F` grows at most exponentially. This contains all polynomials and all exponentials of linear functions. -/
def ExpBounded {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) : Prop := ∃ C : ℝ, ∀ z, |F z| ≤ C * Real.exp (C * ∑ i, |z i|)

/-- The laws `μ i` converge to `ν` locally, with all moments and exponential moments: for every continuous function `F` of finitely many spins that grows at most
exponentially, `F` is integrable under `ν` and eventually under `μ i`, and its means converge (lines 983, 1058–1060). -/
def ConvergesLocally {ι : Type*} (μ : ι → Measure Field) (l : Filter ι) (ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F →
    Integrable (fun φ => F (restrictTo s φ)) ν ∧ (∀ᶠ i in l, Integrable (fun φ => F (restrictTo s φ)) (μ i)) ∧
      Tendsto (fun i => ∫ φ, F (restrictTo s φ) ∂μ i) l (𝓝 (∫ φ, F (restrictTo s φ) ∂ν))

/-! ### The free state -/

/-- The free law in the box `[-n,n]³` as an element of `FiniteMeasure Field`, which carries the topology of weak convergence. -/
def boxLawFinite (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) (n : ℕ) : FiniteMeasure Field :=
  ⟨boxLaw g b J (box n) h, inferInstance⟩

/-- The free state with the interaction kernel `J` and the source `h`: the limit of the free laws in boxes (lines 164, 983, 1058–1060). -/
def freeState (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) : Measure Field :=
  ((limUnder atTop (boxLawFinite g b J h) : FiniteMeasure Field) : Measure Field)

/-- `ν` is a probability measure to which the free laws in boxes converge locally, with all moments and exponential moments. -/
def IsFreeState (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) (ν : Measure Field) : Prop :=
  IsProbabilityMeasure ν ∧ ConvergesLocally (fun n => boxLaw g b J (box n) h) atTop ν

/-- The free state exists: the box laws converge to `freeState g b J h`. -/
def FreeStateExists (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) : Prop := IsFreeState g b J h (freeState g b J h)

/-! ### The laws of the paper on `ℤ³` -/

/-- The law on `ℤ³` with the mass `lam` (`b = -lam` if `g = ∞`), the source `h` and the additional energy `½⟨φ,Dφ⟩` (e.posterior, line 186; line 754). -/
def latticeLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : Field) : Measure Field :=
  freeState g (-lam) (interactionKernel ε lam D) h

/-- The free state defining `latticeLaw ε g lam D h` exists. -/
def LatticeLawExists (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : Field) : Prop :=
  FreeStateExists g (-lam) (interactionKernel ε lam D) h

/-- The law `E_{R,h}` on `ℤ³`, for `0 < R < ∞` (line 190). -/
abbrev cutLaw (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : Field) : Measure Field := latticeLaw ε g lam (cutKernel ε R) h

/-- The susceptibility `∑ₓ E[φ(0)φ(x)]` of `latticeLaw ε g lam D 0`, in `ℝ≥0∞`: `χ(λ)` for `D = 0` (e.chi, lines 159–163). -/
def susceptibility (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) : ℝ≥0∞ := ∑' x : Site, ENNReal.ofReal (twoPoint (latticeLaw ε g lam D 0) x)

/-- The susceptibility `χ_R = ∑ₓ G_R(x)` (line 210), in `ℝ≥0∞`. -/
abbrev cutSusceptibility (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ≥0∞ := susceptibility ε g lam (cutKernel ε R)

/-- The critical mass `λ_c = inf {λ : χ(λ) < ∞}` (line 164); for `g = ∞` it is `-b_c`. In Lean the infimum of an empty set or of a set that is not bounded below is `0`. So the number
is the paper's if the set is nonempty and bounded below (Proposition `p.ferro.crit`, line 1108), which Theorem A asserts: `χ(λ) < ∞` exactly for `λ > λ_c`. For `g = ⊤` the
masses `λ ≥ 0` are not in the paper; there the field is `0`, `χ = 0`, and this equivalence holds because `λ_c < 0`. -/
def criticalMass (ε : ℝ) (g : ℝ≥0∞) : ℝ := sInf {lam : ℝ | susceptibility ε g lam 0 < ⊤}

/-- The critical field: the free state at `λ_c`, or at `b_c` (line 164). -/
def criticalLaw (ε : ℝ) (g : ℝ≥0∞) : Measure Field := latticeLaw ε g (criticalMass ε g) 0 0

/-- The law `E_{R,h}` of the critical field, for `0 < R < ∞`. -/
abbrev criticalCutLaw (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (h : Field) : Measure Field := cutLaw ε g (criticalMass ε g) R h

end

/-! ## The conditions of rule J for the critical field, and block spins

Copied from `Phi44Eps.Defs.P1a.Critical`. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

/-- The conditions under which `criticalMass ε g`, `criticalLaw ε g`, the running quantities of the critical field and `greenKernel ε` are the paper's objects. -/
structure CriticalObjectsWellDefined (ε : ℝ) (g : ℝ≥0∞) : Prop where
  /-- For the Ising model `b_c = -λ_c > 0`: the critical point is one of the paper's parameters. -/
  criticalIsingMass : g = ⊤ → criticalMass ε g < 0
  /-- The infimum in `criticalMass` is that of a nonempty set which is bounded below. -/
  criticalMass_nonempty : {lam : ℝ | susceptibility ε g lam 0 < ⊤}.Nonempty
  criticalMass_bddBelow : BddBelow {lam : ℝ | susceptibility ε g lam 0 < ⊤}
  /-- The free state without cutoff exists at every admissible mass, with all moments and exponential moments (line 983). -/
  latticeLawExists : ∀ lam : ℝ, (g = ⊤ → lam < 0) → LatticeLawExists ε g lam 0 0
  /-- The free state with the cutoff `R` exists at every admissible mass. -/
  cutLawExists : ∀ lam R : ℝ, (g = ⊤ → lam < 0) → 0 < R → LatticeLawExists ε g lam (cutKernel ε R) 0
  /-- `χ(λ) < ∞` exactly for `λ > λ_c`. -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, (g = ⊤ → lam < 0) → (susceptibility ε g lam 0 < ⊤ ↔ criticalMass ε g < lam)
  /-- `0 < χ_R < ∞` at the critical point, for `0 < R < ∞`. -/
  cutSusceptibility_pos : ∀ R : ℝ, 0 < R → 0 < cutSusceptibility ε g (criticalMass ε g) R
  cutSusceptibility_lt_top : ∀ R : ℝ, 0 < R → cutSusceptibility ε g (criticalMass ε g) R < ⊤
  /-- The series of the cumulants that define `g_R` and `μ_{n,R}` at the critical point converge absolutely. -/
  summable_cumulants : ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n →
    Summable fun x : PinnedFamily Site (2 * n) => signedCumulant (criticalCutLaw ε g R 0) x.1
  /-- `1/ω` is integrable, so `greenKernel ε` is the Green function. -/
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol ε p)⁻¹) brillouinZone

end

/-! ## White noise on `[0,∞) × X` as independent Brownian motions (paper, Theorem F, lines 357–363)

Copied from `Phi44Eps.Defs.P1b.Noise`. -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- `W` is a white noise on `[0,∞) × X`, integrated in time (line 357): the processes `W x`, `x ∈ X`, are independent standard
Brownian motions, and `W x t = ξ([0,t] × {x})`. -/
structure IsSiteNoise (W : X → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ x, IsBrownianReal (W x) P
  indep : iIndepFun (fun x ω t => W x t ω) P

/-- The noise as one random element `ω ↦ (x ↦ t ↦ W x t ω)`. "Independent of the noise" (line 357) means independent of it. -/
def noisePath (W : X → ℝ≥0 → Ω → ℝ) (ω : Ω) : X → ℝ≥0 → ℝ :=
  fun x t => W x t ω

end

/-! ## Processes in continuous time: stationarity, reversibility, laws of paths, time correlations

Copied from `Phi44Eps.Defs.P1b.Process`. -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

section General

variable {E : Type*} [MeasurableSpace E]

/-- The process `φ` is stationary (line 364): its values are random elements of `E`, and its finite-dimensional laws do not
change under shifts of the time. -/
structure IsStationaryProcess (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (φ t) P
  map_shift : ∀ (s : ℝ≥0) (n : ℕ) (t : Fin n → ℝ≥0),
    P.map (fun ω i => φ (t i + s) ω) = P.map (fun ω i => φ (t i) ω)

/-- The process `φ` is reversible (line 364): on every interval `[0,T]` the process `t ↦ φ (T − t)` has the same
finite-dimensional laws as `φ`. -/
structure IsReversibleProcess (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (φ t) P
  map_reverse : ∀ (T : ℝ≥0) (n : ℕ) (t : Fin n → ℝ≥0), (∀ i, t i ≤ T) →
    P.map (fun ω i => φ (T - t i) ω) = P.map (fun ω i => φ (t i) ω)

/-- `Q` is the law of the paths of the process `φ` on the space of continuous functions `[0,∞) → E` with locally uniform
convergence: `φ` has almost surely the paths of a random element of this space with the law `Q`. -/
def HasPathLaw [TopologicalSpace E] (φ : ℝ≥0 → Ω → E) (P : Measure Ω) (Q : Measure C(ℝ≥0, E)) : Prop :=
  ∃ Z : Ω → C(ℝ≥0, E), HasLaw Z Q P ∧ ∀ᵐ ω ∂P, ∀ t, Z ω t = φ t ω

end General

variable {X : Type*}

/-- The time correlation `𝔼[F(φ(0)) G(φ(t))]` of two functions of the field (lines 366, 379, 5687). -/
noncomputable def observableCorr (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (F G : (X → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, F (φ 0 ω) * G (φ t.toNNReal ω) ∂P

end

/-! ## The Langevin equation for a general interaction (paper, e.langevin, line 361, and Section 15.5, lines 5661–5713)

Copied from `Phi44Eps.Defs.P1b.Langevin`. -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- The drift `−(Aφ + mφ + gφ³)(x)` of e.langevin (line 361). -/
noncomputable def langevinDrift (A : X → X → ℝ) (m g : ℝ) (φ : X → ℝ) (x : X) : ℝ :=
  -((∑' y, A x y * φ y) + m * φ x + g * φ x ^ 3)

/-- `u` solves e.langevin (line 361) for one path `w` of the noise, where `w x t = ξ([0,t] × {x})`: `u` is continuous at every site,
the sums `∑_y |A(x,y) u(t,y)|` are integrable in `t` on bounded intervals (line 364), and
`u(t,x) = u(0,x) − ∫₀ᵗ (Au + mu + gu³)(s,x) ds + √2 w(x,t)` for all `t ≥ 0` and `x`. -/
structure IsLangevinPath (A : X → X → ℝ) (m g : ℝ) (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ) : Prop where
  continuous : ∀ x, Continuous fun t => u t x
  interaction_integrable : ∀ (x : X) (T : ℝ≥0),
    ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖A x y * u s.toNNReal y‖ₑ < ⊤
  integral_eq : ∀ (t : ℝ≥0) (x : X),
    u t x = u 0 x + (∫ s in (0 : ℝ)..t, langevinDrift A m g (u s.toNNReal) x) + √2 * w x t

/-- `φ` is a solution of e.langevin (line 361) with the interaction `A`, the mass `m` and the coupling `g`, driven by the noise `W`,
in the class of line 364: almost every path solves the integral equation. -/
def IsLangevinSolution (A : X → X → ℝ) (m g : ℝ) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, IsLangevinPath A m g (noisePath W ω) (fun t => φ t ω)

/-- The setting of Theorem F (line 357): `W` is a white noise, and `φ₀` is a random field with the law `μ` that is independent of
the noise. -/
structure IsNoiseWithInitialField (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → X → ℝ)
    (P : Measure Ω) : Prop where
  noise : IsSiteNoise W P
  initial_law : HasLaw φ₀ μ P
  indep : IndepFun φ₀ (noisePath W) P

/-- `φ` is the dynamics e.langevin with the interaction `A`, the mass `m` and the coupling `g` which starts from a field with the law
`μ`, independent of the noise `W`. -/
structure IsLangevinFrom (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ)
    (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) : Prop where
  data : IsNoiseWithInitialField μ W (φ 0) P
  solution : IsLangevinSolution A m g W φ P

/-- `Q` is a law of the paths of the dynamics e.langevin (interaction `A`, mass `m`, coupling `g`) which starts from the law `μ`,
seen through the map `π` of fields. For `π = id` it is the law of the field itself; for a torus `π` is the periodic continuation
to `ℤ³` (line 5674). -/
def IsLangevinPathLaw {Y : Type*} (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (π : (X → ℝ) → Y → ℝ)
    (Q : Measure C(ℝ≥0, Y → ℝ)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
    IsProbabilityMeasure P ∧ IsLangevinFrom A m g μ W φ P ∧ HasPathLaw (fun t ω => π (φ t ω)) P Q

end

/-! ## The critical dynamics, the critical limit and the mobility (paper, lines 355–375, 5452–5480, 5790–5809)

Copied from `Phi44Eps.Defs.P1b.CriticalDynamicsDefs`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The dynamics on `ℤ³` and on tori -/

/-- The matrix `A(x,y)` of `A = (−Δ)^{α/2}` on `ℤ³` (line 145). -/
def latticeInteraction (ε : ℝ) (x y : Site) : ℝ := kineticKernel ε (x - y)

/-- The matrix `A(x,y)` of `A = (−Δ)^{α/2}` on the torus of side `n` (line 5453). -/
def torusInteraction (n : ℕ) [NeZero n] (ε : ℝ) (x y : TorusSite n) : ℝ := torusKineticKernel n ε (x - y)

/-- `φ` is the critical dynamics (Theorem F, lines 357–363): it solves e.langevin at the mass `λ_c` with the finite coupling `g`, in the
class of line 364, driven by the white noise `W`, and starts from the critical field, independent of `W`. -/
def IsCriticalDynamics (ε : ℝ) (g : ℝ≥0∞) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) : Prop :=
  IsLangevinFrom (latticeInteraction ε) (criticalMass ε g) g.toReal (criticalLaw ε g) W φ P

/-- `Q` is the law of the paths of the stationary dynamics on the torus of side `n` with the mass `lam` and the finite coupling `g`, as a
periodic field on `ℤ³` (lines 5673–5674): e.langevin on the torus, started from the law with the density proportional to `e^{-H}`. -/
def IsTorusDynamicsLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (Q : Measure C(ℝ≥0, Field)) : Prop :=
  IsLangevinPathLaw (torusInteraction n ε) lam g.toReal (torusLaw n ε g lam 0 0) (fun φ x => φ (torusProj n x)) Q

/-! ### The critical limit -/

/-- The *critical limit* (line 5459): first the side `n` of the torus tends to infinity at a mass `λ > λ_c`, then `λ ↓ λ_c`, as a filter on
the pairs `(λ, n)`. For `g = ∞` this is `b = −λ ↑ b_c`. -/
def criticalLimit (ε : ℝ) (g : ℝ≥0∞) : Filter (ℝ × ℕ+) :=
  (𝓝[>] criticalMass ε g).curry atTop

/-! ### The mobility -/

/-- `𝔼[φ(0,Q) φ(t,Q)]` with `φ(t,Q) = ∑_{x ∈ Q} φ(t,x)` (lines 355, 366). -/
def blockCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (Q : Finset Site) (t : ℝ) : ℝ :=
  observableCorr φ P (fun ψ => ∑ x ∈ Q, ψ x) (fun ψ => ∑ x ∈ Q, ψ x) t

/-- The number under the limit in (e.mobility), line 366:
`κ |𝒬_n|⁻¹ ∫₀^∞ e^{-κt} (−∂ₜ 𝔼[φ(0,𝒬_n) φ(t,𝒬_n)]) dt`, with `𝒬_n = [-n,n]³ ∩ ℤ³`. -/
def mobilityRatio (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) (n : ℕ) : ℝ :=
  κ / (box n).card * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -deriv (blockCorr φ P (box n)) t

/-- The mobility `1/a(κ)` at the rate `κ` (e.mobility, line 366): the limit of `mobilityRatio φ P κ n` as `n → ∞`. -/
def dynMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  limUnder atTop (mobilityRatio φ P κ)

/-- The inverse mobility `a(κ)` (e.mobility, line 366). -/
def invMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  (dynMobility φ P κ)⁻¹

/-- The length `L(κ) = (κ a(κ))^{-1/α}` that relaxes at the rate `κ` (e.length, line 374). -/
def relaxLength (ε : ℝ) (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : ℝ :=
  (κ * invMobility φ P κ) ^ (-1 / alphaExp ε)

/-- The last claim of Theorem F (lines 364–369) for a process `φ` and a rate `κ`, with the conditions that make the formula
(e.mobility) literal: the products `φ(0,x) φ(t,y)` are integrable, the correlations of the cubes are differentiable at every `t > 0`, the
integrals over `t` converge, the limit exists, and `0 < 1/a(κ) ≤ 1`. -/
structure HasMobility (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : Prop where
  integrable : ∀ (t : ℝ≥0) (x y : Site), Integrable (fun ω => φ 0 ω x * φ t ω y) P
  differentiableAt : ∀ (n : ℕ) (t : ℝ), 0 < t → DifferentiableAt ℝ (blockCorr φ P (box n)) t
  integrableOn : ∀ n : ℕ, IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (blockCorr φ P (box n)) t) (Set.Ioi 0)
  tendsto : Tendsto (mobilityRatio φ P κ) atTop (𝓝 (dynMobility φ P κ))
  pos : 0 < dynMobility φ P κ
  le_one : dynMobility φ P κ ≤ 1

end

/-! ## Wave packets and the half-time (paper, lines 377–382)

Copied from `Phi44Eps.Defs.P1b.WavePacket`. -/

noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped ContDiff in
/-- The profile of the wave packets (line 377): a smooth even function `ψ : ℝ³ → ℝ` with support in `{1 ≤ |q| ≤ 1.1}` and
`∫ ψ² = (2π)³`. -/
structure PacketProfile where
  /-- The function `ψ`. -/
  toFun : Space → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  even : ∀ q, toFun (-q) = toFun q
  support_subset : Function.support toFun ⊆ {q | 1 ≤ ‖q‖ ∧ ‖q‖ ≤ 1.1}
  integral_sq : ∫ q, toFun q ^ 2 = (2 * Real.pi) ^ 3

/-- The wave packet `v_L` (line 377), for `L ≥ 1`: the function on `ℤ³` with the Fourier transform `L^{3/2} ψ(Lp)`. -/
def packetWave (ψ : PacketProfile) (L : ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, L ^ (3 / 2 : ℝ) * ψ.toFun (L • p) * Real.cos (momentumDot p x)

/-- `𝔼[X_v(0) X_v(t)]` with `X_v(t) = ∑ₓ v(x) φ(t,x)` (line 379). -/
def packetCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) (t : ℝ) : ℝ :=
  observableCorr φ P (fieldPairing v) (fieldPairing v) t

/-- The sums `X_v(t) = ∑ₓ v(x) φ(t,x)` converge absolutely almost surely at every time, and the products `X_v(0) X_v(t)` are integrable. -/
structure HasPacketCorr (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) : Prop where
  summable : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Summable fun x => |v x * φ t ω x|
  integrable : ∀ t : ℝ≥0, Integrable (fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω)) P

/-- `τ` is a half-time of the wave `v` (e.packet, line 379): `0 < τ < ∞` and
`τ⁻¹ ∫₀^∞ e^{-t/τ} 𝔼[X_v(0) X_v(t)] dt = ½ 𝔼[X_v(0)²]`, with a convergent integral. -/
structure IsHalfTime (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) (τ : ℝ) : Prop where
  pos : 0 < τ
  integrableOn : IntegrableOn (fun t => Real.exp (-t / τ) * packetCorr φ P v t) (Set.Ioi 0)
  eq : τ⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / τ) * packetCorr φ P v t = 1 / 2 * packetCorr φ P v 0

end

/-! ## Finite reversible diffusions: energy, response, resolvent and semigroup (paper, lines 5673, 5811–5841, 6126–6160)

Copied from `Phi44Eps.Defs.P1b.FiniteDiffusion`. -/

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Matrix ENNReal Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The gradient `∂F(φ)` in the spins: the vector of the partial derivatives (line 355). -/
def spinGradient (F : (X → ℝ) → ℝ) (φ : X → ℝ) : X → ℝ :=
  fun x => fderiv ℝ F φ (Pi.single x 1)

/-- The smooth functions of the spins with compact support (line 5673), the core of all forms below. -/
def SpinTestFunction (X : Type*) [Fintype X] :=
  {F : (X → ℝ) → ℝ // ContDiff ℝ ∞ F ∧ HasCompactSupport F}

/-- The energy `∫ |B ∂F|² dμ` of a function of the spins, with the mobility `Bᵀ B`. For `B = 1` it is `𝔼[|∂F|²]`. -/
def dirichletEnergy (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : ℝ :=
  ∫ φ, ∑ x, (B *ᵥ spinGradient F φ) x ^ 2 ∂μ

/-- The response `Γ_κ` of an observable `f` for the diffusion with the mobility `Bᵀ B` and the reversible law `μ`, as the minimum of
the energy (e.vol.min), line 5820: the infimum of `∫ (f − F)² dμ + κ⁻¹ ∫ |B ∂F|² dμ` over the smooth functions with compact support. For
`f = X_v`, `B = 1` it is `Γ_κ[v]`. The infimum is over a nonempty set that is bounded below by `0` for `κ > 0`. -/
def diffusionResponse (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (f : (X → ℝ) → ℝ) : ℝ :=
  ⨅ F : SpinTestFunction X, ((∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * dirichletEnergy B μ F.1)

variable (B : Matrix X X ℝ) (μ : Measure (X → ℝ))

end

/-! ## The heat-bath dynamics of a finite system of spins (paper, appendix, lines 9338–9352)

Copied from `Phi44Eps.Defs.P1b.HeatBath`. -/

noncomputable section

open MeasureTheory ProbabilityTheory

variable {X : Type*} [Fintype X]

/-- The σ-algebra of the spins `φ_{≠x}` away from `x` (line 9344). -/
@[instance_reducible]
def othersSigma (x : X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun φ (y : {y // y ≠ x}) => φ y) inferInstance

/-- The Dirichlet form `𝓗(F) = ∑ₓ 𝔼[Var(F | φ_{≠x})]` of the heat-bath dynamics (e.heatbath.form, line 9346). -/
def heatBathForm (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : ℝ :=
  ∑ x, ∫ φ, condVar (othersSigma x) F μ φ ∂μ

/-- The response `Γ^H_κ` of an observable `f` (e.heatbath.form, line 9346): the infimum of `𝔼[(f − F)²] + κ⁻¹ 𝓗(F)` over the functions `F`
of the spins. -/
def heatBathResponse (μ : Measure (X → ℝ)) (κ : ℝ) (f : (X → ℝ) → ℝ) : ℝ :=
  ⨅ F : {F : (X → ℝ) → ℝ // Measurable F ∧ MemLp F 2 μ},
    ((∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * heatBathForm μ F.1)

end

/-! ## The exponent `γ(ε)`, the number `γ₂`, and the critical heat-bath dynamics (paper, lines 384–412, 5804–5809, 9338–9352)

Copied from `Phi44Eps.Defs.P1b.DynamicExponentDefs`. -/

noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-! ### Length and inverse mobility of a response -/

/-- `L(κ) = Γ_κ[v₀]^{1/α}` (e.vol.length, line 5806; e.obs.wave; line 9351) for the response `Γ : κ ↦ Γ_κ[v₀]` of the zero wave. -/
def responseLength (ε : ℝ) (Γ : ℝ → ℝ) (κ : ℝ) : ℝ := Γ κ ^ (1 / alphaExp ε)

/-- `a(κ) = 1/(κ L(κ)^α) = 1/(κ Γ_κ[v₀])` (lines 5804, 9351). -/
def responseInvMobility (Γ : ℝ → ℝ) (κ : ℝ) : ℝ := (κ * Γ κ)⁻¹

/-! ### Waves on the torus -/

/-- The zero wave `v₀ = |𝕋_n|^{-1/2}`, the constant function with norm one (line 5457). -/
def zeroWave (n : ℕ) [NeZero n] : TorusField n := fun _ => ((n : ℝ) ^ 3) ^ (-(1 / 2) : ℝ)

/-- The periodisation of a summable function `v` on `ℤ³`: `z ↦ ∑_{x ≡ z} v(x)` on the torus of side `n` (line 5457). -/
def periodize (n : ℕ) (v : Field) : TorusField n := fun z => ∑' x : {x : Site // torusProj n x = z}, v x

/-! ### The response of the Langevin dynamics, and `γ(ε)` -/

/-- The response `Γ_κ[v]` of the Langevin dynamics of the spins on the torus of side `n` with the mass `lam` (e.vol.min, line 5820). -/
def torusSpinResponse (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ) (v : TorusField n) : ℝ :=
  diffusionResponse 1 (torusLaw n ε g lam 0 0) κ (fieldPairing v)

/-- The critical limit of the response `Γ_κ[v₀]` of the zero wave on tori, for the Langevin dynamics with a finite coupling `g`; it is
`∑ₓ Γ_κ(x) = L(κ)^α` for the critical dynamics (e.vol.length, line 5806). -/
def criticalZeroResponse (ε : ℝ) (g : ℝ≥0∞) (κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε g) fun p => torusSpinResponse ε g p.1 p.2 κ (zeroWave p.2)

/-- The exponent `γ(ε)` of Theorem G (e.thm.G, line 388): `lim_{κ↓0} log a(κ)/log L(κ)` for the reference coupling `g = 1`. -/
def mobilityExponent (ε : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun κ =>
    Real.log (responseInvMobility (criticalZeroResponse ε 1) κ) / Real.log (responseLength ε (criticalZeroResponse ε 1) κ)

/-- The dynamic exponent `z(ε) = α + γ(ε)` (line 395). -/
def dynamicExponent (ε : ℝ) : ℝ := alphaExp ε + mobilityExponent ε

/-- The limits in the definition of `γ(ε)` exist (rule J), and `γ(ε) ≥ 0` (line 386): the critical point of the reference coupling `g = 1` is well defined, the responses of the zero wave converge in the
critical limit at `g = 1` to a positive number, the length tends to infinity as `κ ↓ 0`, and the quotient of the logarithms converges. -/
structure MobilityExponentWellDefined (ε : ℝ) : Prop where
  critical_reference : CriticalObjectsWellDefined ε 1
  tendsto_response : ∀ κ : ℝ, 0 < κ →
    Tendsto (fun p : ℝ × ℕ+ => torusSpinResponse ε 1 p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε 1) (𝓝 (criticalZeroResponse ε 1 κ))
  response_pos : ∀ κ : ℝ, 0 < κ → 0 < criticalZeroResponse ε 1 κ
  tendsto_length : Tendsto (responseLength ε (criticalZeroResponse ε 1)) (𝓝[>] 0) atTop
  tendsto_quotient : Tendsto (fun κ => Real.log (responseInvMobility (criticalZeroResponse ε 1) κ) /
    Real.log (responseLength ε (criticalZeroResponse ε 1) κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε))
  nonneg : 0 ≤ mobilityExponent ε

/-! ### The number `γ₂` -/

/-- The integrand of (e.gamma2), line 406, with `q₃ = −q₁ − q₂`:
`exp(−|q₁|^{3/2} − |q₂|^{3/2} − |q₃|^{3/2}) / (|q₁|^{3/2} |q₂|^{3/2} |q₃|^{3/2})`. The value where some `q_i` vanishes is `0`, on a null set. -/
def gammaTwoIntegrand (q : Space × Space) : ℝ :=
  Real.exp (-‖q.1‖ ^ (3 / 2 : ℝ) - ‖q.2‖ ^ (3 / 2 : ℝ) - ‖-q.1 - q.2‖ ^ (3 / 2 : ℝ)) /
    (‖q.1‖ ^ (3 / 2 : ℝ) * ‖q.2‖ ^ (3 / 2 : ℝ) * ‖-q.1 - q.2‖ ^ (3 / 2 : ℝ))

/-- The number `γ₂ = (4π⁴/9) ∬ gammaTwoIntegrand dq₁ dq₂/(2π)⁶` (e.gamma2, line 406). -/
def gammaTwo : ℝ :=
  4 * Real.pi ^ 4 / 9 * ((∫ q, gammaTwoIntegrand q) / (2 * Real.pi) ^ 6)

/-! ### The heat-bath dynamics of the critical Ising model -/

/-- The response `Γ^H_κ[v]` of the heat-bath dynamics of the Ising model on the torus of side `n` with `b = −lam` (e.heatbath.form, line
9346). -/
def torusHeatBathResponse (ε lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ) (v : TorusField n) : ℝ :=
  heatBathResponse (torusLaw n ε ⊤ lam 0 0) κ (fieldPairing v)

/-- `Γ^H_κ[v₀] = L^H(κ)^α` for the critical heat-bath dynamics on `ℤ³`: the critical limit of the responses of the zero wave on tori (lines
9350–9353, Lemma `l.heatbath.facts`(iii)). -/
def criticalHeatBathZero (ε κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε ⊤) fun p => torusHeatBathResponse ε p.1 p.2 κ (zeroWave p.2)

/-- `Γ^H_κ[v]` for the critical heat-bath dynamics on `ℤ³` and a summable `v`, used for `v = v_L`: the critical limit of the responses of
the periodisations of `v` (lines 9351–9353, Lemma `l.heatbath.facts`(iii)). -/
def criticalHeatBathPacket (ε : ℝ) (v : Field) (κ : ℝ) : ℝ :=
  limUnder (criticalLimit ε ⊤) fun p => torusHeatBathResponse ε p.1 p.2 κ (periodize p.2 v)

/-- `𝔼[X_v²]` for the critical Ising field; `V_L` for `v = v_L` (lines 377, 5935). It is a Bochner integral of the square of a series; Theorem A.1 asserts that the series converges absolutely almost surely and that the square is integrable (rule J). -/
def criticalIsingVariance (ε : ℝ) (v : Field) : ℝ := ∫ φ, fieldPairing v φ ^ 2 ∂criticalLaw ε ⊤

/-- `τ` is a half-time `τ^H_L` of the wave `v = v_L` for the critical heat-bath dynamics (line 9351): `0 < τ < ∞` and
`Γ^H_{1/τ}[v] = ½ 𝔼[X_v²]`. -/
def IsHeatBathHalfTime (ε : ℝ) (v : Field) (τ : ℝ) : Prop :=
  0 < τ ∧ criticalHeatBathPacket ε v (1 / τ) = 1 / 2 * criticalIsingVariance ε v

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1b.CriticalDynamicsStmt`. -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- **Theorem F** (`t.dynamics`, line 357, "Critical dynamics").

Paper: "Let `0 < ε < ε_*` and `0 < g < ∞`, and let `φ(0,·)` be the critical field. Let `ξ` be a white noise on `[0,∞) × ℤ³` which is
independent of `φ(0,·)`. There is exactly one solution of `∂ₜφ = −(Aφ + λ_cφ + gφ³) + √2ξ` for which the sums `∑_y |A(0,y)φ(t,y)|` are
integrable in `t` on bounded intervals. It is stationary and reversible. It is the limit in law of the dynamics on tori, at finitely many
sites and uniformly on bounded time intervals, if first their side tends to infinity at a mass `λ > λ_c` and then `λ ↓ λ_c`. For every rate
`κ > 0` the limit `1/a(κ) = lim_n κ|𝒬_n|⁻¹ ∫₀^∞ e^{-κt}(−∂ₜ𝔼[φ(0,𝒬_n)φ(t,𝒬_n)])dt` exists, and `0 < 1/a(κ) ≤ 1`."

Form of the statement.
* `ε_*` is any number below `ε₁`: the statement holds for all small `ε_*`. It contains no `R_*`.
* The critical mass and the critical field are the paper's objects (`CriticalObjectsWellDefined`, rule J), and the setting of the
  theorem, a critical field with an independent white noise, exists on some probability space.
* The class of solutions. The paper asks that the sums `∑_y |A(0,y) φ(t,y)|` at the site `0` are integrable in `t`; `IsLangevinSolution` asks it at every site. The second clause says that for continuous
  paths the first condition implies the second, so the two classes are the same.
* "Exactly one solution": on EVERY probability space with this setting there is a solution `φ` with `φ 0 = φ₀`, and two solutions with the
  given noise and (almost surely) the given initial field agree almost surely at all sites and times. No adaptedness is assumed in the
  uniqueness, as in the proof (line 5693); so this is stronger than uniqueness among adapted solutions or uniqueness in law.
* The two limits are one after the other. `Qtor λ n` is THE law of the stationary dynamics on the torus of side `n`, continued
  periodically (every law of it is `Qtor λ n`, and `Qtor λ n` is one); for every `λ > λ_c` it converges weakly on `C([0,∞), ℝ^{ℤ³})` to some
  `Qlat λ` as `n → ∞`, and `Qlat λ` converges to `Q`, the law of the critical dynamics, as `λ ↓ λ_c`. The topology is that of uniform
  convergence on bounded time intervals at every site (line 5793), so this is the convergence at finitely many sites, uniformly on
  bounded time intervals. The critical dynamics has the same law `Q` on every probability space.
* `HasMobility φ P κ` contains the existence of the limit, the bounds, and the convergence of the integrals in (e.mobility). -/
def TheoremF : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁, ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    CriticalObjectsWellDefined ε g ∧
    (∀ u : ℝ≥0 → Field, (∀ x, Continuous fun t => u t x) →
      (∀ T : ℝ≥0, ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε 0 y * u s.toNNReal y‖ₑ < ⊤) →
        ∀ (x : Site) (T : ℝ≥0), ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε x y * u s.toNNReal y‖ₑ < ⊤) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
      IsProbabilityMeasure P ∧ IsNoiseWithInitialField (criticalLaw ε g) W φ₀ P) ∧
    ∃ (Q : ProbabilityMeasure C(ℝ≥0, Field)) (Qlat : ℝ → ProbabilityMeasure C(ℝ≥0, Field))
      (Qtor : ℝ → ℕ+ → ProbabilityMeasure C(ℝ≥0, Field)),
      (∀ lam, criticalMass ε g < lam → ∀ (n : ℕ+) (Q' : Measure C(ℝ≥0, Field)),
        IsTorusDynamicsLaw ε g lam n Q' ↔ Q' = Qtor lam n) ∧
      (∀ lam, criticalMass ε g < lam → Tendsto (Qtor lam) atTop (𝓝 (Qlat lam))) ∧
      Tendsto Qlat (𝓝[>] criticalMass ε g) (𝓝 Q) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
        IsNoiseWithInitialField (criticalLaw ε g) W φ₀ P →
        (∃ φ : ℝ≥0 → Ω → Field, φ 0 = φ₀ ∧
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P) ∧
        (∀ φ φ' : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ → φ' 0 =ᵐ[P] φ₀ →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ' P →
          ∀ᵐ ω ∂P, ∀ t, φ t ω = φ' t ω) ∧
        ∀ φ : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P →
          IsStationaryProcess φ P ∧ IsReversibleProcess φ P ∧ HasPathLaw φ P Q ∧
          ∀ κ : ℝ, 0 < κ → HasMobility φ P κ

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1b.DynamicExponentStmt`. -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- **Theorem G** (`t.z`, line 384, "The dynamic exponent").

Paper: "There is a function `γ : (0,ε_*) → [0,∞)` such that, for every `0 < ε < ε_*` and every `0 < g < ∞`,
`lim_{κ↓0} log a(κ)/log L(κ) = γ(ε)` and `lim_{L→∞} log τ_L/log L = α + γ(ε)`." Line 382: "There is exactly one such number [`τ_L`] for every
`L ≥ 1` (Lemma `l.vol.packet`)."

Form of the statement.
* `γ` is the function `mobilityExponent` of `ε` alone (see `Phi44Eps.Defs.P1b.DynamicExponentDefs`): the same object in Theorems G, H and
  A.1. It is chosen before `g`, the noise, the solution, and the profile `ψ`. `MobilityExponentWellDefined ε` contains `γ(ε) ≥ 0`.
* The limits hold for every solution of the critical dynamics on every probability space (all of them have one law by Theorem F), and
  a critical dynamics exists, so the statement is not vacuous.
* `HasMobility φ P κ` for every `κ > 0` says that `a(κ)` and `L(κ)` are the paper's numbers (Theorem F), and `L(κ) → ∞` (Lemma
  `l.vol.rate`) that the first quotient is meaningful for small `κ` (rule J).
* The half-time is quantified over: for every profile `ψ` and every `L ≥ 1` there is exactly one half-time of `v_L`, and the second limit
  holds for the function `τ` of half-times (values at `L < 1` do not matter). -/
def TheoremG : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
    MobilityExponentWellDefined ε ∧
    ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
      CriticalObjectsWellDefined ε g ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field),
        IsProbabilityMeasure P ∧ IsCriticalDynamics ε g W φ P) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ)
        (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
        (∀ κ : ℝ, 0 < κ → HasMobility φ P κ) ∧
        Tendsto (relaxLength ε φ P) (𝓝[>] 0) atTop ∧
        Tendsto (fun κ => Real.log (invMobility φ P κ) / Real.log (relaxLength ε φ P κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε)) ∧
        ∀ ψ : PacketProfile,
          (∀ L : ℝ, 1 ≤ L → HasPacketCorr φ P (packetWave ψ L) ∧ ∃! τ : ℝ, IsHalfTime φ P (packetWave ψ L) τ) ∧
          ∀ τ : ℝ → ℝ, (∀ L : ℝ, 1 ≤ L → IsHalfTime φ P (packetWave ψ L) (τ L)) →
            Tendsto (fun L => Real.log (τ L) / Real.log L) atTop (𝓝 (alphaExp ε + mobilityExponent ε))

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1b.ExponentValueStmt`. -/

section

open MeasureTheory

/-- **Theorem H** (`t.value`, line 397, "The value of the exponent").

Paper: "As `ε ↓ 0` the exponent `z(ε) = α + γ(ε)` of Theorem G satisfies `z(ε) = α + γ₂ε² + O(ε²/log(1/ε))`, where, with `q₃ = −q₁ − q₂`,
`γ₂ = (4π⁴/9) ∬ exp(−|q₁|^{3/2} − |q₂|^{3/2} − |q₃|^{3/2})/(|q₁|^{3/2}|q₂|^{3/2}|q₃|^{3/2}) dq₁dq₂/(2π)⁶ = 0.0463…`."

Form of the statement.
* `γ₂ = gammaTwo` is the literal integral, which converges absolutely.
* "`0.0463…`" gives the first digits of the decimal expansion: `0.0463 ≤ γ₂ < 0.0464`. (The value is `0.046302…`, line 8080.)
* `z(ε) = dynamicExponent ε = alphaExp ε + mobilityExponent ε` with the exponent of Theorem G, and `MobilityExponentWellDefined ε` says that it
  is the paper's (rule J).
* The constant `C` of `O(·)` is absolute (line 166): it is chosen before `ε`. `ε₁ < 1`, so `log(1/ε) > 0`. -/
def TheoremH : Prop :=
  Integrable gammaTwoIntegrand ∧ 0.0463 ≤ gammaTwo ∧ gammaTwo < 0.0464 ∧
  ∃ C > (0 : ℝ), ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₁,
    MobilityExponentWellDefined ε ∧
    |dynamicExponent ε - (alphaExp ε + gammaTwo * ε ^ 2)| ≤ C * (ε ^ 2 / Real.log (1 / ε))

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1b.HeatBathExponentStmt`. -/

section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- **Theorem A.1** (`t.heatbath`, line 9355, "The exponents of the heat-bath dynamics").

Paper: "Let `g = ∞` and `0 < ε < ε_*`. For all large `L` the half-time `τ^H_L` of the critical dynamics exists and is unique. With the function
`γ` of Theorem G, `lim_{κ↓0} log a^H(κ)/log L^H(κ) = γ(ε)` and `lim_{L→∞} log τ^H_L/log L = α + γ(ε)`."

Form of the statement.
* `L^H(κ)^α = Γ^H_κ[v₀]` and `a^H(κ) = 1/(κ L^H(κ)^α)` (line 9351) for the critical dynamics, where `Γ^H_κ[v]` is the critical limit of the
  responses (e.heatbath.form) on tori, for `v = v₀` and `v = v_L` (line 9353). That these limits exist is part of the statement (rule J), and so
  are the positivity of `Γ^H_κ[v₀]` and `L^H(κ) → ∞`, which make the first quotient meaningful.
* For `v = v_L` the series `X_v = ∑ₓ v(x)φ(x)` converges absolutely almost surely under the critical law, and `X_v²` is integrable (rule J, for `𝔼[X_v²]` in the half-time).
* The half-time is quantified over: it exists and is unique for `L ≥ L₀`, where `L₀` may depend on `ε` and `ψ`, and the second limit holds for
  every function `τ` that gives the half-time for all large `L`.
* `γ(ε)` is `mobilityExponent ε`, the object of Theorems G and H, which belongs to the Langevin dynamics at finite `g`. -/
def TheoremA1 : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
    CriticalObjectsWellDefined ε ⊤ ∧ MobilityExponentWellDefined ε ∧
    (∀ κ : ℝ, 0 < κ →
      Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε ⊤)
        (𝓝 (criticalHeatBathZero ε κ)) ∧ 0 < criticalHeatBathZero ε κ) ∧
    Tendsto (responseLength ε (criticalHeatBathZero ε)) (𝓝[>] 0) atTop ∧
    Tendsto (fun κ => Real.log (responseInvMobility (criticalHeatBathZero ε) κ) /
      Real.log (responseLength ε (criticalHeatBathZero ε) κ)) (𝓝[>] 0) (𝓝 (mobilityExponent ε)) ∧
    ∀ ψ : PacketProfile,
      (∀ L : ℝ, 1 ≤ L → Summable (fun x => |packetWave ψ L x|) ∧
        (∀ᵐ φ ∂criticalLaw ε ⊤, Summable fun x => |packetWave ψ L x * φ x|) ∧ Integrable (fun φ => fieldPairing (packetWave ψ L) φ ^ 2) (criticalLaw ε ⊤) ∧ ∀ κ : ℝ, 0 < κ →
        Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (periodize p.2 (packetWave ψ L))) (criticalLimit ε ⊤)
          (𝓝 (criticalHeatBathPacket ε (packetWave ψ L) κ))) ∧
      (∃ L₀ : ℝ, ∀ L ≥ L₀, ∃! τ : ℝ, IsHeatBathHalfTime ε (packetWave ψ L) τ) ∧
      ∀ τ : ℝ → ℝ, (∀ᶠ L in atTop, IsHeatBathHalfTime ε (packetWave ψ L) (τ L)) →
        Tendsto (fun L => Real.log (τ L) / Real.log L) atTop (𝓝 (alphaExp ε + mobilityExponent ε))

end

/-- Theorems F, G, H and A.1 of Armstrong and Loher, in that order. -/
theorem main : TheoremF ∧ TheoremG ∧ TheoremH ∧ TheoremA1 := sorry

end Phi44EpsComparator.Dynamics
