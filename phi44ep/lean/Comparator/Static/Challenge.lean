module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The critical field: Theorems A to E

Armstrong and Loher, *The long-range φ⁴ model just below its critical dimension*, 23 December 2026.

* **Theorem A**, the critical point and the running coupling (`paper/phi44eps.tex`, line 249): `TheoremA`, copied from `Phi44Eps.CriticalPoint.Stmt`.
* **Theorem B**, the two-point function (`paper/phi44eps.tex`, line 269): `TheoremB`, copied from `Phi44Eps.CriticalTwoPoint.Stmt`.
* **Theorem C**, the fixed point (`paper/phi44eps.tex`, line 289): `TheoremC`, copied from `Phi44Eps.FixedPoint.Stmt`.
* **Theorem D**, the scaling limit (`paper/phi44eps.tex`, line 301): `TheoremD`, copied from `Phi44Eps.ScalingLimit.Stmt`.
* **Theorem E**, the critical exponents (`paper/phi44eps.tex`, line 330): `TheoremE`, copied from `Phi44Eps.CriticalExponents.Stmt`.

This file defines the long-range φ⁴ and Ising measures on finite sets and on `ℤ³`, the critical mass and the critical field, the running
coupling, the functionals `W_R` with their fixed point, the scaling limit, and the critical exponents.
Every definition and its docstring are copied word for word from the library, except that the lemma `inv_mul_le_one'`, private there, is public here. The module is
named above each part; "the header of this file" in a docstring means the header of that module. Lines are those of `paper/phi44eps.tex`. Names of `Phi44Eps` in the
comments refer to the library. The last theorem states the results; its proof is in `Solution.lean`.

Notes.
* *Rule J*: a limit, integral or sum is a number in Lean even where it does not converge. A statement that reads one asserts the condition that makes it the
  paper's object: `CriticalObjectsWellDefined` and the like.
* `susceptibility` sums `ENNReal.ofReal (E[φ(0)φ(x)])`. The terms are nonnegative by Griffiths' inequality, so nothing is cut off and this is the paper's `χ`.
* The covariance of `Φ` in Theorem D is stated as `E[Φ(f)Φ(q)]`. The mean of `Φ` is zero by the asserted invariance under translations and dilations.
-/

@[expose] public section

namespace Phi44EpsComparator.Static

/-! ## The lattice

Copied from `Phi44Eps.Defs.Lattice`. -/

section

/-- The lattice `ℤ³`. -/
abbrev Site := Fin 3 → ℤ

/-- A real field (spin configuration or source) on `ℤ³`. -/
abbrev Field := Site → ℝ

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

/-- A site as a point of `ℝ³`. -/
def siteToSpace (x : Site) : Space := WithLp.toLp 2 fun k => (x k : ℝ)

/-- The rescaled point `x/R` of `ℝ³` (lines 228, 230, 284–287). -/
def scaledSite (R : ℝ) (x : Site) : Space := R⁻¹ • siteToSpace x

/-- The Euclidean norm `|x|` of a site. -/
def siteNorm (x : Site) : ℝ := ‖siteToSpace x‖

/-- The maximum norm `|x|_∞` of a site (Mathlib's norm of `Fin 3 → ℤ`). -/
def siteSupNorm (x : Site) : ℝ := ‖x‖

/-- The box `[-n, n]³ ∩ ℤ³` (the paper's `𝒬_n`, line 355). -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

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

/-! ### The kernels on `ℤ³` -/

/-- The heat kernel `p_t(x)`, the kernel of `e^{tΔ}` (line 171). -/
def heatKernel (t : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => Real.exp (-t * s)) x

/-- The kernel `A(x) = A(0,x)` of `A = (-Δ)^{α/2}`, the convolution operator with the symbol `ω` (lines 146–154). -/
def kineticKernel (ε : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => s ^ (alphaExp ε / 2)) x

/-- The Green function `A⁻¹(x) = A⁻¹(0,x)` (line 150), the kernel with the symbol `1/ω`. At `p = 0` the integrand is `0` in Lean, on a null set. -/
def greenKernel (ε : ℝ) (x : Site) : ℝ := laplaceKernel (fun s => (s ^ (alphaExp ε / 2))⁻¹) x

/-- The constant `c_α = (α/2)/Γ(1 - α/2)` (e.subordination, line 173). -/
def subordConst (ε : ℝ) : ℝ := (alphaExp ε / 2) / Real.Gamma (1 - alphaExp ε / 2)

/-- For `R > 0`, the kernel `D_R(x) = c_α ∫_{R²}^∞ p_t(x) t^{-1-α/2} dt` of `D_R` (e.DR, line 179). -/
def cutKernel (ε R : ℝ) (x : Site) : ℝ :=
  subordConst ε * ∫ t in Set.Ioi (R ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2)

/-- For `R > 0`, the mass `d_R = ∑ₓ D_R(x) = R^{-α}/Γ(1 - α/2)` (e.DR, line 179). -/
def cutMass (ε R : ℝ) : ℝ := R ^ (-alphaExp ε) / Real.Gamma (1 - alphaExp ε / 2)

/-- The kernel `K_R(x)` of `K_R = e^{R²Δ}` (line 201). -/
def smoothingKernel (R : ℝ) (x : Site) : ℝ := heatKernel (R ^ 2) x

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

/-- The mean `x ↦ E[φ(x)]` of a law of fields: `m_R(h)` for the law `E_{R,h}` (e.meancov, line 192). As for the covariance and `twoPoint`, the integral is the paper's number if the
spins have second moments (`LatticeLawExists` on `ℤ³`, `0 < g` on finite sets); otherwise it can be a default value. -/
def fieldMean (μ : Measure (X → ℝ)) (x : X) : ℝ := ∫ φ, φ x ∂μ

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

/-! ## Running quantities

Copied from `Phi44Eps.Defs.Core.Running`. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

section

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- `χ_R` as a real number; the paper's number if `cutSusceptibility ε g lam R < ⊤`. -/
def cutChi : ℝ := (cutSusceptibility ε g lam R).toReal

/-- The running mass `y_R = d_R χ_R` (e.yR, line 213). If `χ_R = ∞`, the value is `0`, not `∞`: a statement with a hypothesis `y_R ≤ a` or `y_R < a` also has the hypothesis
`cutSusceptibility ε g lam R < ⊤`, also where the paper leaves it implicit (line 2446). -/
def runningMass : ℝ := cutMass ε R * cutChi ε g lam R

/-- The running coupling `g_R = -R^ε/(6 χ_R⁴) ∑_{x₂,x₃,x₄} cum_R(φ(0),φ(x₂),φ(x₃),φ(x₄))` (e.gR, line 218). -/
def runningCoupling : ℝ :=
  -(R ^ ε / (6 * cutChi ε g lam R ^ 4)) *
    ∑' x : PinnedFamily Site 4, jointCumulant (cutLaw ε g lam R 0) fun i φ => φ (x.1 i)

/-- The coefficient `β_R = 18 α R^{-ε} d_R ∑ₓ K_R(x) (G_R*G_R*G_R)(x)` (e.flow.beta, line 2022). The threefold convolution is written out:
`(G*G*G)(x) = ∑_{y,z} G(y) G(z) G(x-y-z)`. -/
def runningBeta : ℝ :=
  18 * alphaExp ε * R ^ (-ε) * cutMass ε R *
    ∑' x : Site × Site × Site, smoothingKernel R x.1 *
      (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 * twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2))

/-- `f^R(x) = R^{-(3+α)/2} f(x/R)`, the function on the lattice that belongs to the function `f` on `ℝ³` (lines 3087, 3333). -/
def unitSource (f : Space → ℝ) : Field := fun x => R ^ (-((3 + alphaExp ε) / 2)) * f (scaledSite R x)

/-- `W_R(f) = log E_R[exp(R^{-(3+α)/2} ∑ₓ f(x/R)φ(x))]` (e.thm.WR, lines 284–287). -/
def runningW (f : Space → ℝ) : ℝ := Real.log (∫ φ, Real.exp (fieldPairing (unitSource ε R f) φ) ∂cutLaw ε g lam R 0)

end

/-- The length `R_* exp((C₀/ε)(log(1/ε) + log₊(ε/min(g,1))))` (e.Rg, line 236), for `ε > 0`. -/
def lateLengthWith (C₀ Rstar ε : ℝ) (g : ℝ≥0∞) : ℝ :=
  Rstar * Real.exp (C₀ / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)))

/-- The length `R_g` beyond which lengths are late (e.Rg, line 236), with `C₀ = 3` (line 3425). -/
def lateLength (Rstar ε : ℝ) (g : ℝ≥0∞) : ℝ := lateLengthWith 3 Rstar ε g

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

/-- The sites with `|x|_∞ ≤ r`. -/
def supBall (r : ℝ) : Finset Site := (box ⌈r⌉₊).filter fun x => siteSupNorm x ≤ r

/-- The sites with `|x| ≤ r`, for the Euclidean norm. -/
def siteBall (r : ℝ) : Finset Site := (box ⌈r⌉₊).filter fun x => siteNorm x ≤ r

/-- The normalised block spin `S_R = R^{-(3+α)/2} ∑_{|x|_∞ ≤ R/2} φ(x)` (line 276). -/
def blockSpin (ε R : ℝ) (φ : Field) : ℝ := R ^ (-((3 + alphaExp ε) / 2)) * ∑ x ∈ supBall (R / 2), φ x

end

/-! ## Test functions, the fixed point and the scaling limit

Copied from `Phi44Eps.Defs.P1a.Scaling`. -/

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Distributions

/-! ### Test functions -/

/-- `f ∈ C_c(ℝ³)`. -/
def IsCc (f : Space → ℝ) : Prop := Continuous f ∧ HasCompactSupport f

/-- `f ∈ C²_c(ℝ³)` (line 283). -/
def IsC2c (f : Space → ℝ) : Prop := ContDiff ℝ 2 f ∧ HasCompactSupport f

/-- `f ∈ C²(ℝ³)` vanishes outside the ball of radius `a` around the origin and has `C²` norm at most `a`. A constant that depends only on the support and the `C²` norm of `f`
(lines 296, 320) is a function of `a` (as in the proof, line 3399): every `f ∈ C²_c(ℝ³)` satisfies this for some `a`. -/
def IsC2Test (a : ℝ) (f : Space → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, a < ‖x‖ → f x = 0) ∧ ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ a

/-! ### Late lengths and the rate -/

/-- The exponent `ϖ = ε - c₁ε²` (line 3494). -/
def rateExp (c₁ ε : ℝ) : ℝ := ε - c₁ * ε ^ 2

/-- `𝓔_R = ε² (R/R_g)^{-ϖ}` (Theorem C, line 291). -/
def lateError (c₁ Rstar ε : ℝ) (g : ℝ≥0∞) (R : ℝ) : ℝ := ε ^ 2 * (R / lateLength Rstar ε g) ^ (-rateExp c₁ ε)

/-! ### The fixed point -/

/-- `W_*(f) = lim_{R→∞} W_R(f)` for the critical field with `g = 1` (Theorem C, line 289). -/
def fixedW (ε : ℝ) (f : Space → ℝ) : ℝ := limUnder atTop fun R : ℝ => runningW ε 1 (criticalMass ε 1) R f

/-- A finite measure as an element of `FiniteMeasure`, with the value `0` for a measure that is not finite. -/
def toFinite {X : Type*} [MeasurableSpace X] (μ : Measure X) : FiniteMeasure X :=
  open Classical in if h : IsFiniteMeasure μ then ⟨μ, h⟩ else 0

/-! ### The scaling limit -/

/-- `Φ_R(f) = R^{-(3+α)/2} ∑ₓ f(x/R)φ(x)` (Theorem D, line 304). -/
def rescaledField (ε R : ℝ) (f : Space → ℝ) (φ : Field) : ℝ := fieldPairing (unitSource ε R f) φ

/-- The joint law of the variables `Φ_R(f_i)` for the critical field. -/
def rescaledLaw (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) {ι : Type*} (f : ι → Space → ℝ) : Measure (ι → ℝ) :=
  (criticalLaw ε g).map fun φ i => rescaledField ε R (f i) φ

/-- The joint law of the variables `Φ(f_i)`: the limit in law of `(Φ_R(f_i))_i` as `R → ∞`, for the critical field with `g = 1` (Theorem D, line 301). -/
def scalingLaw (ε : ℝ) {ι : Type*} [Fintype ι] (f : ι → Space → ℝ) : Measure (ι → ℝ) :=
  ((limUnder atTop fun R : ℝ => toFinite (rescaledLaw ε 1 R f) : FiniteMeasure (ι → ℝ)) : Measure (ι → ℝ))

/-- The law of the single variable `Φ(f)`. -/
def scalingLaw₁ (ε : ℝ) (f : Space → ℝ) : Measure ℝ := (scalingLaw ε fun _ : Fin 1 => f).map fun y => y 0

/-- Laws on `ι → ℝ` converge in law, with all moments and exponential moments. -/
def ConvergesWithMoments {ι κ : Type*} [Fintype ι] (μ : κ → Measure (ι → ℝ)) (l : Filter κ) (ν : Measure (ι → ℝ)) : Prop :=
  ∀ F : (ι → ℝ) → ℝ, Continuous F → ExpBounded F →
    Integrable F ν ∧ (∀ᶠ i in l, Integrable F (μ i)) ∧ Tendsto (fun i => ∫ y, F y ∂μ i) l (𝓝 (∫ y, F y ∂ν))

/-- The space of distributions on `ℝ³`, with the σ-algebra generated by the values on test functions. -/
def DistributionSample : Type := 𝓓'((⊤ : Opens Space), ℝ)

/-- The value of a distribution on a test function. -/
def DistributionSample.eval (T : DistributionSample) (u : 𝓓((⊤ : Opens Space), ℝ)) : ℝ :=
  (show 𝓓'((⊤ : Opens Space), ℝ) from T) u

instance : MeasurableSpace DistributionSample := MeasurableSpace.comap (fun T u => T.eval u) inferInstance

/-- `P` is the law of a random distribution `Φ` on `ℝ³` whose values on `C_c(ℝ³)` have the joint laws `scalingLaw ε`: `P` is a probability measure on the space of
distributions, and there are random variables `Φ(f)`, `f ∈ C_c(ℝ³)`, which almost surely are the values of the distribution for smooth `f` and are linear in `f`, with these joint
laws. (A distribution has values on smooth functions only; the paper's `Φ(f)` for `f ∈ C_c(ℝ³)` is this extension.) -/
def IsScalingField (ε : ℝ) (P : Measure DistributionSample) : Prop :=
  IsProbabilityMeasure P ∧ ∃ Φ : (Space → ℝ) → DistributionSample → ℝ,
    (∀ f, IsCc f → Measurable (Φ f)) ∧
    (∀ u : 𝓓((⊤ : Opens Space), ℝ), Φ u =ᵐ[P] fun T => T.eval u) ∧
    (∀ f q, IsCc f → IsCc q → ∀ a b : ℝ, Φ (fun x => a * f x + b * q x) =ᵐ[P] fun T => a * Φ f T + b * Φ q T) ∧
    ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) → P.map (fun T i => Φ (f i) T) = scalingLaw ε f

/-- `f^s(x) = s^{-(3+α)/2} f(x/s)` (line 3765). For a distribution `Φ`, `(s^{(3-α)/2}Φ(s·))(f) = Φ(f^s)`. -/
def dilateTest (ε s : ℝ) (f : Space → ℝ) (x : Space) : ℝ := s ^ (-((3 + alphaExp ε) / 2)) * f (s⁻¹ • x)

/-- The kernel `𝒢(x) = Γ((3-α)/2)/(2^α π^{3/2} Γ(α/2)) |x|^{α-3}` of `(-Δ)^{-α/2}` on `ℝ³` (e.scal.riesz, line 3867). -/
def rieszKernel (ε : ℝ) (x : Space) : ℝ :=
  Real.Gamma ((3 - alphaExp ε) / 2) / (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2)) * ‖x‖ ^ (alphaExp ε - 3)

/-- `⟨f, (-Δ)^{-α/2} q⟩ = ∬ f(x) 𝒢(x-y) q(y) dx dy` on `ℝ³`. The integrand is integrable for `f, q ∈ C_c(ℝ³)` and `0 < α < 3`. -/
def rieszForm (ε : ℝ) (f q : Space → ℝ) : ℝ := ∫ z : Space × Space, f z.1 * rieszKernel ε (z.1 - z.2) * q z.2

/-- The amplitude `𝒜(ε)` of the covariance of `Φ` (Theorem D, line 306; Lemma `l.scal.cov`): the limit of the quotient of `∑_{|x| ≤ R} E[φ(0)φ(x)]` and
`∑_{|x| ≤ R} A⁻¹(x)` as `R → ∞`, for the critical field with `g = 1`. -/
def amplitude (ε : ℝ) : ℝ :=
  limUnder atTop fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε 1) x) / ∑ x ∈ siteBall R, greenKernel ε x

end

/-! ## Pressure, magnetisation and the critical exponents

Copied from `Phi44Eps.Defs.P1a.Thermodynamics`. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The interaction kernel of the integral in the pressure: `-(A + lam + D)` for `g < ∞`, `-(A + D)` for `g = ∞` (e.ferro.JR, line 751). -/
def pressureKernel (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) : Site → ℝ :=
  open Classical in interactionKernel ε (if g = ⊤ then 0 else lam) D

/-- The pressure in the box `[-n,n]³`. -/
def boxPressure (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  ((box n).card : ℝ)⁻¹ * Real.log (ferroPartition g (-lam) (kernelMatrix (pressureKernel ε g lam D) (box n)) fun _ => h).toReal

/-- The pressure `p(λ)` for `D = 0`, `h = 0` (line 325), and `p_R(λ,h)` for `D = cutKernel ε R` (e.magn.pressure, line 4633). -/
def pressure (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) : ℝ := limUnder atTop (boxPressure ε g lam D h)

/-- The specific heat `p''(λ)` (line 327); for the Ising model the second derivative in `b = -λ`. -/
def specificHeat (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : ℝ := iteratedDeriv 2 (fun l => pressure ε g l 0 0) lam

/-- The magnetisation `M(λ,h)` for `D = 0` (line 328), and `M_R(λ,h)` for `D = cutKernel ε R` (line 4630): the mean of `φ(0)` in the uniform field `h`. -/
def magnetisation (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : ℝ) : ℝ := fieldMean (latticeLaw ε g lam D fun _ => h) 0

/-- The spontaneous magnetisation `M(λ) = lim_{h↓0} M(λ,h)` (line 328). -/
def spontMagnetisation (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : ℝ := limUnder (𝓝[>] 0) (magnetisation ε g lam 0)

/-- The exponent `ν` (Theorem E, line 330): `α⁻¹ lim_{t↓0} log χ(λ_c + t)/log(1/t)` for `g = 1`. -/
def exponentNu (ε : ℝ) : ℝ :=
  (limUnder (𝓝[>] 0) fun t : ℝ => Real.log (susceptibility ε 1 (criticalMass ε 1 + t) 0).toReal / Real.log (1 / t)) / alphaExp ε

/-- The amplitude `M_* = lim_{h↓0} h^{-(3-α)/(3+α)} M(λ_c,h)` of the critical isotherm (Theorem E, line 330), for `g = 1`. -/
def isothermAmplitude (ε : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε 1 (criticalMass ε 1) 0 h

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1a.CriticalPoint`. -/

section

open Filter
open scoped ENNReal Topology

/-- **Theorem A** (`t.critical`, line 249). "There are absolute constants `ε_* > 0` and `R_*` such that the following holds for `0 < ε < ε_*` and `0 < g ≤ ∞`. The critical mass
`λ_c` is finite, and `χ(λ) → ∞` as `λ ↓ λ_c`. For the Ising model this means that `0 < b_c < ∞`, and that `χ → ∞` as `b ↑ b_c`. For the critical field and every `R ≥ R_*`,
`1 ≤ y_R ≤ 1 + C g_R` and `R ∂_R g_R = ε g_R - β_R g_R² + O(g_R³)` with numbers `β_R` that satisfy `c ≤ β_R ≤ C`, and `g_R ≤ C(ε + (1 + log(R/R_*))⁻¹)`. For every `R ≥ R_g`,
`β_R = 9/(2π²) + O(ε)` and `g_R = (2π²/9) ε + O(ε²)`."

Differences of form.
* The thresholds: the statement holds for every sufficiently large `R_*`, and then for every sufficiently small `ε_*`. The constants `c, C` may depend on the choice of `R_*`
  (line 4788) and on nothing else.
* `g = ⊤` is the Ising model with `b = -λ`; so `b_c = -λ_c > 0`, and `λ ↓ λ_c` is `b ↑ b_c`.
* "`λ_c` is finite" is, in `CriticalObjectsWellDefined`: the set of masses with `χ(λ) < ∞` is nonempty and bounded below, and `χ(λ) < ∞ ↔ λ_c < λ` for its infimum `λ_c = criticalMass ε g` (for `g = ⊤` at the masses `λ < 0`).
* `β_R` is the number `runningBeta` of (e.flow.beta), line 2022, which the later proofs use (stronger than the existence of such numbers).
* `R ∂_R g_R`: the differentiability is asserted. -/
def TheoremA : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    Tendsto (fun lam => susceptibility ε g lam 0) (𝓝[>] criticalMass ε g) (𝓝 ⊤) ∧
    (g = ⊤ → criticalMass ε g < 0) ∧
    (∀ R : ℝ, Rstar ≤ R →
      1 ≤ runningMass ε g (criticalMass ε g) R ∧
      runningMass ε g (criticalMass ε g) R ≤ 1 + C * runningCoupling ε g (criticalMass ε g) R ∧
      DifferentiableAt ℝ (runningCoupling ε g (criticalMass ε g)) R ∧
      |R * deriv (runningCoupling ε g (criticalMass ε g)) R -
          (ε * runningCoupling ε g (criticalMass ε g) R -
            runningBeta ε g (criticalMass ε g) R * runningCoupling ε g (criticalMass ε g) R ^ 2)| ≤
        C * runningCoupling ε g (criticalMass ε g) R ^ 3 ∧
      c ≤ runningBeta ε g (criticalMass ε g) R ∧ runningBeta ε g (criticalMass ε g) R ≤ C ∧
      runningCoupling ε g (criticalMass ε g) R ≤ C * (ε + (1 + Real.log (R / Rstar))⁻¹)) ∧
    ∀ R : ℝ, lateLength Rstar ε g ≤ R →
      |runningBeta ε g (criticalMass ε g) R - 9 / (2 * Real.pi ^ 2)| ≤ C * ε ∧
      |runningCoupling ε g (criticalMass ε g) R - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1a.TwoPoint`. -/

section

open MeasureTheory
open scoped ENNReal

/-- **Theorem B** (`t.twopoint`, line 269). "Let `0 < ε < ε_*` and `0 < g ≤ ∞`. For the critical field and `|x| ≥ R_*`, with the running coupling `g_{|x|}` at the length `|x|`,
`|x|^{3-α} |E[φ(0)φ(x)] - A⁻¹(x)| ≤ C(g_{|x|} + (|x|/R_*)^{-c})`. Let `S_R := R^{-(3+α)/2} ∑_{|x|_∞ ≤ R/2} φ(x)` be the normalised sum over a cube of side `R`. For `R ≥ C R_*`,
`c ≤ E[S_R²] ≤ C` and `c g_R ≤ 3 E[S_R²]² - E[S_R⁴] ≤ C g_R`."

Differences of form: the thresholds `R_*`, `ε_*` and the constants are quantified as in Theorem A; one pair `c, C` serves for all bounds. -/
def TheoremB : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    (∀ x : Site, Rstar ≤ siteNorm x →
      siteNorm x ^ (3 - alphaExp ε) * |twoPoint (criticalLaw ε g) x - greenKernel ε x| ≤
        C * (runningCoupling ε g (criticalMass ε g) (siteNorm x) + (siteNorm x / Rstar) ^ (-c))) ∧
    ∀ R : ℝ, C * Rstar ≤ R →
      c ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ∧ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ≤ C ∧
      c * runningCoupling ε g (criticalMass ε g) R ≤
        3 * (∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g) ^ 2 - ∫ φ, blockSpin ε R φ ^ 4 ∂criticalLaw ε g ∧
      3 * (∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g) ^ 2 - ∫ φ, blockSpin ε R φ ^ 4 ∂criticalLaw ε g ≤
        C * runningCoupling ε g (criticalMass ε g) R

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1a.FixedPoint`. -/

section

open scoped ENNReal

/-- **Theorem C** (`t.fixed`, line 289). "For `0 < ε < ε_*` there are `ϖ = ε + O(ε²)` and a functional `W_*` on `C²_c(ℝ³)` such that the following holds with
`𝓔_R := ε²(R/R_g)^{-ϖ}`. For every `0 < g ≤ ∞`, every `f ∈ C²_c(ℝ³)` and every `R ≥ R_g`, the critical field satisfies `|W_R(f) - W_*(f)| ≤ C_f 𝓔_R`. The constant `C_f` depends only on
the support and the `C²` norm of `f`. The functional `W_*` is invariant under translations and orthogonal transformations of `ℝ³`, and it is not quadratic."

Differences of form.
* The thresholds as in Theorem A.
* `ϖ = ε - c₁ε²` with a constant `c₁` (line 3494), for every sufficiently large `c₁`; `0 < ϖ` is asserted. A larger `c₁` gives a larger `𝓔_R`.
* `W_*` is the limit `fixedW ε` of `W_R` for the coupling `g = 1`. The bound, with `ϖ > 0`, says that `W_R(f)` converges to it for every coupling.
* `C_f` is `K a` for every `f` with support in the ball of radius `a` and `C²` norm at most `a`; the function `K` does not depend on `ε`, `g`, `f`, `R`.
* "Quadratic" is: `W_*(f) = B(f,f)` on `C²_c(ℝ³)` for a bilinear form `B`. (A bilinear form on this subspace extends to all functions, so `B` may be defined on them.) -/
def TheoremC : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧
    (∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      ∀ (a : ℝ) (f : Space → ℝ), IsC2Test a f → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        |runningW ε g (criticalMass ε g) R f - fixedW ε f| ≤ K a * lateError c₁ Rstar ε g R) ∧
    (∀ f : Space → ℝ, IsC2c f → ∀ v : Space, fixedW ε (fun x => f (x - v)) = fixedW ε f) ∧
    (∀ f : Space → ℝ, IsC2c f → ∀ T : Space ≃ₗᵢ[ℝ] Space, fixedW ε (fun x => f (T x)) = fixedW ε f) ∧
    ¬ ∃ B : (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] ℝ, ∀ f : Space → ℝ, IsC2c f → fixedW ε f = B f f

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1a.ScalingLimit`. -/

section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- **Theorem D** (`t.scaling`, line 301). "For `0 < ε < ε_*` there is a random distribution `Φ` on `ℝ³` such that, for every `0 < g ≤ ∞` and every finite family of functions
`f ∈ C_c(ℝ³)`, the critical field satisfies, as `R → ∞`, `Φ_R(f) := R^{-(3+α)/2} ∑ₓ f(x/R)φ(x) → Φ(f)` jointly in law and with all moments. The law of `Φ` is invariant under
translations, orthogonal transformations, and the dilations `Φ ↦ s^{(3-α)/2} Φ(s·)`, `s > 0`. It is not Gaussian. Its covariance is `𝒜(ε)(-Δ)^{-α/2}` with
`𝒜(ε) = 1 - (8π/405) ε² + o(ε²)` as `ε ↓ 0`. With the rate `𝓔_R` in (e.thm.C), `|log E[e^{Φ_R(f)}] - log E[e^{Φ(f)}]| ≤ C_f 𝓔_R` for `f ∈ C²_c(ℝ³)` and `R ≥ R_g`, and
`|E[φ(0)φ(x)]/A⁻¹(x) - 𝒜(ε)| ≤ C 𝓔_{|x|}(1 + log(1/𝓔_{|x|}))^{10}` for `|x| ≥ R_g`. The constant `C_f` depends only on the support and the `C²` norm of `f`."

Differences of form.
* `Φ` is read through the joint laws `scalingLaw ε f` of finite families `(Φ(f_i))_i`, the limits for `g = 1`; `IsScalingField` says that they are those of a random distribution.
  The invariances are stated for these laws: translation, rotation and dilation of `Φ` act on the test functions, `(s^{(3-α)/2}Φ(s·))(f) = Φ(f^s)`.
* The convergence is asserted also for exponential moments, as in the proof (line 3839); this makes `E[e^{Φ(f)}]` finite.
* The covariance: `E[Φ(f)Φ(q)] = 𝒜(ε) ∬ f(x)𝒢(x-y)q(y) dx dy` with the kernel `𝒢` of `(-Δ)^{-α/2}` (line 3867). This determines `𝒜(ε) = amplitude ε`.
* Rule J: `𝒜(ε) = amplitude ε` is a limit of quotients; the statement asserts that the limit exists, for every `g`, and that `A⁻¹(x) > 0`, so that the quotients are those of the paper.
* The thresholds `R_*`, `ε_*`, `c₁` as in Theorem C, with the same `𝓔_R`. The expansion of `𝒜(ε)` is a statement about `ε ↓ 0` and stands alone. -/
def TheoremD : Prop :=
  Tendsto (fun ε : ℝ => (amplitude ε - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (-(8 * Real.pi / 405))) ∧
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, c₀ ≤ c₁ →
  ∃ (ε₀ C : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < rateExp c₁ ε ∧ (∀ x : Site, 0 < greenKernel ε x) ∧
    (∃ P : Measure DistributionSample, IsScalingField ε P) ∧
    (∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      Tendsto (fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) / ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (amplitude ε)) ∧
      (∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
        ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R f) atTop (scalingLaw ε f)) ∧
      (∀ (a : ℝ) (f : Space → ℝ), IsC2Test a f → ∀ R : ℝ, lateLength Rstar ε g ≤ R →
        |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) - Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε f)| ≤
          K a * lateError c₁ Rstar ε g R) ∧
      ∀ x : Site, lateLength Rstar ε g ≤ siteNorm x →
        |twoPoint (criticalLaw ε g) x / greenKernel ε x - amplitude ε| ≤
          C * (lateError c₁ Rstar ε g (siteNorm x) * (1 + Real.log (1 / lateError c₁ Rstar ε g (siteNorm x))) ^ 10)) ∧
    (∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) →
      (∀ v : Space, scalingLaw ε (fun i x => f i (x - v)) = scalingLaw ε f) ∧
      (∀ T : Space ≃ₗᵢ[ℝ] Space, scalingLaw ε (fun i x => f i (T x)) = scalingLaw ε f) ∧
      ∀ s : ℝ, 0 < s → scalingLaw ε (fun i => dilateTest ε s (f i)) = scalingLaw ε f) ∧
    (¬ ∀ f : Space → ℝ, IsCc f → ∃ (m : ℝ) (v : ℝ≥0), scalingLaw₁ ε f = gaussianReal m v) ∧
    ∀ f q : Space → ℝ, IsCc f → IsCc q →
      Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧
      ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q] = amplitude ε * rieszForm ε f q

end

/-! ## Result

Copied from `Phi44Eps.Statements.P1a.Exponents`. -/

section

open Filter
open scoped ENNReal Topology

/-- **Theorem E** (`t.exponents`, line 330). "For `0 < ε < ε_*` there are `ν = (α - ε/3)⁻¹ + O(ε²)` and `M_* = (9/(2π²ε))^{1/3}(1 + O(ε^{1/6}))` such that, for every `0 < g < ∞`, as `t ↓ 0`,
`log χ(λ_c + t)/log(1/t) → αν`, `log p''(λ_c + t)/log(1/t) → 2 - 3ν`, `log M(λ_c - t)/log t → ((3-α)/2) ν`, and such that at `λ_c` the magnetisation `M(λ_c,h)` in a uniform field `h`
satisfies `h^{-(3-α)/(3+α)} M(λ_c,h) → M_*` as `h ↓ 0`. The same holds for the Ising model, with the same `ν` and `M_*`, if `λ_c + t` is replaced by `b_c - t`, `λ_c - t` by `b_c + t` and `λ_c` by `b_c`."

Differences of form.
* `g = ⊤` is the Ising model with `b = -λ`, so one statement covers both cases: `λ_c + t` is `b_c - t`, and `p''` is the second derivative in `b`.
* `ν` and `M_*` are the limits `exponentNu ε`, `isothermAmplitude ε` for the coupling `g = 1`; the statement says that all couplings have them.
* Asserted, so that the literal formulas are the paper's: the free states in the field `h > 0` exist; the limits `h ↓ 0` that define `M(λ)` exist; near `λ_c`, for `λ > λ_c`, the limit that defines the
  pressure exists and the pressure is twice continuously differentiable; and the three quantities under the logarithms are positive and finite for all small `t > 0` (`Real.log` has values for all numbers).
* No length occurs in the statement, so the constants are chosen before `ε` only. -/
def TheoremE : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    |exponentNu ε - (alphaExp ε - ε / 3)⁻¹| ≤ C * ε ^ 2 ∧
    |isothermAmplitude ε / (9 / (2 * Real.pi ^ 2 * ε)) ^ (1 / 3 : ℝ) - 1| ≤ C * ε ^ (1 / 6 : ℝ) ∧
    ∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧
      (∀ lam h : ℝ, (g = ⊤ → lam < 0) → 0 < h → LatticeLawExists ε g lam 0 fun _ => h) ∧
      (∀ lam : ℝ, (g = ⊤ → lam < 0) → Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g lam))) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (boxPressure ε g (criticalMass ε g + t) 0 0) atTop (𝓝 (pressure ε g (criticalMass ε g + t) 0 0)) ∧
        ContDiffAt ℝ 2 (fun l => pressure ε g l 0 0) (criticalMass ε g + t)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (g = ⊤ → criticalMass ε g + t < 0) ∧
        0 < susceptibility ε g (criticalMass ε g + t) 0 ∧ susceptibility ε g (criticalMass ε g + t) 0 < ⊤ ∧
        0 < specificHeat ε g (criticalMass ε g + t) ∧ 0 < spontMagnetisation ε g (criticalMass ε g - t)) ∧
      Tendsto (fun t : ℝ => Real.log (susceptibility ε g (criticalMass ε g + t) 0).toReal / Real.log (1 / t)) (𝓝[>] 0)
        (𝓝 (alphaExp ε * exponentNu ε)) ∧
      Tendsto (fun t : ℝ => Real.log (specificHeat ε g (criticalMass ε g + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 (2 - 3 * exponentNu ε)) ∧
      Tendsto (fun t : ℝ => Real.log (spontMagnetisation ε g (criticalMass ε g - t)) / Real.log t) (𝓝[>] 0)
        (𝓝 ((3 - alphaExp ε) / 2 * exponentNu ε)) ∧
      Tendsto (fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) 0 h) (𝓝[>] 0)
        (𝓝 (isothermAmplitude ε))

end

/-- Theorems A, B, C, D and E of Armstrong and Loher, in that order. -/
theorem main : TheoremA ∧ TheoremB ∧ TheoremC ∧ TheoremD ∧ TheoremE := sorry

end Phi44EpsComparator.Static
