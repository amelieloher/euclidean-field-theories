module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite ferromagnets

Paper `paper/phi44eps.tex`, lines 155–162 (energy, Ising), 188–201 (posterior, `Z_R`), 740–768 (finite ferromagnets), 5452–5460 (tori).

* The coupling is `g : ℝ≥0∞`; `g = ⊤` is the Ising model. `singleSpin g b` is `exp(-g x⁴/4) dx` for `g < ∞`, and `δ_{√b} + δ_{-√b}` for `g = ∞`. The parameter `b` is
  read only for `g = ∞`, and then the paper has `b > 0`.
* `ferroMeasure g b J h` is the measure with the density `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` with respect to the product of the single-spin measures (e.ferro.law, line 744), on
  `X → ℝ` for a finite `X`; `ferroPartition` is its total mass and `ferroLaw` the normalised measure. For `0 < g` the total mass is finite and positive, so `ferroLaw`
  is a probability measure: background `Phi44Eps.FerroLawIsProbability.Stmt`. (In Lean `ferroLaw` is the zero measure if the mass is `0` or `∞`.)
* `IsFerromagnetic J`: symmetric, nonnegative off the diagonal, arbitrary on it (line 749).
* `interactionKernel ε lam D x = -(A(x) + lam 1_{x=0} + D(x))`: the kernel of `J_R` (e.ferro.JR, line 751) for `D = cutKernel ε R`, and of `J_∞` for `D = 0`
  (line 754). A further term `(s/2)∑ Q(x-y)φ(x)φ(y)` in the exponent (e.flow.law, line 1687) is `D = cutKernel ε R - s • Q`. For `g = ∞` the paper leaves `lam` out;
  here it stays on the diagonal, where it does not change the law, and `b = -lam`. It does change `ferroPartition`, by the factor `exp(b²|Λ|/2)`. So for a partition function or
  a pressure at `g = ∞` use the kernel `interactionKernel ε 0 D` and the parameter `b` separately.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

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

/-- The expectation of the finite ferromagnet. -/
def ferroExpect (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) : ℝ := ∫ φ, F φ ∂ferroLaw g b J h

/-- `E[φ(x)φ(y)]` in the finite ferromagnet (`G(x,y)` at zero field, line 774). -/
def ferroTwoPoint (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) : ℝ := ferroExpect g b J h fun φ => φ x * φ y

omit [Fintype X] in
/-- `J` is symmetric with nonnegative entries off the diagonal and arbitrary entries on it (line 749). -/
def IsFerromagnetic (J : Matrix X X ℝ) : Prop := J.IsSymm ∧ ∀ x y, x ≠ y → 0 ≤ J x y

/-- For a finite `X`, a law `μ` and a matrix `D`: `Z(h) = E[exp(⟨h,φ⟩ - ½⟨φ,Dφ⟩)]` (e.ZR, line 199). -/
def tiltPartition (μ : Measure (X → ℝ)) (D : Matrix X X ℝ) (h : X → ℝ) : ℝ := ∫ φ, Real.exp (ferroExponent (-D) h φ) ∂μ

end General

/-! ### The interaction of the paper, in finite sets and on tori -/

/-- The kernel `-(A + lam + D)(x)` of the interaction matrix (e.ferro.JR, line 751). -/
def interactionKernel (ε lam : ℝ) (D : Site → ℝ) (x : Site) : ℝ := -(kineticKernel ε x + (if x = 0 then lam else 0) + D x)

/-- `D` is the cutoff kernel `D_R` of some `R ∈ (0, ∞]`, with `D_∞ = 0` (line 754). -/
def IsCutoff (ε : ℝ) (D : Site → ℝ) : Prop := D = 0 ∨ ∃ R : ℝ, 0 < R ∧ D = cutKernel ε R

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

/-- The law `E_{R,h}` on the torus of side `N`, for `0 < R < ∞`. -/
abbrev torusCutLaw (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : TorusField N) : Measure (TorusField N) :=
  torusLaw N ε g lam (torusCutKernel N ε R) h

/-- `Z_R(h) = E[exp(⟨h,φ⟩ - ½⟨φ,D_Rφ⟩)]` on the torus (e.ZR, line 199), where `E` is the law without cutoff and source. -/
def torusZ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : TorusField N) : ℝ :=
  tiltPartition (torusLaw N ε g lam 0 0) (fun x y => torusCutKernel N ε R (x - y)) h

/-- `log Z_R(h)` on the torus. -/
def torusLogZ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : TorusField N) : ℝ := Real.log (torusZ N ε g lam R h)

end Torus

/-! ### Checks -/

theorem singleSpin_top (b : ℝ) : singleSpin ⊤ b = Measure.dirac (√b) + Measure.dirac (-√b) := by
  simp [singleSpin]

instance singleSpin_sigmaFinite (g : ℝ≥0∞) (b : ℝ) : SigmaFinite (singleSpin g b) := by
  unfold singleSpin
  split_ifs
  · infer_instance
  · exact SigmaFinite.withDensity_ofReal _

private theorem inv_mul_le_one' (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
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

/-- `ferroLaw` is a probability measure if its normaliser is neither `0` nor `∞`. -/
theorem ferroLaw_isProbabilityMeasure {X : Type*} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} {h : X → ℝ}
    (h0 : ferroPartition g b J h ≠ 0) (ht : ferroPartition g b J h ≠ ⊤) : IsProbabilityMeasure (ferroLaw g b J h) := by
  refine ⟨?_⟩
  rw [ferroLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

theorem measurable_extendZero (Λ : Finset Site) : Measurable (extendZero Λ) := by
  refine Measurable.of_eval fun x => ?_
  unfold extendZero
  by_cases hx : x ∈ Λ
  · simp only [hx, dite_true]; exact measurable_pi_apply _
  · simp only [hx, dite_false]; exact measurable_const

instance boxLaw_isFiniteMeasure (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) :
    IsFiniteMeasure (boxLaw g b J Λ h) := by
  unfold boxLaw finiteLaw
  infer_instance

end Phi44Eps
