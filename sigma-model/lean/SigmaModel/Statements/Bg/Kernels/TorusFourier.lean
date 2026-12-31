module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# b.torus-fourier

Users are `e.obs.alias`, `p.obs.scalar/symbol`, `p.obs.scalar/pred`, and
`l.obs.isometry/lift` (L804–L861, L952–L972), `l.obs.trace/variance` (L919–L924), and
`b.torus-green` (L2578–L2610). The rectangular form is used by `l.loc.rectangle/ii` and
`e.loc.det` (L2781, L3134–L3150).
The planar variance sum uses the same formulas before the Riemann-sum limit (L3784–L3795).
The character multiplier works on any finite quotient of the lattice, including inclined periods.

Mathlib supplies `AddChar.wInner_cWeight_eq_boole`, `AddChar.sum_apply_eq_ite`,
`AddChar.complexBasis`, and `ZMod.stdAddChar_coe`. For the explicit array formulas, see
the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Fourier/Discrete.lean`,
`Phi44.Proofs.torusFourier`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- Finite rectangular wave, with its frequency and site arguments in that order. -/
noncomputable def rectWave {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (k x : RectTorus m₁ m₂) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1) * ZMod.stdAddChar (k.2 * x.2)

/-- The counting-normalized Fourier formulas and their link to centered momenta. -/
def TorusFourier.Stmt : Prop :=
  ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂],
    let T := RectTorus m₁ m₂
    let N : ℕ := m₁ * m₂
    (∀ (k : T) (x : Lattice),
      rectWave k ((x 0 : ZMod m₁), (x 1 : ZMod m₂)) =
        latticeWave (fun μ => (torusMomentum k μ : ℂ)) x) ∧
    (∀ (k l : T), (∑ x : T, star (rectWave k x) * rectWave l x) =
      if k = l then (N : ℂ) else 0) ∧
    ∀ (f : T → ℂ),
      let fHat := fun k : T => ∑ x : T, star (rectWave k x) * f x
      (∀ x : T, f x = (N : ℂ)⁻¹ * ∑ k : T, fHat k * rectWave k x) ∧
      (∑ k : T, ‖fHat k‖ ^ 2) = (N : ℝ) * ∑ x : T, ‖f x‖ ^ 2

/-- The matrix of a periodized convolution acts on each quotient character with the bulk symbol
sampled at that character. The projection comes from the period lattice. Absolute summability is
supplied by the bulk kernel bounds at L782 and L861, or by the coefficient bound at L3136. -/
def QuotientFourierMultiplier.Stmt : Prop :=
  ∀ (Z G : Type) [AddCommGroup Z] [AddCommGroup G] [Fintype G] (q : Z →+ G)
    (K : Z → ℂ) (χ : AddChar G ℂ),
    Summable (fun z => ‖K z‖) →
    (∀ x y : G, Summable (fun z : {z : Z // q z = y - x} => K z)) ∧
    (Summable fun z => K z * χ (q z)) ∧
    ∀ x : G,
      (∑ y : G, (∑' z : {z : Z // q z = y - x}, K z) * χ y) =
        (∑' z, K z * χ (q z)) * χ x

/-- Every character of a finite quotient of the lattice is a plane wave at a real momentum. -/
def QuotientMomentum.Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] (q : Lattice →+ G) (χ : AddChar G ℂ),
    ∃ p : Fin 2 → ℝ, (∀ μ, -Real.pi < p μ ∧ p μ ≤ Real.pi) ∧
      ∀ z : Lattice, χ (q z) = latticeWave (fun μ => (p μ : ℂ)) z

end SigmaModel.Bg
