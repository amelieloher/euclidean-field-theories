module

public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# b.strip-division

Users are `p.obs.scalar/edges` (L869–L871) and `l.obs.isometry/lift` and `/maps`
(L962–L993), the inclined lift (L6710–L6727, L6742–L6746), and comparison of the
two edge lifts (L6793–L6812).
The first subtracts the coordinate restriction of the analytic remainder. The others get
vanishing on the coordinate hyperplane by the zero-divergence identity and continuity.
Bounds on the numerators are the preceding symbol or alias estimates. The local form permits
a rotated coordinate box and a divisor scaled by the reciprocal fine block length.
-/

@[expose] public section

namespace SigmaModel.Bg

/-- Divide a periodic symbol by one coordinate forward-difference symbol. The extension
is bounded on any smaller strip, with `C` depending only on the widths `a, a'`.
The same bound is available for a backward difference by reflecting the coordinate. -/
def StripDivision.Stmt : Prop :=
  ∀ (a a' : ℝ), 0 < a' → a' < a → ∃ C : ℝ, 0 < C ∧
    ∀ (B : ℝ), 0 ≤ B → ∀ (μ : Fin 2) (f : (Fin 2 → ℂ) → ℂ), StripSymbol a B f →
      (∀ p ∈ momentumStrip a, p μ = 0 → f p = 0) →
      ∃ g : (Fin 2 → ℂ) → ℂ, StripSymbol a' (C * B) g ∧
        ∀ p ∈ momentumStrip a', (Complex.exp (Complex.I * p μ) - 1) * g p = f p

/-- A product box in the coordinates used for the principal alias. -/
def momentumBox (R a : ℝ) : Set (Fin 2 → ℂ) :=
  {p | ∀ μ, |(p μ).re| < R ∧ |(p μ).im| < a}

/-- Local principal-alias division. For an outer box of widths `R, a` the constant depends
only on `R, a, R', a'`. It is independent of the scale `s`, except for the displayed
factor `1/s`. Either sign is obtained by using the corresponding signed `s`.
The bounds at L962–L970 and L6713–L6725 supply `B` and the hyperplane vanishing. -/
def LocalStripDivision.Stmt : Prop :=
  ∀ (R a R' a' : ℝ), 0 < R' → R' < R → 0 < a' → a' < a → ∃ C : ℝ, 0 < C ∧
    ∀ (s B : ℝ), 0 < |s| → |s| * R ≤ Real.pi → 0 ≤ B →
      ∀ (μ : Fin 2) (f : (Fin 2 → ℂ) → ℂ), DifferentiableOn ℂ f (momentumBox R a) →
        (∀ p ∈ momentumBox R a, ‖f p‖ ≤ B) →
        (∀ p ∈ momentumBox R a, p μ = 0 → f p = 0) →
        ∃ g : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ g (momentumBox R' a') ∧
          (∀ p ∈ momentumBox R' a', ‖g p‖ ≤ C * B / |s|) ∧
          ∀ p ∈ momentumBox R' a',
            (Complex.exp (Complex.I * (s : ℂ) * p μ) - 1) * g p = f p

/-- A kernel with zero sum on every line in one direction is a forward difference in that direction.
The centre `c` is any real point, for example the image of a coarse site. -/
def KernelLineDivision.Stmt : Prop :=
  ∀ (R : Type) [NormedAddCommGroup R] [CompleteSpace R] (a S : ℝ), 0 < a → 0 ≤ S →
    ∀ (μ : Fin 2) (c : Fin 2 → ℝ) (r : Lattice → R),
      let size := fun x : Lattice => ∑ ν, |(x ν : ℝ) - c ν|
      (∀ x, ‖r x‖ ≤ S * Real.exp (-a * size x)) →
      (∀ x, (∑' n : ℤ, r (x + (Pi.single μ n : Lattice))) = 0) →
      ∃ g : Lattice → R, (∀ x, g (x + (Pi.single μ 1 : Lattice)) - g x = r x) ∧
        ∀ x, ‖g x‖ ≤ S * (1 - Real.exp (-a))⁻¹ * Real.exp (-a * size x)

end SigmaModel.Bg
